import S3dConcrete
import S3ePairConcrete
import S3eTargetConcrete

/-! Full structural charges, counted with ordered-pair multiplicity. -/

open Finset
open scoped BigOperators
open PaperB.LemmaT

noncomputable section
namespace PaperB.L20

variable {n : ℕ}

structure PairFullSpec {n : ℕ} (E : Finset (Finset (Fin n)))
    (σ : Equiv.Perm (Fin n)) (W : Finset (Fin n)) (r N : ℕ)
    (c : PairChargeData n) : Prop where
  w₁_mem : c.w₁ ∈ W
  w₂_mem : c.w₂ ∈ W
  ne : c.w₁ ≠ c.w₂
  x_notMem : c.x ∉ W
  S₁_mem : c.S₁ ∈ blocks E σ c.w₁
  S₂_mem : c.S₂ ∈ blocks E σ c.w₂
  x_mem₁ : c.x ∈ c.S₁
  x_mem₂ : c.x ∈ c.S₂
  max₁ : ∀ z ∈ c.S₁, σ z ≤ σ c.x
  max₂ : ∀ z ∈ c.S₂, σ z ≤ σ c.x
  full : (insert c.x (W ∪ (c.S₁.erase c.x ∪ c.S₂.erase c.x))).card = N + (2 * r - 1)

/-- Full ordered-pair charges over all times. -/
def PairFullCharge (E : Finset (Finset (Fin n))) (σ : Equiv.Perm (Fin n))
    (W : Finset (Fin n)) (r N : ℕ) : Type _ :=
  {c : PairChargeData n // PairFullSpec E σ W r N c}

noncomputable instance (E : Finset (Finset (Fin n))) (σ : Equiv.Perm (Fin n))
    (W : Finset (Fin n)) (r N : ℕ) : Fintype (PairFullCharge E σ W r N) := by
  classical
  unfold PairFullCharge
  infer_instance

/-- The decorated output of a full pair-charge index. -/
def pairFullDecorated {E : Finset (Finset (Fin n))} {σ : Equiv.Perm (Fin n)}
    {W : Finset (Fin n)} {r N : ℕ} (K : Finset (Fin n))
    (c : PairFullCharge E σ W r N) : Finset (Fin n) × Finset (Fin n) :=
  (insert c.1.x (W ∪ (c.1.S₁.erase c.1.x ∪ c.1.S₂.erase c.1.x)), insert c.1.x K)

lemma card_PairFullCharge_le {E : Finset (Finset (Fin n))} {σ : Equiv.Perm (Fin n)}
    {r d : ℕ} (hE : Ordered E r d σ) (W : Finset (Fin n)) (N : ℕ)
    (hW : W.card = N) : Fintype.card (PairFullCharge E σ W r N) ≤ d * N ^ 2 := by
  classical
  change Fintype.card {c : PairChargeData n // PairFullSpec E σ W r N c} ≤ d * N ^ 2
  rw [Fintype.card_subtype]
  calc
    (univ.filter (fun c : PairChargeData n => PairFullSpec E σ W r N c)).card ≤
        (W.sigma fun w => (blocks E σ w).product W).card := by
      apply card_le_card_of_injOn (fun c : PairChargeData n => (⟨c.w₁, (c.S₁, c.w₂)⟩ :
        Σ w : Fin n, Finset (Fin n) × Fin n))
      · intro c hc
        have h := (mem_filter.mp hc).2
        exact mem_sigma.mpr ⟨h.w₁_mem, mem_product.mpr ⟨h.S₁_mem, h.w₂_mem⟩⟩
      · intro c hc d hd heq
        have hc' := (mem_filter.mp hc).2
        have hd' := (mem_filter.mp hd).2
        have hw₁ : c.w₁ = d.w₁ := congrArg Sigma.fst heq
        have hS₁ : c.S₁ = d.S₁ := congrArg (fun t => t.2.1) heq
        have hw₂ : c.w₂ = d.w₂ := congrArg (fun t => t.2.2) heq
        have hdx₁ : d.x ∈ c.S₁ := by rw [hS₁]; exact hd'.x_mem₁
        have hdmax₁ : ∀ z ∈ c.S₁, σ z ≤ σ d.x := by rw [hS₁]; exact hd'.max₁
        have hx : c.x = d.x := activation_time_unique (fun u => (σ u : ℕ))
          (S3d_rank_injective σ) hc'.x_mem₁ hdx₁ hc'.max₁ hdmax₁
        have hdS₂ : d.S₂ ∈ blocks E σ c.w₂ := by rw [hw₂]; exact hd'.S₂_mem
        have hdx₂ : c.x ∈ d.S₂ := by rw [hx]; exact hd'.x_mem₂
        have hS₂ : c.S₂ = d.S₂ := S3d_block_eq_of_common_mem hE.linear
          hc'.S₂_mem hdS₂ hc'.x_mem₂ hdx₂
        exact PairChargeData.ext hx hw₁ hw₂ hS₁ hS₂
    _ ≤ d * N ^ 2 := card_pairChargeIndex_le W (blocks E σ) d N hW
      (fun w _ => S3d_blocks_card_le hE w)

structure TargetFullSpec {n : ℕ} (E : Finset (Finset (Fin n)))
    (σ : Equiv.Perm (Fin n)) (W : Finset (Fin n)) (v : Fin n) (r N : ℕ)
    (c : TargetChargeData n) : Prop where
  w_mem : c.w ∈ W
  x_notMem : c.x ∉ W
  S_mem : c.S ∈ blocks E σ c.w
  T_mem : c.T ∈ blocks E σ v
  x_memS : c.x ∈ c.S
  x_memT : c.x ∈ c.T
  maxS : ∀ z ∈ c.S, σ z ≤ σ c.x
  maxT : ∀ z ∈ c.T, σ z ≤ σ c.x
  full : (insert c.x (W ∪ (c.S.erase c.x ∪ c.T.erase c.x))).card = N + (2 * r - 1)

/-- Full target charges over all times. -/
def TargetFullCharge (E : Finset (Finset (Fin n))) (σ : Equiv.Perm (Fin n))
    (W : Finset (Fin n)) (v : Fin n) (r N : ℕ) : Type _ :=
  {c : TargetChargeData n // TargetFullSpec E σ W v r N c}

noncomputable instance (E : Finset (Finset (Fin n))) (σ : Equiv.Perm (Fin n))
    (W : Finset (Fin n)) (v : Fin n) (r N : ℕ) :
    Fintype (TargetFullCharge E σ W v r N) := by
  classical
  unfold TargetFullCharge
  infer_instance

/-- The decorated output of a full target-charge index. -/
def targetFullDecorated {E : Finset (Finset (Fin n))} {σ : Equiv.Perm (Fin n)}
    {W : Finset (Fin n)} {v : Fin n} {r N : ℕ} (K : Finset (Fin n))
    (c : TargetFullCharge E σ W v r N) : Finset (Fin n) × Finset (Fin n) :=
  (insert c.1.x (W ∪ (c.1.S.erase c.1.x ∪ c.1.T.erase c.1.x)), insert c.1.x K)

lemma card_TargetFullCharge_le {E : Finset (Finset (Fin n))} {σ : Equiv.Perm (Fin n)}
    {r d : ℕ} (hE : Ordered E r d σ) (W : Finset (Fin n)) (v : Fin n) (N : ℕ)
    (hW : W.card = N) : Fintype.card (TargetFullCharge E σ W v r N) ≤ d * N := by
  classical
  change Fintype.card {c : TargetChargeData n // TargetFullSpec E σ W v r N c} ≤ d * N
  rw [Fintype.card_subtype]
  calc
    (univ.filter (fun c : TargetChargeData n => TargetFullSpec E σ W v r N c)).card ≤
        (W.sigma (blocks E σ)).card := by
      apply card_le_card_of_injOn (fun c : TargetChargeData n => (⟨c.w, c.S⟩ :
        Σ w : Fin n, Finset (Fin n)))
      · intro c hc
        have h := (mem_filter.mp hc).2
        exact mem_sigma.mpr ⟨h.w_mem, h.S_mem⟩
      · intro c hc d hd heq
        have hc' := (mem_filter.mp hc).2
        have hd' := (mem_filter.mp hd).2
        have hw : c.w = d.w := congrArg Sigma.fst heq
        have hS : c.S = d.S := congrArg Sigma.snd heq
        have hdxS : d.x ∈ c.S := by rw [hS]; exact hd'.x_memS
        have hdmaxS : ∀ z ∈ c.S, σ z ≤ σ d.x := by rw [hS]; exact hd'.maxS
        have hx : c.x = d.x := activation_time_unique (fun u => (σ u : ℕ))
          (S3d_rank_injective σ) hc'.x_memS hdxS hc'.maxS hdmaxS
        have hdxT : c.x ∈ d.T := by rw [hx]; exact hd'.x_memT
        have hT : c.T = d.T := S3d_block_eq_of_common_mem hE.linear
          hc'.T_mem hd'.T_mem hc'.x_memT hdxT
        exact TargetChargeData.ext hx hw hS hT
    _ ≤ d * N := card_targetChargeIndex_le W (blocks E σ) d N hW
      (fun w _ => S3d_blocks_card_le hE w)

end PaperB.L20
