import L20Defs
import S3dFullCharge

/-!
# S3d: concrete full-charge counting

A pair fiber fixes `(w, S, w')`, where `S` is a block of `w`.  Linearity and
the vertex order imply that this fiber contains at most one charge: the maximum
of `S` fixes the activation time `x`, and `x, w'` fix the second block.  Target
fibers are treated in the same way.  The bounds therefore apply globally over
all activation times, without any hypothesis on process states.
-/

open Finset
open scoped BigOperators
open PaperB.LemmaT

noncomputable section
namespace PaperB.L20

variable {n : ℕ}

lemma S3d_mem_blocks_iff {E : Finset (Finset (Fin n))} {σ : Equiv.Perm (Fin n)}
    {w : Fin n} {S : Finset (Fin n)} :
    S ∈ blocks E σ w ↔ ∃ e ∈ E, w ∈ e ∧ (∀ u ∈ e, σ u ≤ σ w) ∧ e.erase w = S := by
  simp [blocks, and_assoc]

lemma S3d_block_eq_of_common_mem {E : Finset (Finset (Fin n))}
    {σ : Equiv.Perm (Fin n)}
    (hlinear : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → (e ∩ f).card ≤ 1)
    {w y : Fin n} {S T : Finset (Fin n)}
    (hS : S ∈ blocks E σ w) (hT : T ∈ blocks E σ w)
    (hyS : y ∈ S) (hyT : y ∈ T) : S = T := by
  rw [S3d_mem_blocks_iff] at hS hT
  obtain ⟨e, heE, hew, hemax, heS⟩ := hS
  obtain ⟨f, hfE, hfw, hfmax, hfT⟩ := hT
  have hye : y ∈ e.erase w := by simpa [heS] using hyS
  have hyf : y ∈ f.erase w := by simpa [hfT] using hyT
  have hyw : y ≠ w := (mem_erase.mp hye).1
  have hef : e = f := S3d_edge_eq_of_two_mem hlinear heE hfE
    (mem_of_mem_erase hye) (mem_of_mem_erase hyf) hew hfw hyw
  rw [← heS, ← hfT, hef]

lemma S3d_blocks_card_le {E : Finset (Finset (Fin n))} {r d : ℕ}
    {σ : Equiv.Perm (Fin n)} (hE : Ordered E r d σ) (w : Fin n) :
    (blocks E σ w).card ≤ d := by
  classical
  have hdeg := hE.degenerate w
  have hset : {e : Finset (Fin n) | e ∈ E ∧ w ∈ e ∧ ∀ u ∈ e, σ u ≤ σ w} =
      ↑(E.filter fun e => w ∈ e ∧ ∀ u ∈ e, σ u ≤ σ w) := by
    ext e
    simp
  rw [hset, Set.ncard_coe_finset] at hdeg
  exact card_image_le.trans hdeg

/-- A decorated set produced by a charge. -/
abbrev S3dCharge (n : ℕ) := Finset (Fin n) × Finset (Fin n)

/-- The pair-charge constructor from the two activating blocks. -/
def S3dPairOutput (W K S S' : Finset (Fin n)) (x : Fin n) : S3dCharge n :=
  (insert x (W ∪ (S.erase x ∪ S'.erase x)), insert x K)

/-- The target-charge constructor; `S` activates a vertex of `W` and `T`
activates the target. -/
def S3dTargetOutput (W K S T : Finset (Fin n)) (x : Fin n) : S3dCharge n :=
  (insert x (W ∪ (S.erase x ∪ T.erase x)), insert x K)

/-- Witness that `(x, S')` makes the pair index `(w, S, w')` into a full
charge.  The index itself supplies `w, w' ∈ W` and `S ∈ blocks E σ w`. -/
def S3dPairWitness (E : Finset (Finset (Fin n))) (σ : Equiv.Perm (Fin n))
    (W : Finset (Fin n)) (r N : ℕ) (t : Σ w : Fin n, Finset (Fin n) × Fin n)
    (x : Fin n) (S' : Finset (Fin n)) : Prop :=
  t.2.2 ≠ t.1 ∧ x ∉ W ∧ S' ∈ blocks E σ t.2.2 ∧
  x ∈ t.2.1 ∧ x ∈ S' ∧
  (∀ y ∈ t.2.1, σ y ≤ σ x) ∧ (∀ y ∈ S', σ y ≤ σ x) ∧
  (insert x (W ∪ (t.2.1.erase x ∪ S'.erase x))).card = N + (2 * r - 1)

/-- Witness that `(x, T)` makes `(w, S)` into a full target charge. -/
def S3dTargetWitness (E : Finset (Finset (Fin n))) (σ : Equiv.Perm (Fin n))
    (W : Finset (Fin n)) (v : Fin n) (r N : ℕ)
    (t : Σ w : Fin n, Finset (Fin n)) (x : Fin n) (T : Finset (Fin n)) : Prop :=
  x ∉ W ∧ T ∈ blocks E σ v ∧ x ∈ t.2 ∧ x ∈ T ∧
  (∀ y ∈ t.2, σ y ≤ σ x) ∧ (∀ y ∈ T, σ y ≤ σ x) ∧
  (insert x (W ∪ (t.2.erase x ∪ T.erase x))).card = N + (2 * r - 1)

/-- All full pair charges with a fixed first block and ordered pair of tracked
vertices.  It will be proved to have cardinality at most one. -/
def S3dPairFiber (E : Finset (Finset (Fin n))) (σ : Equiv.Perm (Fin n))
    (W K : Finset (Fin n)) (r N : ℕ)
    (t : Σ w : Fin n, Finset (Fin n) × Fin n) : Finset (S3dCharge n) := by
  classical
  exact Finset.univ.filter fun c => ∃ x S',
    S3dPairWitness E σ W r N t x S' ∧ c = S3dPairOutput W K t.2.1 S' x

/-- All full target charges with a fixed tracked vertex and first block. -/
def S3dTargetFiber (E : Finset (Finset (Fin n))) (σ : Equiv.Perm (Fin n))
    (W K : Finset (Fin n)) (v : Fin n) (r N : ℕ)
    (t : Σ w : Fin n, Finset (Fin n)) : Finset (S3dCharge n) := by
  classical
  exact Finset.univ.filter fun c => ∃ x T,
    S3dTargetWitness E σ W v r N t x T ∧ c = S3dTargetOutput W K t.2 T x

/-- Structural full pair charges, summed over all activation times. -/
def S3dFullPairCharges (E : Finset (Finset (Fin n))) (σ : Equiv.Perm (Fin n))
    (W K : Finset (Fin n)) (r N : ℕ) : Finset (S3dCharge n) :=
  (W.sigma fun w => (blocks E σ w).product W).biUnion (S3dPairFiber E σ W K r N)

/-- Structural full target charges, summed over all activation times. -/
def S3dFullTargetCharges (E : Finset (Finset (Fin n))) (σ : Equiv.Perm (Fin n))
    (W K : Finset (Fin n)) (v : Fin n) (r N : ℕ) : Finset (S3dCharge n) :=
  (W.sigma (blocks E σ)).biUnion (S3dTargetFiber E σ W K v r N)

lemma S3d_rank_injective (σ : Equiv.Perm (Fin n)) :
    Function.Injective (fun u => (σ u : ℕ)) := by
  intro a b hab
  exact σ.injective (Fin.ext hab)

lemma S3d_pairFiber_card_le_one {E : Finset (Finset (Fin n))}
    {σ : Equiv.Perm (Fin n)}
    (hlinear : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → (e ∩ f).card ≤ 1)
    (W K : Finset (Fin n)) (r N : ℕ)
    (t : Σ w : Fin n, Finset (Fin n) × Fin n) :
    (S3dPairFiber E σ W K r N t).card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro c hc d hd
  simp only [S3dPairFiber, mem_filter, mem_univ, true_and] at hc hd
  obtain ⟨x, S', hx, rfl⟩ := hc
  obtain ⟨x', S'', hx', rfl⟩ := hd
  have hxx : x = x' := activation_time_unique (fun u => (σ u : ℕ))
    (S3d_rank_injective σ) hx.2.2.2.1 hx'.2.2.2.1 hx.2.2.2.2.2.1
    hx'.2.2.2.2.2.1
  subst x'
  have hSS : S' = S'' := S3d_block_eq_of_common_mem hlinear hx.2.2.1 hx'.2.2.1
    hx.2.2.2.2.1 hx'.2.2.2.2.1
  subst S''
  rfl

lemma S3d_targetFiber_card_le_one {E : Finset (Finset (Fin n))}
    {σ : Equiv.Perm (Fin n)}
    (hlinear : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → (e ∩ f).card ≤ 1)
    (W K : Finset (Fin n)) (v : Fin n) (r N : ℕ)
    (t : Σ w : Fin n, Finset (Fin n)) :
    (S3dTargetFiber E σ W K v r N t).card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro c hc d hd
  simp only [S3dTargetFiber, mem_filter, mem_univ, true_and] at hc hd
  obtain ⟨x, T, hx, rfl⟩ := hc
  obtain ⟨x', T', hx', rfl⟩ := hd
  have hxx : x = x' := activation_time_unique (fun u => (σ u : ℕ))
    (S3d_rank_injective σ) hx.2.2.1 hx'.2.2.1 hx.2.2.2.2.1 hx'.2.2.2.2.1
  subst x'
  have hTT : T = T' := S3d_block_eq_of_common_mem hlinear hx.2.1 hx'.2.1
    hx.2.2.2.1 hx'.2.2.2.1
  subst T'
  rfl

/-- S3d, pair case: at most `d * N^2` full pair charges over all steps. -/
lemma S3d_fullPairCharges_card_le {E : Finset (Finset (Fin n))}
    {r d : ℕ} {σ : Equiv.Perm (Fin n)} (hE : Ordered E r d σ)
    (W K : Finset (Fin n)) (N : ℕ) (hW : W.card = N) :
    (S3dFullPairCharges E σ W K r N).card ≤ d * N ^ 2 := by
  classical
  calc
    (S3dFullPairCharges E σ W K r N).card ≤
        ∑ t ∈ W.sigma (fun w => (blocks E σ w).product W),
          (S3dPairFiber E σ W K r N t).card := by
      exact card_biUnion_le
    _ ≤ ∑ _t ∈ W.sigma (fun w => (blocks E σ w).product W), 1 := by
      apply sum_le_sum
      intro t ht
      exact S3d_pairFiber_card_le_one hE.linear W K r N t
    _ = (W.sigma fun w => (blocks E σ w).product W).card := by simp
    _ ≤ d * N ^ 2 := card_pairChargeIndex_le W (blocks E σ) d N hW
      (fun w _ => S3d_blocks_card_le hE w)

/-- S3d, target case: at most `d * N` full target charges over all steps. -/
lemma S3d_fullTargetCharges_card_le {E : Finset (Finset (Fin n))}
    {r d : ℕ} {σ : Equiv.Perm (Fin n)} (hE : Ordered E r d σ)
    (W K : Finset (Fin n)) (v : Fin n) (N : ℕ) (hW : W.card = N) :
    (S3dFullTargetCharges E σ W K v r N).card ≤ d * N := by
  classical
  calc
    (S3dFullTargetCharges E σ W K v r N).card ≤
        ∑ t ∈ W.sigma (blocks E σ), (S3dTargetFiber E σ W K v r N t).card := by
      exact card_biUnion_le
    _ ≤ ∑ _t ∈ W.sigma (blocks E σ), 1 := by
      apply sum_le_sum
      intro t ht
      exact S3d_targetFiber_card_le_one hE.linear W K v r N t
    _ = (W.sigma (blocks E σ)).card := by simp
    _ ≤ d * N := card_targetChargeIndex_le W (blocks E σ) d N hW
      (fun w _ => S3d_blocks_card_le hE w)

end PaperB.L20
