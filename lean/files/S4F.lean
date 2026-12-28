import S4Blocks

/-! The decorated-product estimate for a family of at most `m` blocks. -/

open Finset
open scoped BigOperators
open PaperB.LemmaT

noncomputable section
namespace PaperB.L20.S4

universe u

lemma expectation_one {V : Type u} [DecidableEq V] (P : Process V) (ρ : ℝ) :
    ∀ (order : List V) (s : State V),
      P.expectation ρ (fun _ => (1 : ℝ)) order s = 1 := by
  intro order
  induction order with
  | nil => intro s; rfl
  | cons x xs ih =>
      intro s
      simp only [Process.expectation, ih]
      rw [← add_mul, P.branchProb_false_add_true, one_mul]

lemma expectation_sum {V : Type u} [DecidableEq V] (P : Process V) (ρ : ℝ)
    {ι : Type*} (t : Finset ι) (f : ι → State V → ℝ) :
    ∀ (order : List V) (s : State V),
      P.expectation ρ (fun s => ∑ i ∈ t, f i s) order s =
        ∑ i ∈ t, P.expectation ρ (f i) order s := by
  intro order
  induction order with
  | nil => intro s; rfl
  | cons x xs ih =>
      intro s
      simp only [Process.expectation, ih]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]

lemma Process.expectation_congr_weightBounded {V : Type u} [DecidableEq V]
    (P : Process V) (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (f g : State V → ℝ)
    (hfg : ∀ s, WeightBounded ρ s → f s = g s) :
    ∀ (order : List V) (s : State V), WeightBounded ρ s →
      P.expectation ρ f order s = P.expectation ρ g order s := by
  intro order
  induction order with
  | nil => intro s hs; exact hfg s hs
  | cons x xs ih =>
      intro s hs
      simp only [Process.expectation]
      rw [ih _ (P.step_weightBounded ρ s x false hs hρ₀ hρ₁),
        ih _ (P.step_weightBounded ρ s x true hs hρ₀ hρ₁)]

variable {n : ℕ}

lemma fullOrder_nodup (σ : Equiv.Perm (Fin n)) : (fullOrder σ).Nodup := by
  rw [fullOrder]
  exact (List.nodup_finRange n).map σ.symm.injective

lemma before_nodup (σ : Equiv.Perm (Fin n)) (v : Fin n) : (before σ v).Nodup :=
  (fullOrder_nodup σ).filter _

lemma mem_fullOrder (σ : Equiv.Perm (Fin n)) (u : Fin n) : u ∈ fullOrder σ := by
  rw [fullOrder]
  exact List.mem_map.mpr ⟨σ u, by simp, by simp⟩

lemma mem_before (σ : Equiv.Perm (Fin n)) (v u : Fin n) :
    u ∈ before σ v ↔ σ u < σ v := by
  rw [before, List.mem_filter, decide_eq_true_eq]
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨mem_fullOrder σ u, h⟩

lemma F_bddAbove (E : Finset (Finset (Fin n))) (σ : Equiv.Perm (Fin n)) (v : Fin n) (md : Bool)
    (α ρ : ℝ) (hα : 0 < α) (hαρ : α ≤ ρ) (hρ : ρ < 1) (N : ℕ) :
    BddAbove {y : ℝ | ∃ (W K : Finset (Fin n)) (past future : List (Fin n)),
      past ++ future = before σ v ∧ W.card = N ∧ K ⊆ W ∧ (∀ w ∈ W, σ w < σ v) ∧
      y = (proc E σ v md).expectation ρ (trackedProduct W K future) past (initial α) / α ^ N} := by
  refine ⟨(ρ / α) ^ N, ?_⟩
  rintro y ⟨W, K, past, future, hsplit, hcard, hKW, hlt, rfl⟩
  have hnodup : (past ++ future).Nodup := by
    rw [hsplit]
    exact before_nodup σ v
  have huntreated : ∀ w ∈ W, w ∉ K → w ∈ past ++ future := by
    intro w hwW _
    rw [hsplit]
    exact (mem_before σ v w).mpr (hlt w hwW)
  rw [← hcard]
  exact lemma_T (proc E σ v md) hα hαρ hρ past future W K hnodup hKW huntreated

lemma le_F (E : Finset (Finset (Fin n))) (σ : Equiv.Perm (Fin n)) (v : Fin n) (md : Bool)
    (α ρ : ℝ) (hα : 0 < α) (hαρ : α ≤ ρ) (hρ : ρ < 1)
    {W K : Finset (Fin n)} {past future : List (Fin n)} {N : ℕ}
    (hsplit : past ++ future = before σ v) (hcard : W.card = N) (hKW : K ⊆ W)
    (hlt : ∀ w ∈ W, σ w < σ v) :
    (proc E σ v md).expectation ρ (trackedProduct W K future) past (initial α) / α ^ N ≤
      F E σ v md α ρ N := by
  apply le_csSup (F_bddAbove E σ v md α ρ hα hαρ hρ N)
  exact ⟨W, K, past, future, hsplit, hcard, hKW, hlt, rfl⟩

lemma expectation_prod_X_le (E : Finset (Finset (Fin n))) (r d : ℕ)
    (σ : Equiv.Perm (Fin n)) (hr : 2 ≤ r) (hE : Ordered E r d σ)
    (α ρ : ℝ) (hα : 0 < α) (hαρ : α ≤ ρ) (hρ : ρ ≤ 1 / 2)
    (v : Fin n) (m : ℕ) (M : ℝ) (hM : 1 ≤ M)
    (hF : ∀ N, 1 ≤ N → N ≤ r * m → F E σ v true α ρ N ≤ M)
    {𝒮 : Finset (Finset (Fin n))} (h𝒮 : 𝒮 ⊆ blocks E σ v)
    (hcard : 𝒮.card ≤ m) :
    (proc E σ v true).expectation ρ (fun s => ∏ S ∈ 𝒮, X σ ρ s S)
      (before σ v) (initial α) ≤ M * α ^ (r * 𝒮.card) := by
  classical
  have hρ₁ : ρ < 1 := by linarith
  have hρ₀ : 0 ≤ ρ := hα.le.trans hαρ
  by_cases hzero : 𝒮.card = 0
  · have h𝒮empty : 𝒮 = ∅ := Finset.card_eq_zero.mp hzero
    subst 𝒮
    simp only [Finset.prod_empty, Nat.mul_zero, pow_zero, mul_one]
    rw [expectation_one]
    simpa using hM
  · have hcardpos : 1 ≤ 𝒮.card := Nat.one_le_iff_ne_zero.mpr hzero
    let W := 𝒮.biUnion (fun S => S)
    let K := blockMaxima σ 𝒮
    have hWcard : W.card = r * 𝒮.card := card_biUnion_blocks hE h𝒮
    have hKW : K ⊆ W := blockMaxima_subset
    have hWlt : ∀ w ∈ W, σ w < σ v := by
      intro w hw
      rcases mem_biUnion.mp hw with ⟨S, hS, hwS⟩
      exact block_mem_lt (h𝒮 hS) hwS
    have hNr : 1 ≤ r * 𝒮.card := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) hzero)
    have hNrm : r * 𝒮.card ≤ r * m := Nat.mul_le_mul_left r hcard
    have hdiv :
        (proc E σ v true).expectation ρ (trackedProduct W K []) (before σ v) (initial α) /
          α ^ (r * 𝒮.card) ≤ M := by
      apply (le_F E σ v true α ρ hα hαρ hρ₁ (by simp) hWcard hKW hWlt).trans
      exact hF (r * 𝒮.card) hNr hNrm
    have hbound :
        (proc E σ v true).expectation ρ (trackedProduct W K []) (before σ v) (initial α) ≤
          M * α ^ (r * 𝒮.card) :=
      (div_le_iff₀ (pow_pos hα (r * 𝒮.card))).mp hdiv
    have heq :
        (proc E σ v true).expectation ρ (fun s => ∏ S ∈ 𝒮, X σ ρ s S)
          (before σ v) (initial α) =
        (proc E σ v true).expectation ρ (trackedProduct W K []) (before σ v) (initial α) := by
      apply Process.expectation_congr_weightBounded (proc E σ v true) ρ hρ₀ hρ₁
      · intro s hs
        exact prod_X_eq_trackedProduct hE (by omega) h𝒮 hs
      · exact initial_weightBounded hα.le hαρ
    rw [heq]
    exact hbound


/-- The same support estimate indexed by the finite subtype of blocks. -/
lemma expectation_prod_X_subtype_le (E : Finset (Finset (Fin n))) (r d : ℕ)
    (σ : Equiv.Perm (Fin n)) (hr : 2 ≤ r) (hE : Ordered E r d σ)
    (α ρ : ℝ) (hα : 0 < α) (hαρ : α ≤ ρ) (hρ : ρ ≤ 1 / 2)
    (v : Fin n) (m : ℕ) (M : ℝ) (hM : 1 ≤ M)
    (hF : ∀ N, 1 ≤ N → N ≤ r * m → F E σ v true α ρ N ≤ M)
    (R : Finset {S : Finset (Fin n) // S ∈ blocks E σ v}) (hcard : R.card ≤ m) :
    (proc E σ v true).expectation ρ (fun s => ∏ S ∈ R, X σ ρ s S.val)
      (before σ v) (initial α) ≤ M * α ^ (r * R.card) := by
  classical
  let 𝒮 := R.image Subtype.val
  have h𝒮 : 𝒮 ⊆ blocks E σ v := by
    intro S hS
    rcases mem_image.mp hS with ⟨T, hT, rfl⟩
    exact T.property
  have hcard𝒮 : 𝒮.card = R.card := by
    exact Finset.card_image_of_injective R Subtype.val_injective
  have hprod : (fun s => ∏ S ∈ 𝒮, X σ ρ s S) =
      (fun s => ∏ S ∈ R, X σ ρ s S.val) := by
    funext s
    dsimp [𝒮]
    rw [Finset.prod_image Subtype.val_injective.injOn]
  rw [← hprod]
  simpa only [hcard𝒮] using
    expectation_prod_X_le E r d σ hr hE α ρ hα hαρ hρ v m M hM hF h𝒮
      (hcard𝒮 ▸ hcard)

end PaperB.L20.S4
