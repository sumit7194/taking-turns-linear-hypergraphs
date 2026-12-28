import L20Defs
import H1_ProcessBasics

/-!
# H1 helper: elementary properties of `F`

Basic facts about the Skeleton definition `F`:
- the canonical order lists are duplicate-free and contain every vertex;
- the defining set of `F` is bounded above by `(ρ/α)^N` (Lemma T);
- `0 ≤ F ≤ (ρ/α)^N`;
- any decorated expectation is bounded by `F` (`le_F`), and `F` can be
  bounded via `F_le`.
-/

open Finset
open scoped BigOperators
open PaperB.LemmaT

noncomputable section
namespace PaperB.L20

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

lemma fullOrder_length (σ : Equiv.Perm (Fin n)) : (fullOrder σ).length = n := by
  simp [fullOrder]

/-- The defining set of `F` is bounded above by `(ρ/α)^N`. -/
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

/-- `F` is nonnegative. -/
lemma F_nonneg (E : Finset (Finset (Fin n))) (σ : Equiv.Perm (Fin n)) (v : Fin n) (md : Bool)
    (α ρ : ℝ) (hα : 0 < α) (hαρ : α ≤ ρ) (hρ : ρ < 1) (N : ℕ) :
    0 ≤ F E σ v md α ρ N := by
  have hρ0 : 0 ≤ ρ := le_trans hα.le hαρ
  unfold F
  apply Real.sSup_nonneg
  rintro y ⟨W, K, past, future, hsplit, hcard, hKW, hlt, rfl⟩
  apply div_nonneg _ (pow_nonneg hα.le N)
  refine (proc E σ v md).expectation_nonneg ρ (trackedProduct W K future) hρ0 hρ past
    (initial α) (initial_weightBounded hα.le hαρ) ?_
  intro t ht
  unfold trackedProduct
  apply Finset.prod_nonneg
  intro u _
  unfold trackedFactor
  split_ifs
  · exact (ht u).1
  · exact (ht u).1
  · exact zero_le_one
  · exact le_rfl

/-- `F(N) ≤ (ρ/α)^N`: the first half of S6. -/
lemma F_le_pow (E : Finset (Finset (Fin n))) (σ : Equiv.Perm (Fin n)) (v : Fin n) (md : Bool)
    (α ρ : ℝ) (hα : 0 < α) (hαρ : α ≤ ρ) (hρ : ρ < 1) (N : ℕ) :
    F E σ v md α ρ N ≤ (ρ / α) ^ N := by
  have hρ0 : 0 ≤ ρ := le_trans hα.le hαρ
  have hpow : 0 ≤ (ρ / α) ^ N := pow_nonneg (div_nonneg hρ0 hα.le) N
  unfold F
  by_cases hne : {y : ℝ | ∃ (W K : Finset (Fin n)) (past future : List (Fin n)),
      past ++ future = before σ v ∧ W.card = N ∧ K ⊆ W ∧ (∀ w ∈ W, σ w < σ v) ∧
      y = (proc E σ v md).expectation ρ (trackedProduct W K future) past (initial α) / α ^ N}.Nonempty
  · apply csSup_le hne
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
  · have hempty : {y : ℝ | ∃ (W K : Finset (Fin n)) (past future : List (Fin n)),
        past ++ future = before σ v ∧ W.card = N ∧ K ⊆ W ∧ (∀ w ∈ W, σ w < σ v) ∧
        y = (proc E σ v md).expectation ρ (trackedProduct W K future) past (initial α) / α ^ N} = ∅ := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hy
      exact hne ⟨y, hy⟩
    rw [hempty, Real.sSup_empty]
    exact hpow

/-- Any decorated expectation is bounded by `F`. -/
lemma le_F (E : Finset (Finset (Fin n))) (σ : Equiv.Perm (Fin n)) (v : Fin n) (md : Bool)
    (α ρ : ℝ) (hα : 0 < α) (hαρ : α ≤ ρ) (hρ : ρ < 1)
    {W K : Finset (Fin n)} {past future : List (Fin n)} {N : ℕ}
    (hsplit : past ++ future = before σ v) (hcard : W.card = N) (hKW : K ⊆ W)
    (hlt : ∀ w ∈ W, σ w < σ v) :
    (proc E σ v md).expectation ρ (trackedProduct W K future) past (initial α) / α ^ N ≤
      F E σ v md α ρ N := by
  apply le_csSup (F_bddAbove E σ v md α ρ hα hαρ hρ N)
  exact ⟨W, K, past, future, hsplit, hcard, hKW, hlt, rfl⟩

/-- To upper-bound `F`, it suffices to upper-bound every decorated expectation. -/
lemma F_le (E : Finset (Finset (Fin n))) (σ : Equiv.Perm (Fin n)) (v : Fin n) (md : Bool)
    (α ρ : ℝ) (hα : 0 < α) (hαρ : α ≤ ρ) (hρ : ρ < 1)
    {N : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ (W K : Finset (Fin n)) (past future : List (Fin n)),
      past ++ future = before σ v → W.card = N → K ⊆ W →
      (∀ w ∈ W, σ w < σ v) →
      (proc E σ v md).expectation ρ (trackedProduct W K future) past (initial α) / α ^ N ≤ c) :
    F E σ v md α ρ N ≤ c := by
  unfold F
  by_cases hne : {y : ℝ | ∃ (W K : Finset (Fin n)) (past future : List (Fin n)),
      past ++ future = before σ v ∧ W.card = N ∧ K ⊆ W ∧ (∀ w ∈ W, σ w < σ v) ∧
      y = (proc E σ v md).expectation ρ (trackedProduct W K future) past (initial α) / α ^ N}.Nonempty
  · apply csSup_le hne
    rintro y ⟨W, K, past, future, hsplit, hcard, hKW, hlt, rfl⟩
    exact h W K past future hsplit hcard hKW hlt
  · have hempty : {y : ℝ | ∃ (W K : Finset (Fin n)) (past future : List (Fin n)),
        past ++ future = before σ v ∧ W.card = N ∧ K ⊆ W ∧ (∀ w ∈ W, σ w < σ v) ∧
        y = (proc E σ v md).expectation ρ (trackedProduct W K future) past (initial α) / α ^ N} = ∅ := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hy
      exact hne ⟨y, hy⟩
    rw [hempty, Real.sSup_empty]
    exact hc

end PaperB.L20
