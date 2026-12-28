import L20Defs

/-!
# S6: `0 ≤ F(N) ≤ (ρ/α)^N`

This file proves `S6_F_bounds` of `Skeleton.lean` from `LemmaT.lean`.
The upper bound is `PaperB.LemmaT.lemma_T` applied to the process `proc E σ v md`;
the lower bound is nonnegativity of the decorated-product expectation on the
reachable (weight-bounded) states.
-/

open Finset
open scoped BigOperators

noncomputable section
namespace PaperB.L20

open PaperB.LemmaT

universe u

/-! ## Nonnegativity of decorated-product expectations -/

lemma S6_trackedFactor_nonneg {V : Type u} [DecidableEq V] (K : Finset V) (order : List V)
    (s : State V) (u : V) (hw : ∀ v, 0 ≤ s.weight v) :
    0 ≤ trackedFactor K order s u := by
  unfold trackedFactor
  split_ifs
  · exact hw u
  · exact hw u
  · exact zero_le_one
  · exact le_rfl

lemma S6_trackedProduct_nonneg {V : Type u} [DecidableEq V] (W K : Finset V) (future : List V)
    (s : State V) (hw : ∀ v, 0 ≤ s.weight v) :
    0 ≤ trackedProduct W K future s := by
  unfold trackedProduct
  exact Finset.prod_nonneg fun u _ => S6_trackedFactor_nonneg K future s u hw

lemma S6_expectation_nonneg {V : Type u} [DecidableEq V]
    (P : Process V) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (f : State V → ℝ)
    (hf : ∀ s, WeightBounded ρ s → 0 ≤ f s) :
    ∀ (order : List V) (s : State V),
      WeightBounded ρ s → 0 ≤ P.expectation ρ f order s := by
  intro order
  induction order with
  | nil => intro s hs; exact hf s hs
  | cons x xs ih =>
      intro s hs
      have hbf := P.branchProb_nonneg ρ s x false hs hρ0 hρ1
      have hbt := P.branchProb_nonneg ρ s x true hs hρ0 hρ1
      have hsf := P.step_weightBounded ρ s x false hs hρ0 hρ1
      have hst := P.step_weightBounded ρ s x true hs hρ0 hρ1
      simp only [Process.expectation]
      exact add_nonneg (mul_nonneg hbf (ih _ hsf)) (mul_nonneg hbt (ih _ hst))

/-! ## The order `before σ v` -/

lemma S6_before_nodup (σ : Equiv.Perm (Fin n)) (v : Fin n) : (before σ v).Nodup := by
  unfold before fullOrder
  refine List.Nodup.filter _ ?_
  exact (List.nodup_finRange n).map σ.symm.injective

lemma S6_mem_before_of_lt (σ : Equiv.Perm (Fin n)) (v : Fin n) {w : Fin n}
    (h : σ w < σ v) : w ∈ before σ v := by
  unfold before fullOrder
  rw [List.mem_filter]
  refine ⟨?_, ?_⟩
  · rw [List.mem_map]
    exact ⟨σ w, List.mem_finRange (σ w), by simp⟩
  · simpa using h

/-! ## Lower and upper bounds for `F` -/

lemma S6_F_nonneg (E : Finset (Finset (Fin n))) (σ : Equiv.Perm (Fin n)) (α ρ : ℝ)
    (hα : 0 < α) (hαρ : α ≤ ρ) (hρ : ρ < 1) (v : Fin n) (md : Bool) (N : ℕ) :
    0 ≤ F E σ v md α ρ N := by
  apply Real.sSup_nonneg
  rintro y ⟨W, K, past, future, hp, hcard, hKW, hlt, rfl⟩
  apply div_nonneg
  · exact S6_expectation_nonneg (proc E σ v md) ρ (le_trans hα.le hαρ) hρ
      (trackedProduct W K future)
      (fun s hs => S6_trackedProduct_nonneg W K future s (fun u => (hs u).1))
      past (initial α) (initial_weightBounded hα.le hαρ)
  · exact pow_nonneg hα.le N

lemma S6_F_le_pow (E : Finset (Finset (Fin n))) (σ : Equiv.Perm (Fin n)) (α ρ : ℝ)
    (hα : 0 < α) (hαρ : α ≤ ρ) (hρ : ρ < 1) (v : Fin n) (md : Bool) (N : ℕ) :
    F E σ v md α ρ N ≤ (ρ / α) ^ N := by
  apply Real.sSup_le
  · rintro y ⟨W, K, past, future, hp, hcard, hKW, hlt, rfl⟩
    rw [← hcard]
    exact lemma_T (proc E σ v md) hα hαρ hρ past future W K
      (by rw [hp]; exact S6_before_nodup σ v)
      hKW
      (fun w hwW _ => by rw [hp]; exact S6_mem_before_of_lt σ v (hlt w hwW))
  · exact pow_nonneg (div_nonneg (le_trans hα.le hαρ) hα.le) N

theorem S6_F_bounds_proof (E : Finset (Finset (Fin n))) (σ : Equiv.Perm (Fin n)) (α ρ : ℝ)
    (hα : 0 < α) (hαρ : α ≤ ρ) (hρ : ρ < 1) (v : Fin n) (md : Bool) (N : ℕ) :
    0 ≤ F E σ v md α ρ N ∧ F E σ v md α ρ N ≤ (ρ / α) ^ N :=
  ⟨S6_F_nonneg E σ α ρ hα hαρ hρ v md N, S6_F_le_pow E σ α ρ hα hαρ hρ v md N⟩

end PaperB.L20
