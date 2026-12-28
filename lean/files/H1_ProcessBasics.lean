import LemmaT

/-!
# H1 helper: elementary process facts

Small facts about `Process`/`State` used by S1, S2, S4 and S6:
nonnegativity of expectations of nonnegative functions, persistence of a
zero weight, and the vanishing of `step`/`branchProb` lemmas at weight zero.
No statement from `Skeleton.lean` is changed or assumed.
-/

open Finset
open scoped BigOperators

namespace PaperB.LemmaT
noncomputable section

universe u

variable {V : Type u} [DecidableEq V]

/-- Expectation of a pointwise nonnegative function is nonnegative on
weight-bounded states. -/
lemma Process.expectation_nonneg (P : Process V) (ρ : ℝ) (f : State V → ℝ)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    ∀ (order : List V) (s : State V), WeightBounded ρ s →
      (∀ t, WeightBounded ρ t → 0 ≤ f t) →
      0 ≤ P.expectation ρ f order s := by
  intro order
  induction order with
  | nil =>
      intro s hs hf
      exact hf s hs
  | cons x xs ih =>
      intro s hs hf
      have hbf := P.branchProb_nonneg ρ s x false hs hρ₀ hρ₁
      have hbt := P.branchProb_nonneg ρ s x true hs hρ₀ hρ₁
      simp only [Process.expectation]
      exact add_nonneg
        (mul_nonneg hbf (ih _ (P.step_weightBounded ρ s x false hs hρ₀ hρ₁) hf))
        (mul_nonneg hbt (ih _ (P.step_weightBounded ρ s x true hs hρ₀ hρ₁) hf))

/-- A pointwise nonnegative function has nonnegative expectation on any
state which is already weight-bounded, in the form used for `trackedProduct`. -/
lemma Process.expectation_nonneg' (P : Process V) (ρ : ℝ) (f : State V → ℝ)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (order : List V) (s : State V)
    (hs : WeightBounded ρ s) (hf : ∀ t, 0 ≤ f t) :
    0 ≤ P.expectation ρ f order s :=
  P.expectation_nonneg ρ f hρ₀ hρ₁ order s hs (fun t _ => hf t)

/-- Sum of expectations of a finite family. -/
lemma Process.expectation_sum (P : Process V) (ρ : ℝ) {ι : Type*}
    (t : Finset ι) (f : ι → State V → ℝ) :
    ∀ (order : List V) (s : State V),
      P.expectation ρ (fun s => ∑ i ∈ t, f i s) order s =
        ∑ i ∈ t, P.expectation ρ (f i) order s := by
  intro order
  induction order with
  | nil =>
      intro s
      rfl
  | cons x xs ih =>
      intro s
      simp only [Process.expectation, ih]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]

/-- Constant `1` has expectation `1`. -/
lemma Process.expectation_one (P : Process V) (ρ : ℝ) :
    ∀ (order : List V) (s : State V),
      P.expectation ρ (fun _ => (1 : ℝ)) order s = 1 := by
  intro order
  induction order with
  | nil => intro s; rfl
  | cons x xs ih =>
      intro s
      simp only [Process.expectation, ih]
      rw [← add_mul, P.branchProb_false_add_true, one_mul]

/-- Once a vertex has weight zero, every step preserves weight zero. -/
lemma Process.step_weight_eq_zero (P : Process V) (ρ : ℝ) (s : State V) (x w : V)
    (b : Bool) (hρ₀ : 0 ≤ ρ) (hw : s.weight w = 0) :
    (P.step ρ s x b).weight w = 0 := by
  by_cases hact : P.activates s x w = true
  · cases b with
    | false =>
        have hstep : (P.step ρ s x false).weight w =
            min ρ (s.weight w / (1 - P.q ρ s x)) := by
          simp [Process.step, hact]
        rw [hstep, hw, zero_div, min_eq_right hρ₀]
    | true =>
        simp [Process.step, hact]
  · have hact' : P.activates s x w = false := by
      cases h : P.activates s x w <;> simp_all
    simp [Process.step, hact', hw]

/-- If the current weight is zero, the selected branch has probability zero. -/
lemma Process.branchProb_true_eq_zero_of_weight_zero (P : Process V) (ρ : ℝ) (s : State V) (x : V)
    (hρ₀ : 0 ≤ ρ) (hx0 : s.weight x = 0) :
    P.branchProb ρ s x true = 0 := by
  have hq : P.q ρ s x = 0 := by
    simp [Process.q, hx0, min_eq_left hρ₀]
  cases hf : P.forcedOut s x <;> simp [Process.branchProb, choiceProb, hf, hq]

/-- The selected step sets every activated weight to zero. -/
lemma Process.step_true_weight_eq_zero_of_activates (P : Process V) (ρ : ℝ) (s : State V)
    (x w : V) (hact : P.activates s x w = true) :
    (P.step ρ s x true).weight w = 0 := by
  simp [Process.step, hact]

/-- The nonselected step divides every activated weight by `1 - q`, capped at `ρ`. -/
lemma Process.step_false_weight_of_activates (P : Process V) (ρ : ℝ) (s : State V)
    (x w : V) (hact : P.activates s x w = true) :
    (P.step ρ s x false).weight w = min ρ (s.weight w / (1 - P.q ρ s x)) := by
  simp [Process.step, hact]

/-- A nonactivated weight is unchanged on either branch. -/
lemma Process.step_weight_of_not_activates (P : Process V) (ρ : ℝ) (s : State V)
    (x w : V) (b : Bool) (hact : P.activates s x w = false) :
    (P.step ρ s x b).weight w = s.weight w := by
  cases b <;> simp [Process.step, hact]

/-- Weights stay nonnegative from a nonnegative starting state. -/
lemma Process.step_weight_nonneg (P : Process V) (ρ : ℝ) (s : State V) (x w : V) (b : Bool)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hw : 0 ≤ s.weight w) :
    0 ≤ (P.step ρ s x b).weight w := by
  by_cases hact : P.activates s x w = true
  · cases b with
    | false =>
        have hq1 : 0 < 1 - P.q ρ s x := by
          have := P.q_lt_one ρ s x hρ₁
          linarith
        have hstep : (P.step ρ s x false).weight w =
            min ρ (s.weight w / (1 - P.q ρ s x)) := by
          simp [Process.step, hact]
        rw [hstep]
        exact le_min hρ₀ (div_nonneg hw hq1.le)
    | true =>
        have hstep : (P.step ρ s x true).weight w = 0 := by
          simp [Process.step, hact]
        rw [hstep]
  · have hact' : P.activates s x w = false := by
      cases h : P.activates s x w <;> simp_all
    simpa [Process.step, hact'] using hw

end
end PaperB.LemmaT
