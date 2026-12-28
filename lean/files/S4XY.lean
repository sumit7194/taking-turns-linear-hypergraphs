import L20Defs
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# H1 helper: bounds for `X`, `Y` and the logarithm inequality

Elementary facts about the Skeleton definitions `X` and `Y`:
- the `X`-sum has at most one nonzero term (unique maximum in the order `σ`);
- `0 ≤ X ≤ ρ` on weight-bounded states;
- `-log(1-x) ≤ (-log(1-ρ)/ρ) x` for `0 ≤ x ≤ ρ < 1`;
- `0 ≤ Y` and `Y ≤ κ * ∑ X` on weight-bounded states.
-/

open Finset
open scoped BigOperators
open PaperB.LemmaT

noncomputable section
namespace PaperB.L20.S4

variable {n : ℕ}

/-- The filtered set in `X` has at most one element: the maximal vertex of `S`
under `σ` is unique. -/
lemma X_filter_card_le_one (σ : Equiv.Perm (Fin n)) (s : State (Fin n)) (S : Finset (Fin n)) :
    (S.filter (fun z => (∀ y ∈ S, σ y ≤ σ z) ∧ S.erase z ⊆ s.chosen)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro z hz y hy
  simp only [Finset.mem_filter] at hz hy
  apply σ.injective
  exact le_antisymm (hy.2.1 z hz.1) (hz.2.1 y hy.1)

/-- `X ≤ ρ`, with no weight-boundedness assumption. -/
lemma X_le_rho (σ : Equiv.Perm (Fin n)) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (s : State (Fin n))
    (S : Finset (Fin n)) :
    X σ ρ s S ≤ ρ := by
  unfold X
  have hcard := X_filter_card_le_one σ s S
  calc
    (∑ z ∈ S.filter (fun z => (∀ y ∈ S, σ y ≤ σ z) ∧ S.erase z ⊆ s.chosen),
        min (s.weight z) ρ)
        ≤ ∑ z ∈ S.filter (fun z => (∀ y ∈ S, σ y ≤ σ z) ∧ S.erase z ⊆ s.chosen), ρ := by
          apply Finset.sum_le_sum
          intro z _
          exact min_le_right _ _
    _ = ((S.filter (fun z => (∀ y ∈ S, σ y ≤ σ z) ∧
          S.erase z ⊆ s.chosen)).card : ℝ) * ρ := by
          simp
    _ ≤ 1 * ρ := by
          apply mul_le_mul_of_nonneg_right _ hρ0
          exact_mod_cast hcard
    _ = ρ := by ring

/-- `0 ≤ X` on weight-bounded states. -/
lemma X_nonneg (σ : Equiv.Perm (Fin n)) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (s : State (Fin n))
    (hs : WeightBounded ρ s) (S : Finset (Fin n)) :
    0 ≤ X σ ρ s S := by
  unfold X
  apply Finset.sum_nonneg
  intro z _
  exact le_min (hs z).1 hρ0

/-- `-log(1-x) ≥ 0` for `0 ≤ x ≤ 1`. -/
lemma neg_log_one_sub_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1) : 0 ≤ -Real.log (1 - x) := by
  rcases lt_or_eq_of_le hx with hlt | heq
  · have hle : 1 - x ≤ 1 := by linarith
    have hpos : 0 ≤ 1 - x := by linarith
    have h := Real.log_nonpos hpos hle
    linarith
  · rw [← heq]
    simp

/-- Concavity inequality: for `0 ≤ x ≤ ρ < 1`,
`-log (1-x) ≤ (-log (1-ρ) / ρ) * x`. -/
lemma neg_log_one_sub_le_mul {x rho : ℝ} (hx0 : 0 ≤ x) (hxr : x ≤ rho)
    (hr0 : 0 < rho) (hr1 : rho < 1) :
    -Real.log (1 - x) ≤ (-Real.log (1 - rho) / rho) * x := by
  have h1rho : 0 < 1 - rho := sub_pos.mpr hr1
  have h1x : 0 < 1 - x := by linarith
  rcases eq_or_lt_of_le hx0 with hx | hxpos
  · rw [← hx]
    simp
  rcases eq_or_lt_of_le hxr with hxr' | hxrlt
  · rw [hxr']
    have hcancel : (-Real.log (1 - rho) / rho) * rho = -Real.log (1 - rho) := by
      field_simp [hr0.ne']
    rw [hcancel]
  · have hsec := strictConcaveOn_log_Ioi.secant_strict_mono (a := 1)
      (x := 1 - rho) (y := 1 - x)
      (by simp : (1 : ℝ) ∈ Set.Ioi (0 : ℝ)) h1rho h1x
      (by linarith : 1 - rho ≠ 1) (by linarith : 1 - x ≠ 1)
      (by linarith : 1 - rho < 1 - x)
    rw [Real.log_one, sub_zero, sub_zero] at hsec
    have hsec2 : (-Real.log (1 - x)) / x < (-Real.log (1 - rho)) / rho := by
      calc
        (-Real.log (1 - x)) / x = Real.log (1 - x) / (-x) := by
          rw [neg_div, div_neg]
        _ = Real.log (1 - x) / ((1 - x) - 1) := by
          congr 1
          ring
        _ < Real.log (1 - rho) / ((1 - rho) - 1) := hsec
        _ = (-Real.log (1 - rho)) / rho := by
          rw [show (1 - rho) - 1 = -rho by ring, div_neg, neg_div]
    have hlt : -Real.log (1 - x) < (-Real.log (1 - rho) / rho) * x := by
      rw [div_lt_iff₀ hxpos] at hsec2
      simpa [mul_comm] using hsec2
    exact hlt.le

/-- The logarithm bound applied to one block of `Y`. -/
lemma neg_log_one_sub_X_le (σ : Equiv.Perm (Fin n)) {ρ : ℝ} (hρpos : 0 < ρ) (hρ1 : ρ < 1)
    (s : State (Fin n)) (hs : WeightBounded ρ s) (S : Finset (Fin n)) :
    -Real.log (1 - X σ ρ s S) ≤ (-Real.log (1 - ρ) / ρ) * X σ ρ s S :=
  neg_log_one_sub_le_mul (X_nonneg σ hρpos.le s hs S) (X_le_rho σ hρpos.le s S) hρpos hρ1

/-- `Y ≥ 0` on weight-bounded states. -/
lemma Y_nonneg (E : Finset (Finset (Fin n))) (σ : Equiv.Perm (Fin n)) (v : Fin n)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (s : State (Fin n)) (hs : WeightBounded ρ s) :
    0 ≤ Y E σ v ρ s := by
  unfold Y
  apply Finset.sum_nonneg
  intro S _
  apply neg_log_one_sub_nonneg (X_nonneg σ hρ0 s hs S)
  have hXle := X_le_rho σ hρ0 s S
  linarith

/-- `Y ≤ κ * ∑ X` on weight-bounded states, with `κ = -log(1-ρ)/ρ`. -/
lemma Y_le_kappa_mul (E : Finset (Finset (Fin n))) (σ : Equiv.Perm (Fin n)) (v : Fin n)
    {ρ : ℝ} (hρpos : 0 < ρ) (hρ1 : ρ < 1) (s : State (Fin n)) (hs : WeightBounded ρ s) :
    Y E σ v ρ s ≤
      (-Real.log (1 - ρ) / ρ) * ∑ S ∈ blocks E σ v, X σ ρ s S := by
  unfold Y
  calc
    (∑ S ∈ blocks E σ v, -Real.log (1 - X σ ρ s S))
        ≤ ∑ S ∈ blocks E σ v, (-Real.log (1 - ρ) / ρ) * X σ ρ s S := by
          apply Finset.sum_le_sum
          intro S _
          exact neg_log_one_sub_X_le σ hρpos hρ1 s hs S
    _ = (-Real.log (1 - ρ) / ρ) * ∑ S ∈ blocks E σ v, X σ ρ s S := by
          rw [Finset.mul_sum]

end PaperB.L20.S4
