import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace PaperB

/-- Conditional-expectation algebra for an ordinary (unforced) Case 2 step.
Here `A = 1-q`, `B = 1-ρ`, and there are `k+1` activated tracked vertices.
The chosen branch contributes zero. -/
lemma case_two_expectation (A B Z : ℝ) (k : ℕ)
    (hB : 0 < B) (hBA : B ≤ A) (hZ : 0 ≤ Z) :
    A * (Z / A ^ (k + 1)) ≤ Z / B ^ k := by
  have hA : 0 < A := hB.trans_le hBA
  calc
    A * (Z / A ^ (k + 1)) = Z / A ^ k := by
      rw [pow_succ]
      field_simp
    _ ≤ Z / B ^ k := by
      apply (div_le_div_iff₀ (pow_pos hA k) (pow_pos hB k)).mpr
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hB.le hBA k) hZ

/-- The same estimate after including the penalty weights in a `WeightedTree`.
The not-chosen child has value `Z / A^(k+1)` and penalty `l+k`; the chosen
child has value zero.  Its penalty is irrelevant and is denoted `l'`. -/
lemma case_two_weighted_step (A B Z : ℝ) (k l l' : ℕ)
    (hB : 0 < B) (hBA : B ≤ A) (hZ : 0 ≤ Z) :
    A * ((Z / A ^ (k + 1)) * B ^ (l + k)) +
        (1 - A) * (0 * B ^ l') ≤ Z * B ^ l := by
  have hmain := case_two_expectation A B Z k hB hBA hZ
  have hpow : 0 ≤ B ^ (l + k) := pow_nonneg hB.le _
  have hmul := mul_le_mul_of_nonneg_right hmain hpow
  have hBk : B ^ k ≠ 0 := ne_of_gt (pow_pos hB k)
  calc
    A * ((Z / A ^ (k + 1)) * B ^ (l + k)) +
        (1 - A) * (0 * B ^ l') =
        (A * (Z / A ^ (k + 1))) * B ^ (l + k) := by ring
    _ ≤ (Z / B ^ k) * B ^ (l + k) := hmul
    _ = Z * B ^ l := by
      rw [pow_add]
      field_simp

/-- Case 1 at a tracked nonmaximum: an ordinary Bernoulli choice replaces
weight `a` by an indicator, and its expectation is `min a ρ ≤ a`. -/
lemma case_one_tracked_factor (a ρ : ℝ) (ha : 0 ≤ a) (hρ₀ : 0 ≤ ρ)
    (hρ₁ : ρ ≤ 1) :
    let q := min a ρ
    0 ≤ q ∧ q ≤ 1 ∧ (1 - q) * 0 + q * 1 ≤ a := by
  dsimp
  have hmin : min a ρ ≤ a := min_le_left _ _
  have hq₀ : 0 ≤ min a ρ := le_min ha hρ₀
  have hq₁ : min a ρ ≤ 1 := (min_le_right _ _).trans hρ₁
  exact ⟨hq₀, hq₁, by simpa using hmin⟩

end PaperB
