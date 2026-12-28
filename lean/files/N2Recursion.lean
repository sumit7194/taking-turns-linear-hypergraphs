import OneStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace PaperB

/-- Bernoulli's union-bound inequality in the exact form used by the
external-step estimate. -/
lemma one_sub_pow_le_mul (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (J : ℕ) :
    1 - (1 - q) ^ J ≤ (J : ℝ) * q := by
  induction J with
  | zero => simp
  | succ J ih =>
      have hA₀ : 0 ≤ 1 - q := by linarith
      have hA₁ : 1 - q ≤ 1 := by linarith
      have hp₁ : (1 - q) ^ J ≤ 1 := pow_le_one₀ hA₀ hA₁
      have hpq : (1 - q) ^ J * q ≤ q := by
        simpa using mul_le_mul_of_nonneg_right hp₁ hq₀
      rw [pow_succ]
      push_cast
      nlinarith

/-- Divide Bernoulli's inequality by `(1-q)^J`. -/
lemma one_div_pow_sub_one_le (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q < 1) (J : ℕ) :
    1 / (1 - q) ^ J - 1 ≤ (J : ℝ) * q * (1 / (1 - q) ^ J) := by
  have hA : 0 < 1 - q := by linarith
  have hp : 0 < (1 - q) ^ J := pow_pos hA J
  have hb := one_sub_pow_le_mul q hq₀ hq₁.le J
  have hd : (1 - (1 - q) ^ J) / (1 - q) ^ J ≤
      ((J : ℝ) * q) / (1 - q) ^ J :=
    div_le_div_of_nonneg_right hb hp.le
  calc
    1 / (1 - q) ^ J - 1 = (1 - (1 - q) ^ J) / (1 - q) ^ J := by
      field_simp
    _ ≤ ((J : ℝ) * q) / (1 - q) ^ J := hd
    _ = (J : ℝ) * q * (1 / (1 - q) ^ J) := by ring

/-- Monotonicity of the reciprocal-power denominator, including the change
from exponent `J` to the uniform exponent `N`. -/
lemma one_div_pow_le_one_div_pow_of_le (q ρ : ℝ) (J N : ℕ)
    (hq₀ : 0 ≤ q) (hqr : q ≤ ρ) (hρ₁ : ρ < 1) (hJN : J ≤ N) :
    1 / (1 - q) ^ J ≤ 1 / (1 - ρ) ^ N := by
  have hb : 0 < 1 - ρ := by linarith
  have hb₁ : 1 - ρ ≤ 1 := by linarith
  have hbA : 1 - ρ ≤ 1 - q := by linarith
  have h₁ : (1 - ρ) ^ N ≤ (1 - ρ) ^ J :=
    pow_le_pow_of_le_one hb.le hb₁ hJN
  have h₂ : (1 - ρ) ^ J ≤ (1 - q) ^ J :=
    pow_le_pow_left₀ hb.le hbA J
  exact one_div_le_one_div_of_le (pow_pos hb N) (h₁.trans h₂)

/-- Quantitative external-step increase in Section 6.3. -/
theorem external_step_increase (q ρ Z : ℝ) (J N : ℕ)
    (hq₀ : 0 ≤ q) (hqr : q ≤ ρ) (hρ₁ : ρ < 1)
    (hZ : 0 ≤ Z) (hJN : J ≤ N) :
    Z / (1 - q) ^ J ≤
      Z + (J : ℝ) * q * (1 / (1 - ρ) ^ N) * Z := by
  have hq₁ : q < 1 := hqr.trans_lt hρ₁
  have hbase := one_div_pow_sub_one_le q hq₀ hq₁ J
  have hmono := one_div_pow_le_one_div_pow_of_le q ρ J N hq₀ hqr hρ₁ hJN
  have hcoef : 0 ≤ (J : ℝ) * q := mul_nonneg (Nat.cast_nonneg J) hq₀
  have hright := mul_le_mul_of_nonneg_left hmono hcoef
  have hmain : 1 / (1 - q) ^ J ≤
      1 + (J : ℝ) * q * (1 / (1 - ρ) ^ N) := by
    linarith
  calc
    Z / (1 - q) ^ J = Z * (1 / (1 - q) ^ J) := by ring
    _ ≤ Z * (1 + (J : ℝ) * q * (1 / (1 - ρ) ^ N)) :=
      mul_le_mul_of_nonneg_left hmain hZ
    _ = Z + (J : ℝ) * q * (1 / (1 - ρ) ^ N) * Z := by ring

/-- The natural-number penalty `(M+delta)-1`, equal to `M-1+delta`
whenever `M >= 1` and well behaved also at `M=0`. -/
def penalty (M delta : ℕ) : ℕ := M + delta - 1

@[simp] lemma penalty_zero (M : ℕ) : penalty M 0 = M - 1 := by
  simp [penalty]

@[simp] lemma penalty_one (M : ℕ) : penalty M 1 = M := by
  simp [penalty]

lemma penalty_eq (M delta : ℕ) (hM : 1 ≤ M) :
    penalty M delta = M - 1 + delta := by
  simp only [penalty]
  omega

/-- Ordinary unforced branch: the selected child is zero, and the false
child has `M` activated factors. -/
theorem original_weighted_step (A B Z : ℝ) (M l : ℕ)
    (hM : 1 ≤ M) (hB : 0 < B) (hBA : B ≤ A) (hZ : 0 ≤ Z) :
    A * ((Z / A ^ M) * B ^ (l + penalty M 0)) ≤ Z * B ^ l := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : M ≠ 0)
  simpa [penalty] using
    (case_two_weighted_step A B Z k l (l + k) hB hBA hZ)

/-- Modified forced-out branch: the false child has probability one and the
penalty is `M`, not `M-1`. -/
theorem modified_weighted_step (A B Z : ℝ) (M l : ℕ)
    (hB : 0 < B) (hBA : B ≤ A) (hZ : 0 ≤ Z) :
    (Z / A ^ M) * B ^ (l + penalty M 1) ≤ Z * B ^ l := by
  have hA : 0 < A := hB.trans_le hBA
  have hden : B ^ M ≤ A ^ M := pow_le_pow_left₀ hB.le hBA M
  have hdiv : Z / A ^ M ≤ Z / B ^ M :=
    div_le_div_of_nonneg_left hZ (pow_pos hB M) hden
  simp only [penalty_one]
  calc
    (Z / A ^ M) * B ^ (l + M) ≤ (Z / B ^ M) * B ^ (l + M) :=
      mul_le_mul_of_nonneg_right hdiv (pow_nonneg hB.le _)
    _ = Z * B ^ l := by
      rw [pow_add]
      field_simp

end PaperB
