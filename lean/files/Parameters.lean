import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

noncomputable section

namespace PaperB.AllLinear.N3

/-- Moment order from Section 6.4. -/
noncomputable def m (d : ℕ) : ℕ := ⌊Real.log (Real.log d)⌋₊

/-- Number of recursion iterations. -/
noncomputable def D (d : ℕ) : ℕ := (m d) ^ 2

/-- Valid depth for the recursion, with `h = 2r-1`. -/
noncomputable def Nstar (r d : ℕ) : ℕ := r * m d + D d * (2 * r - 1)

/-- Initial weight `alpha = (a log d/d)^(1/r)`. -/
noncomputable def alpha (a : ℝ) (r : ℕ) (d : ℕ) : ℝ :=
  (a * Real.log d / (d : ℝ)) ^ (1 / (r : ℝ))

/-- Capped weight `rho = alpha^theta`. -/
noncomputable def rho (a θ : ℝ) (r : ℕ) (d : ℕ) : ℝ := (alpha a r d) ^ θ

/-- Base in Lemma T's bound `F(N) ≤ b^N`. -/
noncomputable def b (α θ : ℝ) : ℝ := α ^ (-(1 - θ) : ℝ)

/-- The common prefactor in (2), written with a natural power. -/
noncomputable def cStar (ρ : ℝ) (N : ℕ) : ℝ := ((1 - ρ)⁻¹) ^ (N ^ 2 + N)

lemma alpha_pos {a : ℝ} {r : ℕ} {d : ℕ}
    (ha : 0 < a) (hd : 0 < (d : ℝ)) (hlog : 0 < Real.log d) :
    0 < alpha a r d := by
  rw [alpha]
  exact Real.rpow_pos_of_pos (div_pos (mul_pos ha hlog) hd) _

/-- Elementary identity reused from the permitted L6 parameter component in
`16_paper_B_lean/checks/L6/Parameters.lean` and rechecked here. -/
lemma alpha_pow {a : ℝ} {r : ℕ} {d : ℕ} (ha : 0 ≤ a) (hr : r ≠ 0) :
    (alpha a r d) ^ r = a * Real.log d / (d : ℝ) := by
  rw [alpha, one_div]
  exact Real.rpow_inv_natCast_pow (by positivity) hr

lemma d_mul_alpha_pow {a : ℝ} {r : ℕ} {d : ℕ}
    (ha : 0 ≤ a) (hr : r ≠ 0) (hd : (d : ℝ) ≠ 0) :
    (d : ℝ) * (alpha a r d) ^ r = a * Real.log d := by
  rw [alpha_pow ha hr]
  field_simp

lemma log_alpha {a : ℝ} {r : ℕ} {d : ℕ}
    (ha : 0 < a) (hr : 0 < (r : ℝ)) (hd : 0 < (d : ℝ))
    (hlog : 0 < Real.log d) :
    Real.log (alpha a r d) =
      (1 / (r : ℝ)) * (Real.log a + Real.log (Real.log d) - Real.log d) := by
  have hprod : 0 < a * Real.log d := mul_pos ha hlog
  rw [alpha, Real.log_rpow (div_pos hprod hd)]
  rw [Real.log_div hprod.ne' hd.ne', Real.log_mul ha.ne' hlog.ne']

lemma rho_pos {a θ : ℝ} {r : ℕ} {d : ℕ} (hα : 0 < alpha a r d) :
    0 < rho a θ r d := Real.rpow_pos_of_pos hα _

lemma b_pos {α θ : ℝ} (hα : 0 < α) : 0 < b α θ :=
  Real.rpow_pos_of_pos hα _

lemma one_le_b {α θ : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hθ : θ ≤ 1) :
    1 ≤ b α θ := by
  rw [b]
  exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hα hα1 (by linarith)

lemma cStar_pos {ρ : ℝ} (hρ1 : ρ < 1) (N : ℕ) : 0 < cStar ρ N := by
  rw [cStar]
  exact pow_pos (inv_pos.mpr (sub_pos.mpr hρ1)) _

lemma one_le_cStar {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (N : ℕ) :
    1 ≤ cStar ρ N := by
  have hbase : 1 ≤ (1 - ρ)⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ (sub_pos.mpr hρ1)]
    linarith
  exact one_le_pow₀ hbase

end PaperB.AllLinear.N3
