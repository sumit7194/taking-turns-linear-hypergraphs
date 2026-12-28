import Parameters
import Assembly
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic

open Finset Filter
open scoped BigOperators Topology

noncomputable section

namespace PaperB.L20

open PaperB.AllLinear.N3

/-- A choice strictly between the two constraints on the cap exponent. -/
noncomputable def s5Theta (r : ℕ) (a : ℝ) : ℝ :=
  ((r : ℝ) / (2 * (r : ℝ) - 1) + (1 - (r : ℝ) * a)) / 2

lemma s5Theta_lower {r : ℕ} {a : ℝ} (hr : 2 ≤ r)
    (hac : a < PaperB.AllLinear.N3.criticalA r) :
    (r : ℝ) / (2 * (r : ℝ) - 1) < s5Theta r a := by
  have hrR : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < r := by linarith
  have hh0 : (0 : ℝ) < 2 * (r : ℝ) - 1 := by linarith
  have hac' := mul_lt_mul_of_pos_left hac (mul_pos hr0 hh0)
  have heq : ((r : ℝ) * (2 * (r : ℝ) - 1)) * criticalA r = (r : ℝ) - 1 := by
    rw [criticalA]
    have hh0' : (r : ℝ) * 2 - 1 ≠ 0 := by nlinarith
    field_simp [hr0.ne', hh0.ne', hh0']
  rw [heq] at hac'
  have hbound : (r : ℝ) / (2 * (r : ℝ) - 1) < 1 - (r : ℝ) * a := by
    rw [div_lt_iff₀ hh0]
    nlinarith
  dsimp [s5Theta]
  linarith

lemma s5Theta_upper {r : ℕ} {a : ℝ} (hr : 2 ≤ r) (ha : 0 < a)
    (hac : a < PaperB.AllLinear.N3.criticalA r) : s5Theta r a < 1 := by
  have hl := s5Theta_lower hr hac
  have hrR : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < r := by linarith
  have hh0 : (0 : ℝ) < 2 * (r : ℝ) - 1 := by linarith
  have hlow : 0 < (r : ℝ) / (2 * (r : ℝ) - 1) := div_pos hr0 hh0
  have hub : 1 - (r : ℝ) * a < 1 := by nlinarith [mul_pos hr0 ha]
  dsimp [s5Theta] at hl ⊢
  linarith

/-- Proved here because the name of this lemma in Mathlib depends on the version. -/
lemma s5_exp_natCast_mul (x : ℝ) (n : ℕ) : Real.exp ((n : ℝ) * x) = Real.exp x ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [Nat.cast_succ, add_mul, one_mul, Real.exp_add, ih, pow_succ]

lemma s5Theta_pos {r : ℕ} {a : ℝ} (hr : 2 ≤ r)
    (hac : a < PaperB.AllLinear.N3.criticalA r) : 0 < s5Theta r a := by
  have hl := s5Theta_lower hr hac
  have hrR : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < r := by linarith
  have hh0 : (0 : ℝ) < 2 * (r : ℝ) - 1 := by linarith
  exact (div_pos hr0 hh0).trans hl

lemma s5_a_lt_cap {r : ℕ} {a : ℝ} (hr : 2 ≤ r) (ha : 0 < a)
    (hac : a < PaperB.AllLinear.N3.criticalA r) :
    a < (1 - s5Theta r a) / (r : ℝ) := by
  have hrR : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < r := by linarith
  have hh0 : (0 : ℝ) < 2 * (r : ℝ) - 1 := by linarith
  have hac' := mul_lt_mul_of_pos_left hac (mul_pos hr0 hh0)
  have heq : ((r : ℝ) * (2 * (r : ℝ) - 1)) * criticalA r = (r : ℝ) - 1 := by
    rw [criticalA]
    have hh0' : (r : ℝ) * 2 - 1 ≠ 0 := by nlinarith
    field_simp [hr0.ne', hh0.ne', hh0']
  rw [heq] at hac'
  have hbound : (r : ℝ) / (2 * (r : ℝ) - 1) < 1 - (r : ℝ) * a := by
    rw [div_lt_iff₀ hh0]
    nlinarith
  have hθu : s5Theta r a < 1 - (r : ℝ) * a := by
    dsimp [s5Theta]
    linarith
  rw [lt_div_iff₀ hr0]
  nlinarith

lemma tendsto_log_nat_s5 : Tendsto (fun d : ℕ => Real.log (d : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma tendsto_m_s5 : Tendsto (PaperB.AllLinear.N3.m) atTop atTop := by
  exact tendsto_nat_floor_atTop.comp (Real.tendsto_log_atTop.comp tendsto_log_nat_s5)

lemma tendsto_m_cast_s5 : Tendsto (fun d : ℕ => (PaperB.AllLinear.N3.m d : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp tendsto_m_s5

lemma tendsto_alpha_base {a : ℝ} {r : ℕ} :
    Tendsto (fun d : ℕ => a * Real.log (d : ℝ) / (d : ℝ)) atTop (𝓝 0) := by
  have h := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    tendsto_natCast_atTop_atTop
  simpa only [Function.comp_def, id_eq, mul_zero, mul_div_assoc] using h.const_mul a

lemma tendsto_alpha_s5 {a : ℝ} {r : ℕ} (hr : 0 < (r : ℝ)) :
    Tendsto (fun d : ℕ => PaperB.AllLinear.N3.alpha a r d) atTop (𝓝 0) := by
  simpa only [PaperB.AllLinear.N3.alpha] using
    (tendsto_alpha_base (a := a) (r := r)).rpow_const_nhds_zero (by positivity : 0 < 1 / (r : ℝ))

lemma tendsto_rho_s5 {a θ : ℝ} {r : ℕ} (hr : 0 < (r : ℝ)) (hθ : 0 < θ) :
    Tendsto (fun d : ℕ => PaperB.AllLinear.N3.rho a θ r d) atTop (𝓝 0) := by
  exact (tendsto_alpha_s5 (a := a) hr).rpow_const_nhds_zero hθ

/-- Logarithmic and fixed powers of `d` do not spoil the polynomial decay of a
power of `alpha`.  The denominator is written with exponent `-s` so the same
statement also compares the numerator with `d^(-s)`. -/
lemma tendsto_scaled_alpha_div {a : ℝ} {r : ℕ} (ha : 0 < a) (hr : 0 < (r : ℝ))
    (u q s : ℝ) (t : ℕ) (hp : 0 < q / (r : ℝ) - (t : ℝ) - s) :
    Tendsto (fun d : ℕ =>
      ((Real.log (d : ℝ)) ^ u * (d : ℝ) ^ t *
        (PaperB.AllLinear.N3.alpha a r d) ^ q) / (d : ℝ) ^ (-s))
      atTop (𝓝 0) := by
  let p : ℝ := q / (r : ℝ) - (t : ℝ) - s
  have hlogpow : Tendsto (fun x : ℝ =>
      (Real.log x) ^ (u + q / (r : ℝ)) / x ^ p) atTop (𝓝 0) := by
    exact (isLittleO_log_rpow_rpow_atTop (u + q / (r : ℝ)) hp).tendsto_div_nhds_zero
  have hmajor : Tendsto (fun d : ℕ => a ^ (q / (r : ℝ)) *
      ((Real.log (d : ℝ)) ^ (u + q / (r : ℝ)) / (d : ℝ) ^ p)) atTop (𝓝 0) := by
    simpa using (hlogpow.comp tendsto_natCast_atTop_atTop).const_mul (a ^ (q / (r : ℝ)))
  apply hmajor.congr'
  filter_upwards [eventually_ge_atTop (3 : ℕ)] with d hd
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hd1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (show 1 < d by omega)
  have hlog : 0 < Real.log (d : ℝ) := Real.log_pos hd1
  have hbase : 0 ≤ a * Real.log (d : ℝ) / (d : ℝ) := by positivity
  have halpha : 0 < PaperB.AllLinear.N3.alpha a r d := by
    rw [PaperB.AllLinear.N3.alpha]
    positivity
  have heq : Real.log (a ^ (q / (r : ℝ)) *
      ((Real.log (d : ℝ)) ^ (u + q / (r : ℝ)) / (d : ℝ) ^ p)) =
      Real.log (((Real.log (d : ℝ)) ^ u * (d : ℝ) ^ t *
        (PaperB.AllLinear.N3.alpha a r d) ^ q) / (d : ℝ) ^ (-s)) := by
    rw [PaperB.AllLinear.N3.alpha]
    simp (disch := positivity) only [Real.log_mul, Real.log_div, Real.log_rpow, Real.log_pow]
    dsimp [p]
    push_cast
    ring
  exact Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity))
    (Set.mem_Ioi.mpr (by positivity)) heq


lemma alpha_inv_s5 {a : ℝ} {r : ℕ} {d : ℕ} (ha : 0 < a) (hr : 0 < (r : ℝ))
    (hd : 0 < (d : ℝ)) (hlog : 0 < Real.log (d : ℝ)) :
    (PaperB.AllLinear.N3.alpha a r d)⁻¹ =
      ((d : ℝ) / (a * Real.log d)) ^ (1 / (r : ℝ)) := by
  have hα : 0 < PaperB.AllLinear.N3.alpha a r d :=
    PaperB.AllLinear.N3.alpha_pos ha hd hlog
  apply Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity))
  rw [Real.log_inv, PaperB.AllLinear.N3.log_alpha ha hr hd hlog,
    Real.log_rpow (by positivity), Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)]
  ring

lemma eventually_s5_sizes {r : ℕ} (hr : 2 ≤ r) :
    ∀ᶠ d : ℕ in atTop,
      1 ≤ PaperB.AllLinear.N3.m d ∧
      1 ≤ Real.log (d : ℝ) ∧
      0 ≤ Real.log (Real.log (d : ℝ)) ∧
      (PaperB.AllLinear.N3.m d : ℝ) ≤ Real.log (d : ℝ) ∧
      (PaperB.AllLinear.N3.D d : ℝ) ≤ (Real.log (d : ℝ)) ^ 2 ∧
      (PaperB.AllLinear.N3.Nstar r d : ℝ) ≤
        ((r : ℝ) + (2 * (r : ℝ) - 1)) * (Real.log (d : ℝ)) ^ 2 := by
  have hm := tendsto_m_s5.eventually_ge_atTop 1
  have hlog := tendsto_log_nat_s5.eventually_ge_atTop 1
  have hloglog := (Real.tendsto_log_atTop.comp tendsto_log_nat_s5).eventually_ge_atTop 0
  filter_upwards [hm, hlog, hloglog] with d hm hL hLL
  have hrR : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hR0 : (0 : ℝ) ≤ (r : ℝ) := by linarith
  have hH0 : (0 : ℝ) ≤ 2 * (r : ℝ) - 1 := by linarith
  have hM1 : (1 : ℝ) ≤ (PaperB.AllLinear.N3.m d : ℝ) := by exact_mod_cast hm
  have hM0 : (0 : ℝ) ≤ (PaperB.AllLinear.N3.m d : ℝ) := by positivity
  have hL0 : (0 : ℝ) ≤ Real.log (d : ℝ) := by linarith
  have hMLL : (PaperB.AllLinear.N3.m d : ℝ) ≤ Real.log (Real.log (d : ℝ)) := by
    exact Nat.floor_le hLL
  have hLLL : Real.log (Real.log (d : ℝ)) ≤ Real.log (d : ℝ) := Real.log_le_self hL0
  have hML : (PaperB.AllLinear.N3.m d : ℝ) ≤ Real.log (d : ℝ) := hMLL.trans hLLL
  have hLsq : Real.log (d : ℝ) ≤ (Real.log (d : ℝ)) ^ 2 := by nlinarith
  have hMLsq : (PaperB.AllLinear.N3.m d : ℝ) ≤ (Real.log (d : ℝ)) ^ 2 := hML.trans hLsq
  have hMsq : (PaperB.AllLinear.N3.m d : ℝ) ^ 2 ≤ (Real.log (d : ℝ)) ^ 2 := by
    nlinarith [sq_nonneg ((PaperB.AllLinear.N3.m d : ℝ) - Real.log (d : ℝ))]
  have hD : (PaperB.AllLinear.N3.D d : ℝ) = (PaperB.AllLinear.N3.m d : ℝ) ^ 2 := by
    simp [PaperB.AllLinear.N3.D]
  have hN : (PaperB.AllLinear.N3.Nstar r d : ℝ) =
      (r : ℝ) * (PaperB.AllLinear.N3.m d : ℝ) +
        (PaperB.AllLinear.N3.m d : ℝ) ^ 2 * (2 * (r : ℝ) - 1) := by
    simp [PaperB.AllLinear.N3.Nstar, PaperB.AllLinear.N3.D,
      Nat.cast_sub (show 1 ≤ 2 * r by omega)]
  refine ⟨hm, hL, hLL, hML, ?_, ?_⟩
  · rw [hD]
    exact hMsq
  · rw [hN]
    have h₁ := mul_le_mul_of_nonneg_left hMLsq hR0
    have h₂ := mul_le_mul_of_nonneg_left hMsq hH0
    nlinarith


noncomputable def s5H (r : ℕ) : ℝ := 2 * (r : ℝ) - 1

noncomputable def s5A (r : ℕ) (a : ℝ) (d : ℕ) : ℝ :=
  4 * s5H r * ((d : ℝ) * (Nstar r d : ℝ) ^ 2 * (alpha a r d) ^ (s5H r) +
    (Nstar r d : ℝ) ^ 3 * (alpha a r d) ^ (1 : ℝ))

noncomputable def s5B (r : ℕ) (a θ : ℝ) (d : ℕ) : ℝ :=
  4 * s5H r * ((d : ℝ) * (Nstar r d : ℝ) ^ 2 * (alpha a r d) ^ (θ * s5H r) +
    (Nstar r d : ℝ) ^ 3 * (alpha a r d) ^ θ)

noncomputable def s5MajorA (r : ℕ) (a : ℝ) (d : ℕ) : ℝ :=
  let K : ℝ := (r : ℝ) + s5H r
  let L : ℝ := Real.log (d : ℝ)
  4 * s5H r * (K ^ 2 * L ^ 4 * (d : ℝ) * (alpha a r d) ^ (s5H r) +
    K ^ 3 * L ^ 6 * (alpha a r d) ^ (1 : ℝ))

noncomputable def s5MajorB (r : ℕ) (a θ : ℝ) (d : ℕ) : ℝ :=
  let K : ℝ := (r : ℝ) + s5H r
  let L : ℝ := Real.log (d : ℝ)
  4 * s5H r * (K ^ 2 * L ^ 4 * (d : ℝ) * (alpha a r d) ^ (θ * s5H r) +
    K ^ 3 * L ^ 6 * (alpha a r d) ^ θ)

noncomputable def s5Eps (r : ℕ) (a : ℝ) : ℝ :=
  let θ := s5Theta r a
  min ((θ * s5H r / (r : ℝ) - 1) / 2) (θ / (2 * (r : ℝ)))

lemma s5H_pos {r : ℕ} (hr : 2 ≤ r) : 0 < s5H r := by
  have hrR : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  dsimp [s5H]
  linarith

lemma s5Eps_pos {r : ℕ} {a : ℝ} (hr : 2 ≤ r) (hac : a < criticalA r) :
    0 < s5Eps r a := by
  have hrR : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < (r : ℝ) := by linarith
  have hθ := s5Theta_pos hr hac
  have hθl := s5Theta_lower hr hac
  have hfull : 1 < s5Theta r a * s5H r / (r : ℝ) := by
    rw [lt_div_iff₀ hr0]
    have hθl' := (div_lt_iff₀ (s5H_pos hr)).1 hθl
    nlinarith
  dsimp [s5Eps]
  exact lt_min (by linarith) (by positivity)

lemma s5Eps_full {r : ℕ} {a : ℝ} (hr : 2 ≤ r) (hac : a < criticalA r) :
    0 < s5Theta r a * s5H r / (r : ℝ) - 1 - s5Eps r a := by
  have hε := s5Eps_pos hr hac
  have hle : s5Eps r a ≤ (s5Theta r a * s5H r / (r : ℝ) - 1) / 2 := by
    exact min_le_left _ _
  linarith

lemma s5Eps_other {r : ℕ} {a : ℝ} (hr : 2 ≤ r) (hac : a < criticalA r) :
    0 < s5Theta r a / (r : ℝ) - s5Eps r a := by
  have hrR : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < (r : ℝ) := by linarith
  have hle : s5Eps r a ≤ s5Theta r a / (2 * (r : ℝ)) := min_le_right _ _
  have hθ := s5Theta_pos hr hac
  have heq : s5Theta r a / (2 * (r : ℝ)) = (s5Theta r a / (r : ℝ)) / 2 := by
    field_simp
  rw [heq] at hle
  have : 0 < s5Theta r a / (r : ℝ) := by positivity
  linarith

lemma tendsto_s5MajorA {r : ℕ} {a : ℝ} (hr : 2 ≤ r) (ha : 0 < a) :
    Tendsto (s5MajorA r a) atTop (𝓝 0) := by
  have hrR : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < (r : ℝ) := by linarith
  have hH : s5H r = (2 * r - 1 : ℕ) := by
    dsimp [s5H]
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * r)]
    push_cast
    ring
  have hfull : 0 < s5H r / (r : ℝ) - (1 : ℕ) - 0 := by
    have h : (1 : ℝ) < s5H r / (r : ℝ) := by
      rw [lt_div_iff₀ hr0]
      dsimp [s5H]
      nlinarith
    norm_num
    exact h
  have hother : 0 < (1 : ℝ) / (r : ℝ) - (0 : ℕ) - 0 := by
    norm_num
    positivity
  have h₁ := tendsto_scaled_alpha_div (a := a) (r := r) ha hr0 4 (s5H r) 0 1 (by
    simpa using hfull)
  have h₂ := tendsto_scaled_alpha_div (a := a) (r := r) ha hr0 6 1 0 0 (by
    simpa using hother)
  have hsum := (h₁.const_mul (((r : ℝ) + s5H r) ^ 2)).add
    (h₂.const_mul (((r : ℝ) + s5H r) ^ 3))
  have hlim := hsum.const_mul (4 * s5H r)
  have hlim0 : Tendsto (fun d : ℕ => 4 * s5H r *
      (((r : ℝ) + s5H r) ^ 2 *
          (Real.log (d : ℝ) ^ 4 * (d : ℝ) ^ 1 * (alpha a r d) ^ (s5H r) /
            (d : ℝ) ^ (-(0 : ℝ))) +
        ((r : ℝ) + s5H r) ^ 3 *
          (Real.log (d : ℝ) ^ 6 * (d : ℝ) ^ 0 * (alpha a r d) ^ (1 : ℝ) /
            (d : ℝ) ^ (-(0 : ℝ))))) atTop (𝓝 0) := by
    simpa using hlim
  apply hlim0.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with d hd
  simp only [s5MajorA, neg_zero, Real.rpow_zero, div_one, pow_one, pow_zero, mul_one,
    Real.rpow_natCast, Function.comp_def, zero_mul, add_zero]
  ring

lemma s5A_le_major {r : ℕ} {a : ℝ} {d : ℕ} (hr : 2 ≤ r) (ha : 0 < a)
    (hL : 0 ≤ Real.log (d : ℝ))
    (hN : (Nstar r d : ℝ) ≤ ((r : ℝ) + s5H r) * (Real.log (d : ℝ)) ^ 2) :
    s5A r a d ≤ s5MajorA r a d := by
  have hr0 : (0 : ℝ) ≤ s5H r := (s5H_pos hr).le
  have hK : (0 : ℝ) ≤ (r : ℝ) + s5H r := by positivity
  have hN0 : (0 : ℝ) ≤ (Nstar r d : ℝ) := by positivity
  dsimp [s5A, s5MajorA]
  have h₂ := pow_le_pow_left₀ hN0 hN 2
  have h₃ := pow_le_pow_left₀ hN0 hN 3
  have h₂' : (Nstar r d : ℝ) ^ 2 ≤
      ((r : ℝ) + s5H r) ^ 2 * (Real.log (d : ℝ)) ^ 4 := by
    calc
      (Nstar r d : ℝ) ^ 2 ≤ (((r : ℝ) + s5H r) * (Real.log (d : ℝ)) ^ 2) ^ 2 := h₂
      _ = ((r : ℝ) + s5H r) ^ 2 * (Real.log (d : ℝ)) ^ 4 := by ring
  have h₃' : (Nstar r d : ℝ) ^ 3 ≤
      ((r : ℝ) + s5H r) ^ 3 * (Real.log (d : ℝ)) ^ 6 := by
    calc
      (Nstar r d : ℝ) ^ 3 ≤ (((r : ℝ) + s5H r) * (Real.log (d : ℝ)) ^ 2) ^ 3 := h₃
      _ = ((r : ℝ) + s5H r) ^ 3 * (Real.log (d : ℝ)) ^ 6 := by ring
  have hα0 : 0 ≤ alpha a r d := by
    rw [alpha]
    positivity
  apply mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
  · calc
      (d : ℝ) * (Nstar r d : ℝ) ^ 2 * (alpha a r d) ^ (s5H r) ≤
          (d : ℝ) * (((r : ℝ) + s5H r) ^ 2 * (Real.log (d : ℝ)) ^ 4) *
            (alpha a r d) ^ (s5H r) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h₂' (Nat.cast_nonneg d)) (Real.rpow_nonneg hα0 _)
      _ = ((r : ℝ) + s5H r) ^ 2 * (Real.log (d : ℝ)) ^ 4 * (d : ℝ) *
            (alpha a r d) ^ (s5H r) := by ring
  · calc
      (Nstar r d : ℝ) ^ 3 * (alpha a r d) ^ (1 : ℝ) ≤
          (((r : ℝ) + s5H r) ^ 3 * (Real.log (d : ℝ)) ^ 6) *
            (alpha a r d) ^ (1 : ℝ) :=
        mul_le_mul_of_nonneg_right h₃' (Real.rpow_nonneg hα0 _)
      _ = ((r : ℝ) + s5H r) ^ 3 * (Real.log (d : ℝ)) ^ 6 *
            (alpha a r d) ^ (1 : ℝ) := by ring


lemma tendsto_s5A {r : ℕ} {a : ℝ} (hr : 2 ≤ r) (ha : 0 < a) :
    Tendsto (s5A r a) atTop (𝓝 0) := by
  have hnonneg : ∀ d : ℕ, 0 ≤ s5A r a d := by
    intro d
    have hα0 : 0 ≤ alpha a r d := by
      rw [alpha]
      positivity
    rw [s5A]
    exact mul_nonneg (mul_nonneg (by norm_num) (s5H_pos hr).le) (add_nonneg
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _))
        (Real.rpow_nonneg hα0 _))
      (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg hα0 _)))
  have hupper : ∀ᶠ d : ℕ in atTop, s5A r a d ≤ s5MajorA r a d := by
    filter_upwards [eventually_s5_sizes hr] with d hd
    exact s5A_le_major hr ha (Real.log_natCast_nonneg d) hd.2.2.2.2.2
  exact squeeze_zero' (Eventually.of_forall hnonneg) hupper (tendsto_s5MajorA hr ha)

lemma s5B_le_major {r : ℕ} {a θ : ℝ} {d : ℕ} (hr : 2 ≤ r) (ha : 0 < a)
    (hL : 0 ≤ Real.log (d : ℝ))
    (hN : (Nstar r d : ℝ) ≤ ((r : ℝ) + s5H r) * (Real.log (d : ℝ)) ^ 2) :
    s5B r a θ d ≤ s5MajorB r a θ d := by
  have hr0 : (0 : ℝ) ≤ s5H r := (s5H_pos hr).le
  have hK : (0 : ℝ) ≤ (r : ℝ) + s5H r := by positivity
  have hN0 : (0 : ℝ) ≤ (Nstar r d : ℝ) := by positivity
  dsimp [s5B, s5MajorB]
  have h₂ := pow_le_pow_left₀ hN0 hN 2
  have h₃ := pow_le_pow_left₀ hN0 hN 3
  have h₂' : (Nstar r d : ℝ) ^ 2 ≤
      ((r : ℝ) + s5H r) ^ 2 * (Real.log (d : ℝ)) ^ 4 := by
    calc
      (Nstar r d : ℝ) ^ 2 ≤ (((r : ℝ) + s5H r) * (Real.log (d : ℝ)) ^ 2) ^ 2 := h₂
      _ = ((r : ℝ) + s5H r) ^ 2 * (Real.log (d : ℝ)) ^ 4 := by ring
  have h₃' : (Nstar r d : ℝ) ^ 3 ≤
      ((r : ℝ) + s5H r) ^ 3 * (Real.log (d : ℝ)) ^ 6 := by
    calc
      (Nstar r d : ℝ) ^ 3 ≤ (((r : ℝ) + s5H r) * (Real.log (d : ℝ)) ^ 2) ^ 3 := h₃
      _ = ((r : ℝ) + s5H r) ^ 3 * (Real.log (d : ℝ)) ^ 6 := by ring
  have hα0 : 0 ≤ alpha a r d := by
    rw [alpha]
    positivity
  apply mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
  · calc
      (d : ℝ) * (Nstar r d : ℝ) ^ 2 * (alpha a r d) ^ (θ * s5H r) ≤
          (d : ℝ) * (((r : ℝ) + s5H r) ^ 2 * (Real.log (d : ℝ)) ^ 4) *
            (alpha a r d) ^ (θ * s5H r) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h₂' (Nat.cast_nonneg d)) (Real.rpow_nonneg hα0 _)
      _ = ((r : ℝ) + s5H r) ^ 2 * (Real.log (d : ℝ)) ^ 4 * (d : ℝ) *
            (alpha a r d) ^ (θ * s5H r) := by ring
  · calc
      (Nstar r d : ℝ) ^ 3 * (alpha a r d) ^ θ ≤
          (((r : ℝ) + s5H r) ^ 3 * (Real.log (d : ℝ)) ^ 6) * (alpha a r d) ^ θ :=
        mul_le_mul_of_nonneg_right h₃' (Real.rpow_nonneg hα0 _)
      _ = ((r : ℝ) + s5H r) ^ 3 * (Real.log (d : ℝ)) ^ 6 * (alpha a r d) ^ θ := by ring

lemma tendsto_s5MajorB_div_decay {r : ℕ} {a : ℝ} (hr : 2 ≤ r) (ha : 0 < a)
    (hac : a < criticalA r) :
    Tendsto (fun d : ℕ => s5MajorB r a (s5Theta r a) d /
      (d : ℝ) ^ (-s5Eps r a)) atTop (𝓝 0) := by
  have hrR : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < (r : ℝ) := by linarith
  have h₁ := tendsto_scaled_alpha_div (a := a) (r := r) ha hr0 4
    (s5Theta r a * s5H r) (s5Eps r a) 1 (by
      simpa using s5Eps_full hr hac)
  have h₂ := tendsto_scaled_alpha_div (a := a) (r := r) ha hr0 6
    (s5Theta r a) (s5Eps r a) 0 (by
      simpa using s5Eps_other hr hac)
  have hsum := (h₁.const_mul (((r : ℝ) + s5H r) ^ 2)).add
    (h₂.const_mul (((r : ℝ) + s5H r) ^ 3))
  have hlim := hsum.const_mul (4 * s5H r)
  have hlim0 : Tendsto (fun d : ℕ => 4 * s5H r *
      (((r : ℝ) + s5H r) ^ 2 *
          (Real.log (d : ℝ) ^ 4 * (d : ℝ) ^ 1 *
            (alpha a r d) ^ (s5Theta r a * s5H r) / (d : ℝ) ^ (-s5Eps r a)) +
        ((r : ℝ) + s5H r) ^ 3 *
          (Real.log (d : ℝ) ^ 6 * (d : ℝ) ^ 0 * (alpha a r d) ^ (s5Theta r a) /
            (d : ℝ) ^ (-s5Eps r a)))) atTop (𝓝 0) := by
    simpa using hlim
  apply hlim0.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with d hd
  simp only [s5MajorB, pow_one, pow_zero, mul_one]
  ring

lemma eventually_s5B_le_decay {r : ℕ} {a : ℝ} (hr : 2 ≤ r) (ha : 0 < a)
    (hac : a < criticalA r) :
    ∀ᶠ d : ℕ in atTop, s5B r a (s5Theta r a) d ≤ (d : ℝ) ^ (-s5Eps r a) := by
  have hlim := (tendsto_s5MajorB_div_decay hr ha hac).eventually_le_const (by norm_num : (0 : ℝ) < 1)
  filter_upwards [eventually_s5_sizes hr, hlim, eventually_ge_atTop (3 : ℕ)] with d hd hfrac hd3
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hden : (0 : ℝ) < (d : ℝ) ^ (-s5Eps r a) := Real.rpow_pos_of_pos hdR _
  have hmaj : s5MajorB r a (s5Theta r a) d ≤ (d : ℝ) ^ (-s5Eps r a) :=
    (div_le_one hden).1 hfrac
  exact (s5B_le_major hr ha (Real.log_natCast_nonneg d) hd.2.2.2.2.2).trans hmaj

lemma tendsto_s5B {r : ℕ} {a : ℝ} (hr : 2 ≤ r) (ha : 0 < a)
    (hac : a < criticalA r) : Tendsto (s5B r a (s5Theta r a)) atTop (𝓝 0) := by
  have hzero : Tendsto (fun d : ℕ => (d : ℝ) ^ (-s5Eps r a)) atTop (𝓝 0) := by
    exact (tendsto_rpow_neg_atTop (s5Eps_pos hr hac)).comp tendsto_natCast_atTop_atTop
  have hnonneg : ∀ d : ℕ, 0 ≤ s5B r a (s5Theta r a) d := by
    intro d
    have hα0 : 0 ≤ alpha a r d := by
      rw [alpha]
      positivity
    rw [s5B]
    exact mul_nonneg (mul_nonneg (by norm_num) (s5H_pos hr).le) (add_nonneg
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _))
        (Real.rpow_nonneg hα0 _))
      (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg hα0 _)))
  exact squeeze_zero' (Eventually.of_forall hnonneg) (eventually_s5B_le_decay hr ha hac) hzero


noncomputable def s5C (r : ℕ) (a : ℝ) (d : ℕ) : ℝ :=
  cStar (rho a (s5Theta r a) r d) (Nstar r d)

lemma inv_one_sub_le_exp_two_mul_s5 {ρ : ℝ} (hρ : 0 < ρ) (hρhalf : ρ ≤ 1 / 2) :
    (1 - ρ)⁻¹ ≤ Real.exp (2 * ρ) := by
  have hden : 0 < 1 - ρ := by linarith
  have hinv : (1 - ρ)⁻¹ ≤ 1 + 2 * ρ := by
    rw [inv_le_iff_one_le_mul₀ hden]
    nlinarith [sq_nonneg ρ]
  exact hinv.trans <| by simpa [add_comm] using Real.add_one_le_exp (2 * ρ)

lemma cStar_pow_le_exp_s5 {ρ : ℝ} (hρ : 0 < ρ) (hρhalf : ρ ≤ 1 / 2)
    (N J : ℕ) :
    (cStar ρ N) ^ J ≤
      Real.exp ((((N : ℝ) ^ 2 + N) * (2 * ρ)) * (J : ℝ)) := by
  have hinv : (1 - ρ)⁻¹ ≤ Real.exp (2 * ρ) := inv_one_sub_le_exp_two_mul_s5 hρ hρhalf
  have hC : cStar ρ N ≤ Real.exp (((N : ℝ) ^ 2 + N) * (2 * ρ)) := by
    rw [cStar]
    calc
      ((1 - ρ)⁻¹) ^ (N ^ 2 + N) ≤ (Real.exp (2 * ρ)) ^ (N ^ 2 + N) := by
        exact pow_le_pow_left₀ (inv_nonneg.mpr (by linarith)) hinv _
      _ = Real.exp (((N ^ 2 + N : ℕ) : ℝ) * (2 * ρ)) := by rw [s5_exp_natCast_mul]
      _ = Real.exp (((N : ℝ) ^ 2 + N) * (2 * ρ)) := by push_cast; ring_nf
  calc
    (cStar ρ N) ^ J ≤ (Real.exp (((N : ℝ) ^ 2 + N) * (2 * ρ))) ^ J := by
      exact pow_le_pow_left₀ (cStar_pos (by linarith) N).le hC _
    _ = Real.exp ((((N : ℝ) ^ 2 + N) * (2 * ρ)) * (J : ℝ)) := by
      rw [← s5_exp_natCast_mul]
      congr 1
      ring

lemma tendsto_s5Cpow {r : ℕ} {a : ℝ} (hr : 2 ≤ r) (ha : 0 < a)
    (hac : a < criticalA r) :
    Tendsto (fun d : ℕ => (s5C r a d) ^ (D d)) atTop (𝓝 1) := by
  have hrR : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < (r : ℝ) := by linarith
  have hθ : 0 < s5Theta r a := s5Theta_pos hr hac
  have hbase := tendsto_scaled_alpha_div (a := a) (r := r) ha hr0 6
    (s5Theta r a) 0 0 (by simpa using (div_pos hθ hr0))
  have hbase0 : Tendsto (fun d : ℕ => Real.log (d : ℝ) ^ 6 *
      rho a (s5Theta r a) r d) atTop (𝓝 0) := by
    simpa [rho] using hbase
  have hmajor : Tendsto (fun d : ℕ => 4 * ((r : ℝ) + s5H r) ^ 2 *
      (Real.log (d : ℝ) ^ 6 * rho a (s5Theta r a) r d)) atTop (𝓝 0) := by
    simpa using hbase0.const_mul (4 * ((r : ℝ) + s5H r) ^ 2)
  have hexp : Tendsto (fun d : ℕ => Real.exp (4 * ((r : ℝ) + s5H r) ^ 2 *
      (Real.log (d : ℝ) ^ 6 * rho a (s5Theta r a) r d))) atTop (𝓝 1) := by
    simpa only [Function.comp_def] using Real.tendsto_exp_nhds_zero_nhds_one.comp hmajor
  have hρhalf := (tendsto_rho_s5 (a := a) hr0 hθ).eventually_le_const
    (by norm_num : (0 : ℝ) < 1 / 2)
  have hρpos : ∀ᶠ d : ℕ in atTop, 0 < rho a (s5Theta r a) r d := by
    filter_upwards [eventually_ge_atTop (3 : ℕ)] with d hd
    have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    have hd1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (show 1 < d by omega)
    exact rho_pos (alpha_pos ha hdR (Real.log_pos hd1))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp
  · filter_upwards [hρhalf, hρpos] with d hρhalf hρ
    exact one_le_pow₀ (one_le_cStar hρ.le (by linarith) _)
  · filter_upwards [eventually_s5_sizes hr, hρhalf, hρpos] with d hd hρhalf hρ
    rcases hd with ⟨hm, hL, hLL, hML, hD, hN⟩
    have hM1 : (1 : ℝ) ≤ (m d : ℝ) := by exact_mod_cast hm
    have hrpm : 2 ≤ r * m d := by
      simpa using Nat.mul_le_mul hr hm
    have hNs1nat : 1 ≤ Nstar r d := by
      dsimp [Nstar, D]
      omega
    have hNs1 : (1 : ℝ) ≤ (Nstar r d : ℝ) := by exact_mod_cast hNs1nat
    have hNs0 : (0 : ℝ) ≤ (Nstar r d : ℝ) := by positivity
    have hK0 : (0 : ℝ) ≤ (r : ℝ) + s5H r :=
      add_nonneg (Nat.cast_nonneg _) (s5H_pos hr).le
    have hNs_sq : (Nstar r d : ℝ) ^ 2 ≤ ((r : ℝ) + s5H r) ^ 2 * Real.log (d : ℝ) ^ 4 := by
      calc
        (Nstar r d : ℝ) ^ 2 ≤ (((r : ℝ) + s5H r) * Real.log (d : ℝ) ^ 2) ^ 2 :=
          pow_le_pow_left₀ hNs0 hN _
        _ = ((r : ℝ) + s5H r) ^ 2 * Real.log (d : ℝ) ^ 4 := by ring
    have hNs_le_sq : (Nstar r d : ℝ) ≤ (Nstar r d : ℝ) ^ 2 := by nlinarith
    have hP : (Nstar r d : ℝ) ^ 2 + (Nstar r d : ℝ) ≤
        2 * (((r : ℝ) + s5H r) ^ 2 * Real.log (d : ℝ) ^ 4) := by linarith
    have hexponent : (((Nstar r d : ℝ) ^ 2 + Nstar r d) * (2 * rho a (s5Theta r a) r d)) *
        (D d : ℝ) ≤ 4 * ((r : ℝ) + s5H r) ^ 2 *
          (Real.log (d : ℝ) ^ 6 * rho a (s5Theta r a) r d) := by
      have h₁ := mul_le_mul_of_nonneg_right hP (by positivity : 0 ≤ 2 * rho a (s5Theta r a) r d)
      have h₂ := mul_le_mul_of_nonneg_left hD (by positivity :
        0 ≤ (2 * (((r : ℝ) + s5H r) ^ 2 * Real.log (d : ℝ) ^ 4)) *
          (2 * rho a (s5Theta r a) r d))
      calc
        (((Nstar r d : ℝ) ^ 2 + Nstar r d) * (2 * rho a (s5Theta r a) r d)) * (D d : ℝ) ≤
            ((2 * (((r : ℝ) + s5H r) ^ 2 * Real.log (d : ℝ) ^ 4)) *
              (2 * rho a (s5Theta r a) r d)) * (D d : ℝ) :=
          mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg _)
        _ ≤ ((2 * (((r : ℝ) + s5H r) ^ 2 * Real.log (d : ℝ) ^ 4)) *
              (2 * rho a (s5Theta r a) r d)) * Real.log (d : ℝ) ^ 2 := h₂
        _ = 4 * ((r : ℝ) + s5H r) ^ 2 *
          (Real.log (d : ℝ) ^ 6 * rho a (s5Theta r a) r d) := by ring
    exact (cStar_pow_le_exp_s5 hρ hρhalf (Nstar r d) (D d)).trans
      (Real.exp_le_exp.mpr hexponent)


noncomputable def s5b (r : ℕ) (a : ℝ) (d : ℕ) : ℝ :=
  rho a (s5Theta r a) r d / alpha a r d

lemma eventually_s5_parameters {r : ℕ} {a : ℝ} (hr : 2 ≤ r) (ha : 0 < a)
    (hac : a < criticalA r) :
    ∀ᶠ d : ℕ in atTop,
      0 < alpha a r d ∧ alpha a r d < 1 ∧ alpha a r d < rho a (s5Theta r a) r d ∧
        0 < rho a (s5Theta r a) r d ∧ rho a (s5Theta r a) r d ≤ 1 / 2 := by
  have hrR : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < (r : ℝ) := by linarith
  have hθ0 := s5Theta_pos hr hac
  have hθ1 := s5Theta_upper hr ha hac
  have hαhalf := (tendsto_alpha_s5 (a := a) hr0).eventually_le_const
    (by norm_num : (0 : ℝ) < 1 / 2)
  have hρhalf := (tendsto_rho_s5 (a := a) hr0 hθ0).eventually_le_const
    (by norm_num : (0 : ℝ) < 1 / 2)
  filter_upwards [hαhalf, hρhalf, eventually_ge_atTop (3 : ℕ)] with d hαhalf hρhalf hd
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hd1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (show 1 < d by omega)
  have hα : 0 < alpha a r d := alpha_pos ha hdR (Real.log_pos hd1)
  have hρ : 0 < rho a (s5Theta r a) r d := rho_pos hα
  have hα1 : alpha a r d < 1 := by linarith
  have hαρ : alpha a r d < rho a (s5Theta r a) r d := by
    exact Real.self_lt_rpow_of_lt_one hα hα1 hθ1
  exact ⟨hα, hα1, hαρ, hρ, hρhalf⟩

lemma log_s5b {r : ℕ} {a : ℝ} {d : ℕ} (ha : 0 < a) (hr : 0 < (r : ℝ))
    (hd : 0 < (d : ℝ)) (hlog : 0 < Real.log (d : ℝ)) :
    Real.log (s5b r a d) = ((1 - s5Theta r a) / (r : ℝ)) *
      (Real.log (d : ℝ) - Real.log a - Real.log (Real.log (d : ℝ))) := by
  have hα : 0 < alpha a r d := alpha_pos ha hd hlog
  have hρ : 0 < rho a (s5Theta r a) r d := rho_pos hα
  rw [s5b, Real.log_div hρ.ne' hα.ne', rho, Real.log_rpow hα,
    PaperB.AllLinear.N3.log_alpha ha hr hd hlog]
  ring

lemma eventually_s5_log_b_le {r : ℕ} {a : ℝ} (hr : 2 ≤ r) (ha : 0 < a)
    (hac : a < criticalA r) :
    ∀ᶠ d : ℕ in atTop, Real.log (s5b r a d) ≤ Real.log (d : ℝ) := by
  have hrR : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < (r : ℝ) := by linarith
  have hθ0 := s5Theta_pos hr hac
  have hθ1 := s5Theta_upper hr ha hac
  have habs : ∀ᶠ d : ℕ in atTop, |Real.log a| ≤ Real.log (d : ℝ) :=
    tendsto_log_nat_s5.eventually_ge_atTop _
  filter_upwards [eventually_s5_sizes hr, habs, eventually_ge_atTop (3 : ℕ)] with d hd habs hd3
  rcases hd with ⟨hm, hL, hLL, hML, hD, hN⟩
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hd1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (show 1 < d by omega)
  have hlog : 0 < Real.log (d : ℝ) := by linarith
  rw [log_s5b ha hr0 hdR hlog]
  have hc0 : 0 ≤ (1 - s5Theta r a) / (r : ℝ) := by positivity
  have hchalf : (1 - s5Theta r a) / (r : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ hr0]
    nlinarith
  have harg : Real.log (d : ℝ) - Real.log a - Real.log (Real.log (d : ℝ)) ≤
      Real.log (d : ℝ) + |Real.log a| := by
    have hna : -Real.log a ≤ |Real.log a| := neg_le_abs _
    linarith
  have hmul := mul_le_mul_of_nonneg_left harg hc0
  have harg0 : 0 ≤ Real.log (d : ℝ) + |Real.log a| := by positivity
  have hmul2 := mul_le_mul_of_nonneg_right hchalf harg0
  have habs' : |Real.log a| ≤ Real.log (d : ℝ) := habs
  nlinarith


lemma tendsto_s5Tail {r : ℕ} {a : ℝ} (hr : 2 ≤ r) (ha : 0 < a)
    (hac : a < criticalA r) :
    Tendsto (fun d : ℕ => (s5B r a (s5Theta r a) d) ^ (D d) *
      (s5b r a d) ^ (r * m d)) atTop (𝓝 0) := by
  have hrR : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < (r : ℝ) := by linarith
  have hε : 0 < s5Eps r a := s5Eps_pos hr hac
  have hprod : Tendsto (fun d : ℕ => (m d : ℝ) * Real.log (d : ℝ)) atTop atTop :=
    tendsto_m_cast_s5.atTop_mul_atTop₀ tendsto_log_nat_s5
  have hupper : Tendsto (fun d : ℕ => Real.exp (-((m d : ℝ) * Real.log (d : ℝ))))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def] using
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hprod)
  have hnonneg : ∀ d : ℕ, 0 ≤ (s5B r a (s5Theta r a) d) ^ (D d) *
      (s5b r a d) ^ (r * m d) := by
    intro d
    have hα0 : 0 ≤ alpha a r d := by
      rw [alpha]
      positivity
    have hρ0 : 0 ≤ rho a (s5Theta r a) r d := Real.rpow_nonneg hα0 _
    have hB0 : 0 ≤ s5B r a (s5Theta r a) d := by
      rw [s5B]
      exact mul_nonneg (mul_nonneg (by norm_num) (s5H_pos hr).le) (add_nonneg
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _))
          (Real.rpow_nonneg hα0 _))
        (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg hα0 _)))
    exact mul_nonneg (pow_nonneg hB0 _) (pow_nonneg (div_nonneg hρ0 hα0) _)
  have hbig : ∀ᶠ d : ℕ in atTop,
      ((r : ℝ) + 1) / s5Eps r a ≤ (m d : ℝ) := tendsto_m_cast_s5.eventually_ge_atTop _
  apply squeeze_zero' (Eventually.of_forall hnonneg) ?_ hupper
  filter_upwards [eventually_s5_sizes hr, eventually_s5B_le_decay hr ha hac,
    eventually_s5_parameters hr ha hac, eventually_s5_log_b_le hr ha hac, hbig,
    eventually_ge_atTop (3 : ℕ)] with d hd hB hparams hlogb hbig hd3
  rcases hd with ⟨hm, hL, hLL, hML, hD, hN⟩
  rcases hparams with ⟨hα, hα1, hαρ, hρ, hρhalf⟩
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hd1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (show 1 < d by omega)
  have hM0 : (0 : ℝ) ≤ (m d : ℝ) := by positivity
  have hα0 : 0 ≤ alpha a r d := hα.le
  have hB0 : 0 ≤ s5B r a (s5Theta r a) d := by
    rw [s5B]
    exact mul_nonneg (mul_nonneg (by norm_num) (s5H_pos hr).le) (add_nonneg
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _))
        (Real.rpow_nonneg hα0 _))
      (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg hα0 _)))
  have hBpow : (s5B r a (s5Theta r a) d) ^ (D d) ≤
      ((d : ℝ) ^ (-s5Eps r a)) ^ (D d) := pow_le_pow_left₀ hB0 hB _
  have hb : 0 < s5b r a d := div_pos hρ hα
  have hbd : s5b r a d ≤ (d : ℝ) := (Real.log_le_log_iff hb hdR).1 hlogb
  have hbpow : (s5b r a d) ^ (r * m d) ≤ (d : ℝ) ^ (r * m d) :=
    pow_le_pow_left₀ hb.le hbd _
  have hεM : (r : ℝ) + 1 ≤ (m d : ℝ) * s5Eps r a := (div_le_iff₀ hε).1 hbig
  have hprodM := mul_le_mul_of_nonneg_left hεM hM0
  have hDcast : (D d : ℝ) = (m d : ℝ) ^ 2 := by simp [D]
  have hexponent : -s5Eps r a * (D d : ℝ) + (r * m d : ℕ) ≤ -(m d : ℝ) := by
    rw [hDcast]
    push_cast
    nlinarith
  calc
    (s5B r a (s5Theta r a) d) ^ (D d) * (s5b r a d) ^ (r * m d) ≤
        ((d : ℝ) ^ (-s5Eps r a)) ^ (D d) * (d : ℝ) ^ (r * m d) :=
      mul_le_mul hBpow hbpow (pow_nonneg hb.le _) (pow_nonneg (Real.rpow_nonneg hdR.le _) _)
    _ = (d : ℝ) ^ (-s5Eps r a * (D d : ℝ) + (r * m d : ℕ)) := by
      rw [← Real.rpow_natCast (d : ℝ) (r * m d),
        ← Real.rpow_natCast ((d : ℝ) ^ (-s5Eps r a)) (D d), ← Real.rpow_mul hdR.le,
        ← Real.rpow_add hdR]
    _ ≤ (d : ℝ) ^ (-(m d : ℝ)) := Real.rpow_le_rpow_of_exponent_le hd1.le hexponent
    _ = Real.exp (-((m d : ℝ) * Real.log (d : ℝ))) := by
      rw [Real.rpow_def_of_pos hdR]
      congr 1
      ring

end PaperB.L20