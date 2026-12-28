import S5Limits
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-!
# H2 backstop: the final inequality of S5

For every `0 < θ < 1` with `a < (1 - θ) / r` (in particular `θ = s5Theta r a`),
the canonical parameters `α = alpha a r d`, `ρ = rho a θ r d`, `m = m d` satisfy
the final inequality of `S5_analysis` eventually in `d`.
-/

open Finset Filter
open scoped BigOperators Topology

noncomputable section

namespace PaperB.L20

open PaperB.AllLinear.N3

/-- Proved here because the name of this lemma in Mathlib depends on the version. -/
private lemma exp_natCast_mul_aux (x : ℝ) (n : ℕ) : Real.exp ((n : ℝ) * x) = Real.exp x ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [Nat.cast_succ, add_mul, one_mul, Real.exp_add, ih, pow_succ]

lemma h2_tendsto_log_nat : Tendsto (fun d : ℕ => Real.log (d : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma h2_tendsto_m : Tendsto (m : ℕ → ℕ) atTop atTop :=
  tendsto_nat_floor_atTop.comp (Real.tendsto_log_atTop.comp h2_tendsto_log_nat)

lemma h2_tendsto_m_cast : Tendsto (fun d : ℕ => (m d : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp h2_tendsto_m

lemma h2_tendsto_alpha_base (a : ℝ) :
    Tendsto (fun d : ℕ => a * Real.log (d : ℝ) / (d : ℝ)) atTop (𝓝 0) := by
  have h := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  simpa only [Function.comp_def, id_eq, mul_zero, mul_div_assoc] using h.const_mul a

lemma h2_tendsto_alpha {a : ℝ} {r : ℕ} (hr : 0 < (r : ℝ)) :
    Tendsto (fun d : ℕ => alpha a r d) atTop (𝓝 0) := by
  simpa only [alpha] using
    (h2_tendsto_alpha_base a).rpow_const_nhds_zero (by positivity : 0 < 1 / (r : ℝ))

lemma h2_tendsto_rho {a θ : ℝ} {r : ℕ} (hr : 0 < (r : ℝ)) (hθ : 0 < θ) :
    Tendsto (fun d : ℕ => rho a θ r d) atTop (𝓝 0) :=
  (h2_tendsto_alpha (a := a) (r := r) hr).rpow_const_nhds_zero hθ


lemma h2_tendsto_scaled_alpha_div {a : ℝ} {r : ℕ} (ha : 0 < a) (hr : 0 < (r : ℝ))
    (u q s : ℝ) (t : ℕ) (hp : 0 < q / (r : ℝ) - (t : ℝ) - s) :
    Tendsto (fun d : ℕ =>
      ((Real.log (d : ℝ)) ^ u * (d : ℝ) ^ t * (alpha a r d) ^ q) / (d : ℝ) ^ (-s))
      atTop (𝓝 0) := by
  let p : ℝ := q / (r : ℝ) - (t : ℝ) - s
  have hlogpow : Tendsto (fun x : ℝ =>
      (Real.log x) ^ (u + q / (r : ℝ)) / x ^ p) atTop (𝓝 0) :=
    (isLittleO_log_rpow_rpow_atTop (u + q / (r : ℝ)) hp).tendsto_div_nhds_zero
  have hmajor : Tendsto (fun d : ℕ => a ^ (q / (r : ℝ)) *
      ((Real.log (d : ℝ)) ^ (u + q / (r : ℝ)) / (d : ℝ) ^ p)) atTop (𝓝 0) := by
    simpa using (hlogpow.comp tendsto_natCast_atTop_atTop).const_mul (a ^ (q / (r : ℝ)))
  apply hmajor.congr'
  filter_upwards [eventually_ge_atTop (3 : ℕ)] with d hd
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hd1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (show 1 < d by omega)
  have hlog : 0 < Real.log (d : ℝ) := Real.log_pos hd1
  have hbase : 0 ≤ a * Real.log (d : ℝ) / (d : ℝ) := by positivity
  have halpha : 0 < alpha a r d := by
    rw [alpha]
    positivity
  have heq : Real.log (a ^ (q / (r : ℝ)) *
      ((Real.log (d : ℝ)) ^ (u + q / (r : ℝ)) / (d : ℝ) ^ p)) =
      Real.log (((Real.log (d : ℝ)) ^ u * (d : ℝ) ^ t * (alpha a r d) ^ q) /
        (d : ℝ) ^ (-s)) := by
    rw [alpha]
    simp (disch := positivity) only [Real.log_mul, Real.log_div, Real.log_rpow, Real.log_pow]
    dsimp [p]
    push_cast
    ring
  exact Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity))
    (Set.mem_Ioi.mpr (by positivity)) heq

lemma h2_eventually_sizes :
    ∀ᶠ d : ℕ in atTop,
      1 ≤ m d ∧ 1 ≤ Real.log (d : ℝ) ∧ 0 ≤ Real.log (Real.log (d : ℝ)) ∧
      (m d : ℝ) ≤ Real.log (d : ℝ) := by
  have hm : ∀ᶠ d : ℕ in atTop, 1 ≤ m d := h2_tendsto_m.eventually_ge_atTop 1
  have hlog : ∀ᶠ d : ℕ in atTop, 1 ≤ Real.log (d : ℝ) :=
    h2_tendsto_log_nat.eventually_ge_atTop 1
  have hloglog : ∀ᶠ d : ℕ in atTop, 0 ≤ Real.log (Real.log (d : ℝ)) :=
    (Real.tendsto_log_atTop.comp h2_tendsto_log_nat).eventually_ge_atTop 0
  filter_upwards [hm, hlog, hloglog] with d hm hL hLL
  have hMLL : (m d : ℝ) ≤ Real.log (Real.log (d : ℝ)) := Nat.floor_le hLL
  have hLLL : Real.log (Real.log (d : ℝ)) ≤ Real.log (d : ℝ) := Real.log_le_self (by linarith)
  exact ⟨hm, hL, hLL, hMLL.trans hLLL⟩

lemma h2_eventually_alpha_basic {a : ℝ} {r : ℕ} (ha : 0 < a) (hr : 0 < (r : ℝ)) :
    ∀ᶠ d : ℕ in atTop,
      0 < alpha a r d ∧ alpha a r d ≤ 1 / 2 ∧ 0 < (d : ℝ) ∧ 0 < Real.log (d : ℝ) := by
  have hs := h2_eventually_sizes
  have hle := (h2_tendsto_alpha (a := a) (r := r) hr).eventually_le_const
    (by norm_num : (0 : ℝ) < 1 / 2)
  filter_upwards [hs, hle] with d hs hαhalf
  obtain ⟨hm, hL, hLL, hML⟩ := hs
  have hd1 : (1 : ℝ) < (d : ℝ) := (Real.log_pos_iff (Nat.cast_nonneg d)).1 (by linarith)
  have hd : (0 : ℝ) < (d : ℝ) := by linarith
  have hlog : 0 < Real.log (d : ℝ) := by linarith
  have hαpos : 0 < alpha a r d := alpha_pos ha hd hlog
  exact ⟨hαpos, hαhalf, hd, hlog⟩

lemma h2_alpha_lt_rpow {α θ : ℝ} (hαpos : 0 < α) (hαlt1 : α < 1)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) : α < α ^ θ := by
  have hlogneg : Real.log α < 0 := Real.log_neg hαpos hαlt1
  have hmul : Real.log α < θ * Real.log α := by nlinarith
  calc
    α = Real.exp (Real.log α) := (Real.exp_log hαpos).symm
    _ < Real.exp (θ * Real.log α) := Real.exp_lt_exp.mpr hmul
    _ = α ^ θ := by
      rw [Real.rpow_def_of_pos hαpos]
      congr 1
      ring

lemma h2_eventually_alpha_lt_rho {a θ : ℝ} {r : ℕ} (ha : 0 < a) (hr : 0 < (r : ℝ))
    (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∀ᶠ d : ℕ in atTop,
      0 < alpha a r d ∧ alpha a r d < rho a θ r d ∧ rho a θ r d ≤ 1 / 2 := by
  have hα := h2_eventually_alpha_basic (a := a) (r := r) ha hr
  have hρhalf := (h2_tendsto_rho (a := a) (θ := θ) (r := r) hr hθ0).eventually_le_const
    (by norm_num : (0 : ℝ) < 1 / 2)
  filter_upwards [hα, hρhalf] with d hαd hρhalf
  obtain ⟨hαpos, hαhalf, hd, hlog⟩ := hαd
  have hαlt1 : alpha a r d < 1 := by linarith
  have hlt : alpha a r d < rho a θ r d := by
    simpa [rho] using h2_alpha_lt_rpow hαpos hαlt1 hθ0 hθ1
  exact ⟨hαpos, hlt, hρhalf⟩

lemma h2_log_rho_div_alpha {a θ : ℝ} {r : ℕ} {d : ℕ}
    (hαpos : 0 < alpha a r d) :
    Real.log (rho a θ r d / alpha a r d) = (1 - θ) * (-Real.log (alpha a r d)) := by
  unfold rho
  have hpow : 0 < (alpha a r d) ^ θ := Real.rpow_pos_of_pos hαpos θ
  rw [Real.log_div hpow.ne' hαpos.ne', Real.log_rpow hαpos]
  ring

lemma h2_log_rho_div_alpha_eq {a θ : ℝ} {r : ℕ} {d : ℕ}
    (ha : 0 < a) (hr : 0 < (r : ℝ)) (hd : 0 < (d : ℝ)) (hlog : 0 < Real.log d) :
    Real.log (rho a θ r d / alpha a r d) =
      ((1 - θ) / (r : ℝ)) * (Real.log d - Real.log (Real.log d) - Real.log a) := by
  have hαpos : 0 < alpha a r d := alpha_pos ha hd hlog
  rw [h2_log_rho_div_alpha hαpos, log_alpha ha hr hd hlog]
  field_simp
  ring

lemma h2_tendsto_loglog_div_log :
    Tendsto (fun d : ℕ => Real.log (Real.log (d : ℝ)) / Real.log (d : ℝ)) atTop (𝓝 0) :=
  (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp h2_tendsto_log_nat

lemma h2_tendsto_loglog_add_div_log (a : ℝ) :
    Tendsto (fun d : ℕ => (Real.log (Real.log (d : ℝ)) + Real.log a) / Real.log (d : ℝ))
      atTop (𝓝 0) := by
  have h1 := h2_tendsto_loglog_div_log
  have h2 := h2_tendsto_log_nat.const_div_atTop (Real.log a)
  have h := h1.add h2
  have hfun : (fun d : ℕ => Real.log (Real.log (d : ℝ)) / Real.log (d : ℝ) +
      Real.log a / Real.log (d : ℝ)) =
      (fun d : ℕ => (Real.log (Real.log (d : ℝ)) + Real.log a) / Real.log (d : ℝ)) := by
    funext d
    rw [add_div]
  rw [hfun] at h
  simpa using h

lemma h2_eventually_loglog_add_le {a c0 c : ℝ} (hc0 : 0 < c0) (hc : c < c0) :
    ∀ᶠ d : ℕ in atTop,
      Real.log (Real.log (d : ℝ)) + Real.log a ≤ ((c0 - c) / c0) * Real.log (d : ℝ) := by
  have he : 0 < (c0 - c) / c0 := div_pos (by linarith) hc0
  have hle := (h2_tendsto_loglog_add_div_log a).eventually_le_const he
  have hlog := h2_tendsto_log_nat.eventually_ge_atTop 1
  filter_upwards [hle, hlog] with d hd hlogd
  have hlogpos : 0 < Real.log (d : ℝ) := by linarith
  have h := (div_le_iff₀ hlogpos).mp hd
  simpa [mul_comm] using h

lemma h2_eventually_L_ge {r : ℕ} (hr : 2 ≤ r) {a θ : ℝ} (ha : 0 < a)
    (hθ1 : θ < 1) (hacap : a < (1 - θ) / (r : ℝ)) :
    ∀ᶠ d : ℕ in atTop,
      ((a + (1 - θ) / (r : ℝ)) / 2) * Real.log (d : ℝ) ≤
        Real.log (rho a θ r d / alpha a r d) := by
  have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  let c0 : ℝ := (1 - θ) / (r : ℝ)
  let c : ℝ := (a + c0) / 2
  have hc0 : 0 < c0 := div_pos (by linarith) hrR
  have hc : c < c0 := by dsimp [c]; linarith
  have hcc0 : c0 - c = (c0 - a) / 2 := by dsimp [c]; ring
  have hlogle := h2_eventually_loglog_add_le (a := a) (c0 := c0) (c := c) hc0 hc
  have hα := h2_eventually_alpha_basic (a := a) (r := r) ha hrR
  filter_upwards [hlogle, hα] with d hle hαd
  obtain ⟨hαpos, hαhalf, hd, hlog⟩ := hαd
  have hLeq := h2_log_rho_div_alpha_eq (a := a) (θ := θ) (r := r) (d := d) ha hrR hd hlog
  have hc0ne : c0 ≠ 0 := ne_of_gt hc0
  have hmul : c0 * (Real.log (Real.log (d : ℝ)) + Real.log a) ≤
      c0 * (((c0 - c) / c0) * Real.log (d : ℝ)) :=
    mul_le_mul_of_nonneg_left hle hc0.le
  have hsimp : c0 * (((c0 - c) / c0) * Real.log (d : ℝ)) =
      (c0 - c) * Real.log (d : ℝ) := by
    field_simp [hc0ne]
  have hc0c : c0 - c = (c0 - a) / 2 := hcc0
  dsimp [c0, c] at hsimp hle hc0c hmul ⊢
  rw [hLeq]
  dsimp [c0] at *
  nlinarith


lemma h2_kappa_le_exp_two_mul {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρhalf : ρ ≤ 1 / 2) :
    -Real.log (1 - ρ) / ρ ≤ Real.exp (2 * ρ) := by
  rcases eq_or_lt_of_le hρ0 with rfl | hρpos
  · simp [Real.exp_pos]
  · have hρ1 : ρ < 1 := by linarith
    have hden : 0 < 1 - ρ := by linarith
    have hlog : -Real.log (1 - ρ) ≤ ρ / (1 - ρ) := by
      have h := Real.one_sub_inv_le_log_of_pos hden
      have hid : 1 - (1 - ρ)⁻¹ = -ρ / (1 - ρ) := by
        field_simp
        ring
      rw [hid] at h
      have h' : -(ρ / (1 - ρ)) ≤ Real.log (1 - ρ) := by
        simpa [neg_div] using h
      linarith
    have hdiv : -Real.log (1 - ρ) / ρ ≤ 1 / (1 - ρ) := by
      rw [div_le_iff₀ hρpos]
      have hmul : (1 / (1 - ρ)) * ρ = ρ / (1 - ρ) := by field_simp
      rw [hmul]
      exact hlog
    have hinv : 1 / (1 - ρ) ≤ 1 + 2 * ρ := by
      rw [div_le_iff₀ hden]
      nlinarith [sq_nonneg ρ]
    have hexp : 1 + 2 * ρ ≤ Real.exp (2 * ρ) := by
      have := Real.add_one_le_exp (2 * ρ)
      linarith
    exact hdiv.trans (hinv.trans hexp)

lemma h2_prod_le_aux {Q ρ : ℝ} (hQpos : 0 < Q) (hρ0 : 0 ≤ ρ) (m : ℕ) :
    (∏ j ∈ range m, (Q + (j : ℝ) * ρ)) ≤
      Q ^ m * Real.exp (((m : ℝ) ^ 2 * ρ) / Q) := by
  have hQne : Q ≠ 0 := ne_of_gt hQpos
  have hfactor : ∀ j : ℕ, Q + (j : ℝ) * ρ = Q * (1 + (j : ℝ) * (ρ / Q)) := by
    intro j
    field_simp [hQne]
  have hprod : (∏ j ∈ range m, (Q + (j : ℝ) * ρ)) =
      Q ^ m * ∏ j ∈ range m, (1 + (j : ℝ) * (ρ / Q)) := by
    calc
      (∏ j ∈ range m, (Q + (j : ℝ) * ρ)) =
          ∏ j ∈ range m, Q * (1 + (j : ℝ) * (ρ / Q)) := by
        apply Finset.prod_congr rfl
        intro j _
        exact hfactor j
      _ = (∏ _j ∈ range m, Q) * ∏ j ∈ range m, (1 + (j : ℝ) * (ρ / Q)) :=
        Finset.prod_mul_distrib
      _ = Q ^ m * ∏ j ∈ range m, (1 + (j : ℝ) * (ρ / Q)) := by
        rw [Finset.prod_const, Finset.card_range]
  have hquot : 0 ≤ ρ / Q := div_nonneg hρ0 hQpos.le
  have hprodle : (∏ j ∈ range m, (1 + (j : ℝ) * (ρ / Q))) ≤
      ∏ j ∈ range m, Real.exp ((j : ℝ) * (ρ / Q)) := by
    apply Finset.prod_le_prod₀
    · intro j _
      have hj : (0 : ℝ) ≤ (j : ℝ) := by positivity
      nlinarith [mul_nonneg hj hquot]
    · intro j _
      have := Real.add_one_le_exp ((j : ℝ) * (ρ / Q))
      linarith
  have hexp_sum : (∏ j ∈ range m, Real.exp ((j : ℝ) * (ρ / Q))) =
      Real.exp (∑ j ∈ range m, (j : ℝ) * (ρ / Q)) := by
    rw [Real.exp_sum]
  have hsumle : (∑ j ∈ range m, (j : ℝ) * (ρ / Q)) ≤ ((m : ℝ) ^ 2 * ρ) / Q := by
    have hterm : ∀ j ∈ range m, (j : ℝ) * (ρ / Q) ≤ (m : ℝ) * (ρ / Q) := by
      intro j hj
      have hjm : (j : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast (Nat.le_of_lt (Finset.mem_range.mp hj))
      exact mul_le_mul_of_nonneg_right hjm hquot
    calc
      (∑ j ∈ range m, (j : ℝ) * (ρ / Q)) ≤
          ∑ _j ∈ range m, (m : ℝ) * (ρ / Q) := Finset.sum_le_sum hterm
      _ = (m : ℝ) * ((m : ℝ) * (ρ / Q)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = ((m : ℝ) ^ 2 * ρ) / Q := by
        field_simp [hQne]
  have hexple : Real.exp (∑ j ∈ range m, (j : ℝ) * (ρ / Q)) ≤
      Real.exp (((m : ℝ) ^ 2 * ρ) / Q) := Real.exp_le_exp.mpr hsumle
  calc
    (∏ j ∈ range m, (Q + (j : ℝ) * ρ)) =
        Q ^ m * ∏ j ∈ range m, (1 + (j : ℝ) * (ρ / Q)) := hprod
    _ ≤ Q ^ m * ∏ j ∈ range m, Real.exp ((j : ℝ) * (ρ / Q)) :=
      mul_le_mul_of_nonneg_left hprodle (pow_nonneg hQpos.le m)
    _ = Q ^ m * Real.exp (∑ j ∈ range m, (j : ℝ) * (ρ / Q)) := by rw [hexp_sum]
    _ ≤ Q ^ m * Real.exp (((m : ℝ) ^ 2 * ρ) / Q) :=
      mul_le_mul_of_nonneg_left hexple (pow_nonneg hQpos.le m)

lemma h2_tendsto_m_mul_rho {a θ : ℝ} {r : ℕ} (ha : 0 < a) (hr : 0 < (r : ℝ))
    (hθ : 0 < θ) :
    Tendsto (fun d : ℕ => (m d : ℝ) * rho a θ r d) atTop (𝓝 0) := by
  have hbase := h2_tendsto_scaled_alpha_div (a := a) (r := r) ha hr
    (u := 1) (q := θ) (s := 0) (t := 0)
    (by simpa using div_pos hθ hr : 0 < θ / (r : ℝ) - ((0 : ℕ) : ℝ) - (0 : ℝ))
  have hlogrho : Tendsto (fun d : ℕ => Real.log (d : ℝ) * rho a θ r d) atTop (𝓝 0) := by
    have hfun : (fun d : ℕ =>
        ((Real.log (d : ℝ)) ^ (1 : ℝ) * (d : ℝ) ^ (0 : ℕ) *
          (alpha a r d) ^ θ) / (d : ℝ) ^ (-(0 : ℝ))) =
        (fun d : ℕ => Real.log (d : ℝ) * rho a θ r d) := by
      funext d
      simp [rho, Real.rpow_zero]
    rw [hfun] at hbase
    exact hbase
  have hs := h2_eventually_sizes
  have hα := h2_eventually_alpha_basic (a := a) (r := r) ha hr
  have hnonneg : ∀ᶠ d : ℕ in atTop, 0 ≤ (m d : ℝ) * rho a θ r d := by
    filter_upwards [hs, hα] with d hd hαd
    exact mul_nonneg (by positivity) (le_of_lt (Real.rpow_pos_of_pos hαd.1 θ))
  have hle : ∀ᶠ d : ℕ in atTop,
      (m d : ℝ) * rho a θ r d ≤ Real.log (d : ℝ) * rho a θ r d := by
    filter_upwards [hs, hα] with d hd hαd
    exact mul_le_mul_of_nonneg_right hd.2.2.2 (le_of_lt (Real.rpow_pos_of_pos hαd.1 θ))
  exact squeeze_zero' hnonneg hle hlogrho

lemma h2_tendsto_m2_rho_div_Q {a θ : ℝ} {r : ℕ} (ha : 0 < a) (hr : 0 < (r : ℝ))
    (hθ : 0 < θ) :
    Tendsto (fun d : ℕ =>
      (m d : ℝ) ^ 2 * rho a θ r d / ((d : ℝ) * (alpha a r d) ^ r)) atTop (𝓝 0) := by
  have hbase := h2_tendsto_scaled_alpha_div (a := a) (r := r) ha hr
    (u := 1) (q := θ) (s := 0) (t := 0)
    (by simpa using div_pos hθ hr : 0 < θ / (r : ℝ) - ((0 : ℕ) : ℝ) - (0 : ℝ))
  have hlogrho : Tendsto (fun d : ℕ => Real.log (d : ℝ) * rho a θ r d) atTop (𝓝 0) := by
    have hfun : (fun d : ℕ =>
        ((Real.log (d : ℝ)) ^ (1 : ℝ) * (d : ℝ) ^ (0 : ℕ) *
          (alpha a r d) ^ θ) / (d : ℝ) ^ (-(0 : ℝ))) =
        (fun d : ℕ => Real.log (d : ℝ) * rho a θ r d) := by
      funext d
      simp [rho, Real.rpow_zero]
    rw [hfun] at hbase
    exact hbase
  have hg : Tendsto (fun d : ℕ => Real.log (d : ℝ) * rho a θ r d / a) atTop (𝓝 0) := by
    simpa using hlogrho.div_const a
  have hs := h2_eventually_sizes
  have hα := h2_eventually_alpha_basic (a := a) (r := r) ha hr
  have hnonneg : ∀ᶠ d : ℕ in atTop,
      0 ≤ (m d : ℝ) ^ 2 * rho a θ r d / ((d : ℝ) * (alpha a r d) ^ r) := by
    filter_upwards [hα] with d hαd
    have hρpos : 0 < rho a θ r d := Real.rpow_pos_of_pos hαd.1 θ
    have hQpos : 0 < (d : ℝ) * (alpha a r d) ^ r :=
      mul_pos hαd.2.2.1 (pow_pos hαd.1 r)
    exact div_nonneg (mul_nonneg (sq_nonneg _) hρpos.le) hQpos.le
  have hle : ∀ᶠ d : ℕ in atTop,
      (m d : ℝ) ^ 2 * rho a θ r d / ((d : ℝ) * (alpha a r d) ^ r) ≤
        Real.log (d : ℝ) * rho a θ r d / a := by
    filter_upwards [hs, hα] with d hd hαd
    have hρpos : 0 < rho a θ r d := Real.rpow_pos_of_pos hαd.1 θ
    have hQpos : 0 < (d : ℝ) * (alpha a r d) ^ r :=
      mul_pos hαd.2.2.1 (pow_pos hαd.1 r)
    have hmle : (m d : ℝ) ≤ Real.log (d : ℝ) := hd.2.2.2
    have hmlog0 : 0 ≤ (m d : ℝ) := by positivity
    have hlog0 : 0 < Real.log (d : ℝ) := hαd.2.2.2
    have hm2le : (m d : ℝ) ^ 2 ≤ (Real.log (d : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hmlog0 hmle 2
    have h1 : (m d : ℝ) ^ 2 * rho a θ r d ≤
        (Real.log (d : ℝ)) ^ 2 * rho a θ r d :=
      mul_le_mul_of_nonneg_right hm2le hρpos.le
    have h2 := div_le_div_of_nonneg_right h1 hQpos.le
    have hr0 : r ≠ 0 := by
      have hrpos : 0 < r := by exact_mod_cast hr
      exact Nat.ne_of_gt hrpos
    have hQeq : (d : ℝ) * (alpha a r d) ^ r = a * Real.log (d : ℝ) :=
      d_mul_alpha_pow ha.le hr0 hαd.2.2.1.ne'
    have heq : (Real.log (d : ℝ)) ^ 2 * rho a θ r d / ((d : ℝ) * (alpha a r d) ^ r) =
        Real.log (d : ℝ) * rho a θ r d / a := by
      rw [hQeq]
      field_simp [ha.ne', hlog0.ne']
    exact h2.trans_eq heq
  exact squeeze_zero' hnonneg hle hg

lemma h2_tendsto_exp_exponent {a θ : ℝ} {r : ℕ} (ha : 0 < a) (hr : 0 < (r : ℝ))
    (hθ : 0 < θ) :
    Tendsto (fun d : ℕ => Real.exp (2 * ((m d : ℝ) * rho a θ r d) +
      ((m d : ℝ) ^ 2 * rho a θ r d) / ((d : ℝ) * (alpha a r d) ^ r))) atTop (𝓝 1) := by
  have h1 := (h2_tendsto_m_mul_rho (a := a) (θ := θ) (r := r) ha hr hθ).const_mul 2
  have h2 := h2_tendsto_m2_rho_div_Q (a := a) (θ := θ) (r := r) ha hr hθ
  have hsum := h1.add h2
  have hsum0 : Tendsto (fun d : ℕ => 2 * ((m d : ℝ) * rho a θ r d) +
      ((m d : ℝ) ^ 2 * rho a θ r d) / ((d : ℝ) * (alpha a r d) ^ r))
      atTop (𝓝 0) := by
    simpa using hsum
  simpa [Function.comp_def] using Real.tendsto_exp_nhds_zero_nhds_one.comp hsum0


theorem S5_final_inequality_eventually {r : ℕ} (hr : 2 ≤ r) {a θ : ℝ} (ha : 0 < a)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hacap : a < (1 - θ) / (r : ℝ))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ d : ℕ in atTop,
      (1 + δ)⁻¹ ≤ 1 - 2 *
        (-Real.log (1 - rho a θ r d) / rho a θ r d) ^ (m d) *
        (∏ j ∈ Finset.range (m d),
          ((d : ℝ) * (alpha a r d) ^ r + (j : ℝ) * rho a θ r d)) /
        Real.log (rho a θ r d / alpha a r d) ^ (m d) := by
  have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  let c0 : ℝ := (1 - θ) / (r : ℝ)
  let c : ℝ := (a + c0) / 2
  have hc0 : 0 < c0 := div_pos (by linarith) hrR
  have hca : a < c := by dsimp [c]; linarith
  have hcc0 : c < c0 := by dsimp [c]; linarith
  have hcpos : 0 < c := ha.trans hca
  let q0 : ℝ := a / c
  have hq0_nonneg : 0 ≤ q0 := div_nonneg ha.le hcpos.le
  have hq0_lt1 : q0 < 1 := (div_lt_one hcpos).mpr hca
  have hLge := h2_eventually_L_ge (r := r) hr (a := a) (θ := θ) ha hθ1 hacap
  have hαrho := h2_eventually_alpha_lt_rho (a := a) (θ := θ) (r := r) ha hrR hθ0 hθ1
  have hsizes := h2_eventually_sizes
  have hexp := h2_tendsto_exp_exponent (a := a) (θ := θ) (r := r) ha hrR hθ0
  have hexp_le : ∀ᶠ d : ℕ in atTop,
      Real.exp (2 * ((m d : ℝ) * rho a θ r d) +
        ((m d : ℝ) ^ 2 * rho a θ r d) / ((d : ℝ) * (alpha a r d) ^ r)) ≤ 2 :=
    hexp.eventually_le_const (by norm_num : (1 : ℝ) < 2)
  have hqlim : Tendsto (fun d : ℕ => q0 ^ (m d)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq0_nonneg hq0_lt1).comp h2_tendsto_m
  have hq_le : ∀ᶠ d : ℕ in atTop, q0 ^ (m d) ≤ δ / (4 * (1 + δ)) :=
    hqlim.eventually_le_const (by positivity : (0 : ℝ) < δ / (4 * (1 + δ)))
  filter_upwards [hαrho, hsizes, hLge, hexp_le, hq_le] with d hαd hsize hLge_d hexp_le_d hq_le_d
  obtain ⟨hαpos, hαρ, hρhalf⟩ := hαd
  obtain ⟨hm1, hlog1, hloglog0, hmlelog⟩ := hsize
  have hdpos : 0 < (d : ℝ) := by
    have hlog0 : 0 < Real.log (d : ℝ) := by linarith
    have hd1 : (1 : ℝ) < (d : ℝ) := (Real.log_pos_iff (Nat.cast_nonneg d)).1 hlog0
    linarith
  have hlogpos : 0 < Real.log (d : ℝ) := by linarith
  have hρpos : 0 < rho a θ r d := lt_trans hαpos hαρ
  have hρ0 : 0 ≤ rho a θ r d := hρpos.le
  have hρ1 : rho a θ r d < 1 := by linarith
  have hLpos : 0 < Real.log (rho a θ r d / alpha a r d) := by
    apply Real.log_pos
    exact (one_lt_div hαpos).mpr hαρ
  let Q : ℝ := (d : ℝ) * (alpha a r d) ^ r
  have hQpos : 0 < Q := mul_pos hdpos (pow_pos hαpos r)
  have hr0 : r ≠ 0 := by omega
  have hQeq : Q = a * Real.log (d : ℝ) :=
    d_mul_alpha_pow ha.le hr0 hdpos.ne'
  let κ : ℝ := -Real.log (1 - rho a θ r d) / rho a θ r d
  have hκnonneg : 0 ≤ κ := by
    dsimp [κ]
    have hlogle : Real.log (1 - rho a θ r d) ≤ 0 :=
      Real.log_nonpos (by linarith) (by linarith)
    exact div_nonneg (neg_nonneg.mpr hlogle) hρpos.le
  have hκle : κ ≤ Real.exp (2 * rho a θ r d) := h2_kappa_le_exp_two_mul hρ0 hρhalf
  have hκpow : κ ^ (m d) ≤ Real.exp (2 * ((m d : ℝ) * rho a θ r d)) := by
    calc
      κ ^ (m d) ≤ (Real.exp (2 * rho a θ r d)) ^ (m d) :=
        pow_le_pow_left₀ hκnonneg hκle (m d)
      _ = Real.exp (((m d : ℝ)) * (2 * rho a θ r d)) := by
        rw [exp_natCast_mul_aux]
      _ = Real.exp (2 * ((m d : ℝ) * rho a θ r d)) := by ring_nf
  let Prod : ℝ := ∏ j ∈ Finset.range (m d),
    ((d : ℝ) * (alpha a r d) ^ r + (j : ℝ) * rho a θ r d)
  have hProd_nonneg : 0 ≤ Prod := by
    dsimp [Prod]
    apply Finset.prod_nonneg
    intro j _
    have hQ0 : 0 ≤ (d : ℝ) * (alpha a r d) ^ r := hQpos.le
    have hj : (0 : ℝ) ≤ (j : ℝ) := by positivity
    nlinarith [mul_nonneg hj hρ0]
  have hProd_le : Prod ≤ Q ^ (m d) *
      Real.exp (((m d : ℝ) ^ 2 * rho a θ r d) / Q) := by
    dsimp [Prod, Q]
    exact h2_prod_le_aux hQpos hρ0 (m d)
  have hLpowpos : 0 < Real.log (rho a θ r d / alpha a r d) ^ (m d) :=
    pow_pos hLpos _
  have hnum_le : κ ^ (m d) * Prod ≤
      Real.exp (2 * ((m d : ℝ) * rho a θ r d)) *
        (Q ^ (m d) * Real.exp (((m d : ℝ) ^ 2 * rho a θ r d) / Q)) := by
    calc
      κ ^ (m d) * Prod ≤
          Real.exp (2 * ((m d : ℝ) * rho a θ r d)) * Prod :=
        mul_le_mul_of_nonneg_right hκpow hProd_nonneg
      _ ≤ Real.exp (2 * ((m d : ℝ) * rho a θ r d)) *
            (Q ^ (m d) * Real.exp (((m d : ℝ) ^ 2 * rho a θ r d) / Q)) :=
        mul_le_mul_of_nonneg_left hProd_le (Real.exp_pos _).le
  have hTle1 : κ ^ (m d) * Prod / Real.log (rho a θ r d / alpha a r d) ^ (m d) ≤
      (Real.exp (2 * ((m d : ℝ) * rho a θ r d)) *
        (Q ^ (m d) * Real.exp (((m d : ℝ) ^ 2 * rho a θ r d) / Q))) /
        Real.log (rho a θ r d / alpha a r d) ^ (m d) :=
    div_le_div_of_nonneg_right hnum_le hLpowpos.le
  let Aexp : ℝ := 2 * ((m d : ℝ) * rho a θ r d)
  let Eexp : ℝ := ((m d : ℝ) ^ 2 * rho a θ r d) / Q
  have hTle2 :
      (Real.exp (2 * ((m d : ℝ) * rho a θ r d)) *
        (Q ^ (m d) * Real.exp (((m d : ℝ) ^ 2 * rho a θ r d) / Q))) /
        Real.log (rho a θ r d / alpha a r d) ^ (m d) =
      Real.exp (Aexp + Eexp) * (Q / Real.log (rho a θ r d / alpha a r d)) ^ (m d) := by
    dsimp [Aexp, Eexp]
    have hLne : Real.log (rho a θ r d / alpha a r d) ≠ 0 := ne_of_gt hLpos
    have hexpne : Real.exp (((m d : ℝ) ^ 2 * rho a θ r d) / Q) ≠ 0 :=
      ne_of_gt (Real.exp_pos _)
    calc
      (Real.exp (2 * ((m d : ℝ) * rho a θ r d)) *
          (Q ^ (m d) * Real.exp (((m d : ℝ) ^ 2 * rho a θ r d) / Q))) /
          Real.log (rho a θ r d / alpha a r d) ^ (m d) =
        (Real.exp (2 * ((m d : ℝ) * rho a θ r d)) *
          Real.exp (((m d : ℝ) ^ 2 * rho a θ r d) / Q)) *
          (Q ^ (m d) / Real.log (rho a θ r d / alpha a r d) ^ (m d)) := by
        field_simp [ne_of_gt (pow_pos hLpos (m d)), hexpne]
      _ = Real.exp (2 * ((m d : ℝ) * rho a θ r d) + ((m d : ℝ) ^ 2 * rho a θ r d) / Q) *
          (Q / Real.log (rho a θ r d / alpha a r d)) ^ (m d) := by
        rw [← Real.exp_add, div_pow]
  have hQL_le : Q / Real.log (rho a θ r d / alpha a r d) ≤ q0 := by
    rw [div_le_iff₀ hLpos]
    rw [hQeq]
    have hq0c : q0 * c = a := by dsimp [q0]; field_simp [ne_of_gt hcpos]
    have hmul : a * Real.log (d : ℝ) = q0 * (c * Real.log (d : ℝ)) := by
      rw [← hq0c]
      ring
    rw [hmul]
    exact mul_le_mul_of_nonneg_left hLge_d hq0_nonneg
  have hQLpow : (Q / Real.log (rho a θ r d / alpha a r d)) ^ (m d) ≤ q0 ^ (m d) :=
    pow_le_pow_left₀ (div_nonneg hQpos.le hLpos.le) hQL_le (m d)
  have hT_bound : κ ^ (m d) * Prod / Real.log (rho a θ r d / alpha a r d) ^ (m d) ≤
      Real.exp (Aexp + Eexp) * q0 ^ (m d) := by
    calc
      κ ^ (m d) * Prod / Real.log (rho a θ r d / alpha a r d) ^ (m d) ≤
          Real.exp (Aexp + Eexp) * (Q / Real.log (rho a θ r d / alpha a r d)) ^ (m d) := by
        calc
          κ ^ (m d) * Prod / Real.log (rho a θ r d / alpha a r d) ^ (m d) ≤
              (Real.exp (2 * ((m d : ℝ) * rho a θ r d)) *
                (Q ^ (m d) * Real.exp (((m d : ℝ) ^ 2 * rho a θ r d) / Q))) /
                Real.log (rho a θ r d / alpha a r d) ^ (m d) := hTle1
          _ = Real.exp (Aexp + Eexp) *
              (Q / Real.log (rho a θ r d / alpha a r d)) ^ (m d) := hTle2
      _ ≤ Real.exp (Aexp + Eexp) * q0 ^ (m d) :=
        mul_le_mul_of_nonneg_left hQLpow (Real.exp_pos _).le
  have hTsmall : κ ^ (m d) * Prod / Real.log (rho a θ r d / alpha a r d) ^ (m d) ≤
      δ / (2 * (1 + δ)) := by
    have hexp_le' : Real.exp (Aexp + Eexp) ≤ 2 := by
      dsimp [Aexp, Eexp, Q]
      exact hexp_le_d
    calc
      κ ^ (m d) * Prod / Real.log (rho a θ r d / alpha a r d) ^ (m d) ≤
          Real.exp (Aexp + Eexp) * q0 ^ (m d) := hT_bound
      _ ≤ 2 * q0 ^ (m d) :=
        mul_le_mul_of_nonneg_right hexp_le' (pow_nonneg hq0_nonneg _)
      _ ≤ 2 * (δ / (4 * (1 + δ))) :=
        mul_le_mul_of_nonneg_left hq_le_d (by norm_num)
      _ = δ / (2 * (1 + δ)) := by
        field_simp [show (1 + δ) ≠ 0 by linarith]
        ring
  have h2T : 2 * (κ ^ (m d) * Prod / Real.log (rho a θ r d / alpha a r d) ^ (m d)) ≤
      δ / (1 + δ) := by
    calc
      2 * (κ ^ (m d) * Prod / Real.log (rho a θ r d / alpha a r d) ^ (m d)) ≤
          2 * (δ / (2 * (1 + δ))) :=
        mul_le_mul_of_nonneg_left hTsmall (by norm_num)
      _ = δ / (1 + δ) := by
        field_simp [show (1 + δ) ≠ 0 by linarith]
  have hfinal : (1 + δ)⁻¹ = 1 - δ / (1 + δ) := by
    field_simp [show (1 + δ) ≠ 0 by linarith]
    ring
  rw [hfinal]
  have heq2 : 2 * κ ^ (m d) * Prod / Real.log (rho a θ r d / alpha a r d) ^ (m d) =
      2 * (κ ^ (m d) * Prod / Real.log (rho a θ r d / alpha a r d) ^ (m d)) := by ring
  rw [heq2]
  linarith


/-- Specialization to the concrete `s5Theta` choice from `S5Limits.lean`. -/
theorem S5_final_inequality_s5Theta {r : ℕ} (hr : 2 ≤ r) {a : ℝ} (ha : 0 < a)
    (hac : a < PaperB.AllLinear.N3.criticalA r) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ d : ℕ in atTop,
      (1 + δ)⁻¹ ≤ 1 - 2 *
        (-Real.log (1 - rho a (s5Theta r a) r d) / rho a (s5Theta r a) r d) ^ (m d) *
        (∏ j ∈ Finset.range (m d),
          ((d : ℝ) * (alpha a r d) ^ r + (j : ℝ) * rho a (s5Theta r a) r d)) /
        Real.log (rho a (s5Theta r a) r d / alpha a r d) ^ (m d) :=
  S5_final_inequality_eventually hr ha (s5Theta_pos hr hac)
    (s5Theta_upper hr ha hac) (s5_a_lt_cap hr ha hac) hδ

end PaperB.L20
