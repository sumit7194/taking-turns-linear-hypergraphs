import L20Defs
import S5Limits
import Iteration

open Finset Filter
open scoped BigOperators Topology

noncomputable section

namespace PaperB.L20

open PaperB.AllLinear.N3

/-- A deliberately enlarged coefficient: the full-charge allowance is repeated
at every `k`, which avoids a separate top case in all subsequent estimates. -/
noncomputable def s5Coeff (r : ℕ) (a : ℝ) (d Ns k : ℕ) : ℝ :=
  4 * ((d : ℝ) * (Ns : ℝ) ^ 2 * (alpha a r d) ^ (2 * r - 1) +
    (Ns : ℝ) ^ 3 * (alpha a r d) ^ k)

lemma s5Coeff_nonneg {r : ℕ} {a : ℝ} {d Ns k : ℕ} (ha : 0 < a) :
    0 ≤ s5Coeff r a d Ns k := by
  have hα0 : 0 ≤ alpha a r d := by
    rw [alpha]
    positivity
  rw [s5Coeff]
  positivity

lemma s5_charge_sum_le {r : ℕ} {a : ℝ} {d N Ns : ℕ} {G : ℕ → ℝ}
    (hr : 2 ≤ r) (ha : 0 < a) (hN : N ≤ Ns) (hG : ∀ n, 0 ≤ G n) :
    4 * ((d : ℝ) * (N : ℝ) ^ 2 * (alpha a r d) ^ (2 * r - 1) * G (N + (2 * r - 1)) +
      (N : ℝ) ^ 3 * ∑ k ∈ Ico 1 (2 * r - 1), (alpha a r d) ^ k * G (N + k)) ≤
    ∑ k ∈ Icc 1 (2 * r - 1), s5Coeff r a d Ns k * G (N + k) := by
  have hh : 1 ≤ 2 * r - 1 := by omega
  have hα0 : 0 ≤ alpha a r d := by
    have hd : 0 ≤ (d : ℝ) := Nat.cast_nonneg _
    have hlog : 0 ≤ Real.log (d : ℝ) := Real.log_natCast_nonneg d
    rw [alpha]
    positivity
  have hNR : (N : ℝ) ≤ (Ns : ℝ) := by exact_mod_cast hN
  have hN2 : (N : ℝ) ^ 2 ≤ (Ns : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hNR _
  have hN3 : (N : ℝ) ^ 3 ≤ (Ns : ℝ) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hNR _
  rw [Icc_eq_cons_Ico hh, sum_cons]
  conv_rhs => rw [add_comm]
  rw [show 4 * ((d : ℝ) * (N : ℝ) ^ 2 * (alpha a r d) ^ (2 * r - 1) * G (N + (2 * r - 1)) +
      (N : ℝ) ^ 3 * ∑ k ∈ Ico 1 (2 * r - 1), (alpha a r d) ^ k * G (N + k)) =
    4 * ((N : ℝ) ^ 3 * ∑ k ∈ Ico 1 (2 * r - 1), (alpha a r d) ^ k * G (N + k)) +
      4 * ((d : ℝ) * (N : ℝ) ^ 2 * (alpha a r d) ^ (2 * r - 1) * G (N + (2 * r - 1))) by ring]
  apply add_le_add
  · have hdist : 4 * ((N : ℝ) ^ 3 * ∑ k ∈ Ico 1 (2 * r - 1), (alpha a r d) ^ k * G (N + k)) =
        ∑ k ∈ Ico 1 (2 * r - 1), 4 * ((N : ℝ) ^ 3 * ((alpha a r d) ^ k * G (N + k))) := by
      rw [Finset.mul_sum, Finset.mul_sum]
    rw [hdist]
    apply Finset.sum_le_sum
    intro k hk
    have hpow : (N : ℝ) ^ 3 * ((alpha a r d) ^ k * G (N + k)) ≤
        (Ns : ℝ) ^ 3 * ((alpha a r d) ^ k * G (N + k)) := by
      have h₁ := mul_le_mul_of_nonneg_right hN3 (pow_nonneg hα0 k)
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right h₁ (hG (N + k))
    have hmain := mul_le_mul_of_nonneg_left hpow (by norm_num : (0 : ℝ) ≤ 4)
    have hextra : 0 ≤ 4 * ((d : ℝ) * (Ns : ℝ) ^ 2 * (alpha a r d) ^ (2 * r - 1) * G (N + k)) := by
      exact mul_nonneg (by norm_num) (mul_nonneg
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _))
          (pow_nonneg hα0 _)) (hG _))
    rw [s5Coeff]
    nlinarith
  · have hfull : (d : ℝ) * (N : ℝ) ^ 2 * (alpha a r d) ^ (2 * r - 1) * G (N + (2 * r - 1)) ≤
        (d : ℝ) * (Ns : ℝ) ^ 2 * (alpha a r d) ^ (2 * r - 1) * G (N + (2 * r - 1)) := by
      have h₁ := mul_le_mul_of_nonneg_left hN2 (Nat.cast_nonneg d)
      have h₂ := mul_le_mul_of_nonneg_right h₁ (pow_nonneg hα0 (2 * r - 1))
      exact mul_le_mul_of_nonneg_right h₂ (hG _)
    have hmain := mul_le_mul_of_nonneg_left hfull (by norm_num : (0 : ℝ) ≤ 4)
    have hextra : 0 ≤ 4 * ((Ns : ℝ) ^ 3 * (alpha a r d) ^ (2 * r - 1) * G (N + (2 * r - 1))) := by
      exact mul_nonneg (by norm_num) (mul_nonneg
        (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg hα0 _)) (hG _))
    rw [s5Coeff]
    nlinarith


lemma s5_recRHS_le {r : ℕ} {a : ℝ} {d N Ns : ℕ} {ρ : ℝ} {G : ℕ → ℝ}
    (hr : 2 ≤ r) (ha : 0 < a) (hρ : 0 < ρ) (hρhalf : ρ ≤ 1 / 2)
    (hN : N ≤ Ns) (hG : ∀ n, 0 ≤ G n) :
    recRHS r d (alpha a r d) ρ G N ≤
      cStar ρ Ns * (1 + ∑ k ∈ Icc 1 (2 * r - 1), s5Coeff r a d Ns k * G (N + k)) := by
  let T : ℝ := (d : ℝ) * (N : ℝ) ^ 2 * (alpha a r d) ^ (2 * r - 1) * G (N + (2 * r - 1)) +
    (N : ℝ) ^ 3 * ∑ k ∈ Ico 1 (2 * r - 1), (alpha a r d) ^ k * G (N + k)
  let S : ℝ := ∑ k ∈ Icc 1 (2 * r - 1), s5Coeff r a d Ns k * G (N + k)
  have hS : 4 * T ≤ S := by
    dsimp [T, S]
    exact s5_charge_sum_le hr ha hN hG
  have hT0 : 0 ≤ 4 * T := by
    have hsum : 0 ≤ ∑ k ∈ Ico 1 (2 * r - 1), (alpha a r d) ^ k * G (N + k) := by
      apply Finset.sum_nonneg
      intro k hk
      have hα0 : 0 ≤ alpha a r d := by
        rw [alpha]
        positivity
      exact mul_nonneg (pow_nonneg hα0 _) (hG _)
    have hα0 : 0 ≤ alpha a r d := by
      rw [alpha]
      positivity
    dsimp [T]
    exact mul_nonneg (by norm_num) (add_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (pow_nonneg (Nat.cast_nonneg _) _)) (pow_nonneg hα0 _)) (hG _))
      (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) hsum))
  have hS0 : 0 ≤ S := by
    dsimp [S]
    apply Finset.sum_nonneg
    intro k hk
    exact mul_nonneg (s5Coeff_nonneg ha) (hG _)
  have hden : 0 < 1 - ρ := by linarith
  have hi1 : 1 ≤ (1 - ρ)⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hden]
    linarith
  have hNs2 : N ^ 2 ≤ Ns ^ 2 := Nat.pow_le_pow_left hN _
  have hC0 : 0 ≤ cStar ρ Ns := (cStar_pos (by linarith) _).le
  have hC1 : ((1 - ρ)⁻¹) ^ (N ^ 2) ≤ cStar ρ Ns := by
    rw [cStar]
    apply pow_le_pow_right₀ hi1
    omega
  have hC2 : ((1 - ρ)⁻¹) ^ (N ^ 2 + N) ≤ cStar ρ Ns := by
    rw [cStar]
    apply pow_le_pow_right₀ hi1
    exact Nat.add_le_add hNs2 hN
  rw [recRHS]
  change ((1 - ρ)⁻¹) ^ (N ^ 2) * (1 + 4 * ((1 - ρ)⁻¹) ^ N * T) ≤
    cStar ρ Ns * (1 + S)
  rw [show ((1 - ρ)⁻¹) ^ (N ^ 2) * (1 + 4 * ((1 - ρ)⁻¹) ^ N * T) =
    ((1 - ρ)⁻¹) ^ (N ^ 2) + ((1 - ρ)⁻¹) ^ (N ^ 2 + N) * (4 * T) by
      rw [pow_add]
      ring]
  calc
    ((1 - ρ)⁻¹) ^ (N ^ 2) + ((1 - ρ)⁻¹) ^ (N ^ 2 + N) * (4 * T) ≤
        cStar ρ Ns + cStar ρ Ns * S :=
      add_le_add hC1 (mul_le_mul hC2 hS hT0 hC0)
    _ = cStar ρ Ns * (1 + S) := by ring


lemma s5H_eq_natCast {r : ℕ} (hr : 2 ≤ r) : s5H r = ((2 * r - 1 : ℕ) : ℝ) := by
  dsimp [s5H]
  rw [Nat.cast_sub (by omega : 1 ≤ 2 * r)]
  push_cast
  ring

lemma s5b_eq_rpow {r : ℕ} {a : ℝ} {d : ℕ} (hα : 0 < alpha a r d) :
    s5b r a d = (alpha a r d) ^ (s5Theta r a - 1) := by
  rw [s5b, rho]
  exact (Real.rpow_sub_one hα.ne' _).symm

lemma s5b_pow {r : ℕ} {a : ℝ} {d : ℕ} (hα : 0 < alpha a r d) (k : ℕ) :
    (s5b r a d) ^ k = (alpha a r d) ^ ((s5Theta r a - 1) * (k : ℝ)) := by
  rw [s5b_eq_rpow hα, ← Real.rpow_mul_natCast hα.le]

lemma s5_full_weight_le {r : ℕ} {a : ℝ} {d k : ℕ}
    (hr : 2 ≤ r) (hα : 0 < alpha a r d) (hα1 : alpha a r d < 1)
    (hθ0 : 0 < s5Theta r a) (hθ1 : s5Theta r a < 1) (hk : k ≤ 2 * r - 1) :
    (alpha a r d) ^ (2 * r - 1) * (s5b r a d) ^ k ≤
      (alpha a r d) ^ (s5Theta r a * s5H r) := by
  have hkR : (k : ℝ) ≤ ((2 * r - 1 : ℕ) : ℝ) := by exact_mod_cast hk
  have hH := s5H_eq_natCast hr
  have hnn : 0 ≤ (1 - s5Theta r a) * (((2 * r - 1 : ℕ) : ℝ) - (k : ℝ)) := by
    apply mul_nonneg
    · linarith
    · linarith
  have hexp : s5Theta r a * s5H r ≤
      ((2 * r - 1 : ℕ) : ℝ) + (s5Theta r a - 1) * (k : ℝ) := by
    rw [hH]
    nlinarith
  calc
    (alpha a r d) ^ (2 * r - 1) * (s5b r a d) ^ k =
        (alpha a r d) ^ (((2 * r - 1 : ℕ) : ℝ)) *
          (alpha a r d) ^ ((s5Theta r a - 1) * (k : ℝ)) := by
      rw [Real.rpow_natCast, s5b_pow hα]
    _ = (alpha a r d) ^ (((2 * r - 1 : ℕ) : ℝ) + (s5Theta r a - 1) * (k : ℝ)) := by
      rw [Real.rpow_add hα]
    _ ≤ (alpha a r d) ^ (s5Theta r a * s5H r) :=
      Real.rpow_le_rpow_of_exponent_ge hα hα1.le hexp

lemma s5_other_weight_le {r : ℕ} {a : ℝ} {d k : ℕ}
    (hα : 0 < alpha a r d) (hα1 : alpha a r d < 1)
    (hθ0 : 0 < s5Theta r a) (hk : 1 ≤ k) :
    (alpha a r d) ^ k * (s5b r a d) ^ k ≤ (alpha a r d) ^ (s5Theta r a) := by
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hnn : 0 ≤ s5Theta r a * ((k : ℝ) - 1) := mul_nonneg hθ0.le (by linarith)
  calc
    (alpha a r d) ^ k * (s5b r a d) ^ k =
        (alpha a r d) ^ (k : ℝ) * (alpha a r d) ^ ((s5Theta r a - 1) * (k : ℝ)) := by
      rw [Real.rpow_natCast, s5b_pow hα]
    _ = (alpha a r d) ^ ((k : ℝ) + (s5Theta r a - 1) * (k : ℝ)) := by
      rw [Real.rpow_add hα]
    _ = (alpha a r d) ^ (s5Theta r a * (k : ℝ)) := by congr 1; ring
    _ ≤ (alpha a r d) ^ (s5Theta r a) := by
      apply Real.rpow_le_rpow_of_exponent_ge hα hα1.le
      nlinarith

lemma s5Coeff_weight_le {r : ℕ} {a : ℝ} {d Ns k : ℕ}
    (hr : 2 ≤ r) (hα : 0 < alpha a r d) (hα1 : alpha a r d < 1)
    (hθ0 : 0 < s5Theta r a) (hθ1 : s5Theta r a < 1)
    (hk : k ∈ Icc 1 (2 * r - 1)) :
    s5Coeff r a d Ns k * (s5b r a d) ^ k ≤
      4 * ((d : ℝ) * (Ns : ℝ) ^ 2 * (alpha a r d) ^ (s5Theta r a * s5H r) +
        (Ns : ℝ) ^ 3 * (alpha a r d) ^ (s5Theta r a)) := by
  have hk' := Finset.mem_Icc.mp hk
  rw [s5Coeff]
  calc
    (4 * ((d : ℝ) * (Ns : ℝ) ^ 2 * (alpha a r d) ^ (2 * r - 1) +
        (Ns : ℝ) ^ 3 * (alpha a r d) ^ k)) * (s5b r a d) ^ k =
      4 * ((d : ℝ) * (Ns : ℝ) ^ 2 *
          ((alpha a r d) ^ (2 * r - 1) * (s5b r a d) ^ k) +
        (Ns : ℝ) ^ 3 * ((alpha a r d) ^ k * (s5b r a d) ^ k)) := by ring
    _ ≤ 4 * ((d : ℝ) * (Ns : ℝ) ^ 2 * (alpha a r d) ^ (s5Theta r a * s5H r) +
        (Ns : ℝ) ^ 3 * (alpha a r d) ^ (s5Theta r a)) := by
      apply mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by norm_num)
      · exact mul_le_mul_of_nonneg_left
          (s5_full_weight_le hr hα hα1 hθ0 hθ1 hk'.2)
          (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _))
      · exact mul_le_mul_of_nonneg_left (s5_other_weight_le hα hα1 hθ0 hk'.1)
          (pow_nonneg (Nat.cast_nonneg _) _)

lemma s5_sum_coeff_le_A {r : ℕ} {a : ℝ} {d : ℕ}
    (hr : 2 ≤ r) (hα : 0 < alpha a r d) (hα1 : alpha a r d ≤ 1) :
    (∑ k ∈ Icc 1 (2 * r - 1), s5Coeff r a d (Nstar r d) k) ≤ s5A r a d := by
  have hH := s5H_eq_natCast hr
  have hterm : ∀ k ∈ Icc 1 (2 * r - 1), s5Coeff r a d (Nstar r d) k ≤
      4 * ((d : ℝ) * (Nstar r d : ℝ) ^ 2 * (alpha a r d) ^ (s5H r) +
        (Nstar r d : ℝ) ^ 3 * (alpha a r d) ^ (1 : ℝ)) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hpow : (alpha a r d) ^ k ≤ (alpha a r d) ^ (1 : ℝ) := by
      rw [Real.rpow_one]
      simpa only [pow_one] using pow_le_pow_of_le_one hα.le hα1 hk1
    calc
      s5Coeff r a d (Nstar r d) k =
          4 * ((d : ℝ) * (Nstar r d : ℝ) ^ 2 * (alpha a r d) ^ (s5H r) +
            (Nstar r d : ℝ) ^ 3 * (alpha a r d) ^ k) := by
        rw [s5Coeff, hH, Real.rpow_natCast]
      _ ≤ 4 * ((d : ℝ) * (Nstar r d : ℝ) ^ 2 * (alpha a r d) ^ (s5H r) +
          (Nstar r d : ℝ) ^ 3 * (alpha a r d) ^ (1 : ℝ)) := by
        have hmul : (Nstar r d : ℝ) ^ 3 * (alpha a r d) ^ k ≤
            (Nstar r d : ℝ) ^ 3 * (alpha a r d) ^ (1 : ℝ) :=
          mul_le_mul_of_nonneg_left hpow (pow_nonneg (Nat.cast_nonneg _) _)
        have hadd : (d : ℝ) * (Nstar r d : ℝ) ^ 2 * (alpha a r d) ^ (s5H r) +
            (Nstar r d : ℝ) ^ 3 * (alpha a r d) ^ k ≤
            (d : ℝ) * (Nstar r d : ℝ) ^ 2 * (alpha a r d) ^ (s5H r) +
              (Nstar r d : ℝ) ^ 3 * (alpha a r d) ^ (1 : ℝ) :=
          add_le_add_right hmul _
        exact mul_le_mul_of_nonneg_left hadd (by norm_num)
  calc
    (∑ k ∈ Icc 1 (2 * r - 1), s5Coeff r a d (Nstar r d) k) ≤
        ∑ k ∈ Icc 1 (2 * r - 1), 4 * ((d : ℝ) * (Nstar r d : ℝ) ^ 2 *
          (alpha a r d) ^ (s5H r) + (Nstar r d : ℝ) ^ 3 * (alpha a r d) ^ (1 : ℝ)) :=
      Finset.sum_le_sum hterm
    _ = s5A r a d := by
      have hcard : (Icc 1 (2 * r - 1)).card = 2 * r - 1 := by simp
      simp only [Finset.sum_const, hcard, nsmul_eq_mul]
      rw [s5A, hH]
      push_cast
      ring

lemma s5_sum_coeff_weight_le_B {r : ℕ} {a : ℝ} {d : ℕ}
    (hr : 2 ≤ r) (hα : 0 < alpha a r d) (hα1 : alpha a r d < 1)
    (hθ0 : 0 < s5Theta r a) (hθ1 : s5Theta r a < 1) :
    (∑ k ∈ Icc 1 (2 * r - 1), s5Coeff r a d (Nstar r d) k * (s5b r a d) ^ k) ≤
      s5B r a (s5Theta r a) d := by
  have hH := s5H_eq_natCast hr
  calc
    (∑ k ∈ Icc 1 (2 * r - 1), s5Coeff r a d (Nstar r d) k * (s5b r a d) ^ k) ≤
        ∑ k ∈ Icc 1 (2 * r - 1), 4 * ((d : ℝ) * (Nstar r d : ℝ) ^ 2 *
          (alpha a r d) ^ (s5Theta r a * s5H r) +
            (Nstar r d : ℝ) ^ 3 * (alpha a r d) ^ (s5Theta r a)) := by
      apply Finset.sum_le_sum
      intro k hk
      exact s5Coeff_weight_le hr hα hα1 hθ0 hθ1 hk
    _ = s5B r a (s5Theta r a) d := by
      have hcard : (Icc 1 (2 * r - 1)).card = 2 * r - 1 := by simp
      simp only [Finset.sum_const, hcard, nsmul_eq_mul]
      rw [s5B, hH]
      push_cast
      ring


lemma eventually_s5_iteration {r : ℕ} {a : ℝ} (hr : 2 ≤ r) (ha : 0 < a)
    (hac : a < criticalA r) :
    ∀ᶠ d : ℕ in atTop,
      0 < alpha a r d ∧ alpha a r d < rho a (s5Theta r a) r d ∧
      rho a (s5Theta r a) r d ≤ 1 / 2 ∧ 1 ≤ m d ∧
      (alpha a r d)⁻¹ = ((d : ℝ) / (a * Real.log d)) ^ (1 / (r : ℝ)) ∧
      (∀ G : ℕ → ℝ, (∀ N, 0 ≤ G N) → (∀ N, G N ≤ (rho a (s5Theta r a) r d / alpha a r d) ^ N) →
        (∀ N, 1 ≤ N → G N ≤ recRHS r d (alpha a r d) (rho a (s5Theta r a) r d) G N) →
        ∀ N, 1 ≤ N → N ≤ r * m d → G N ≤ 2) := by
  have hrR : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < (r : ℝ) := by linarith
  have hθ0 := s5Theta_pos hr hac
  have hθ1 := s5Theta_upper hr ha hac
  have hAevent := (tendsto_s5A hr ha).eventually_le_const (by norm_num : (0 : ℝ) < 1 / 3)
  have hCevent := (tendsto_s5Cpow hr ha hac).eventually_le_const
    (by norm_num : (1 : ℝ) < 6 / 5)
  have hTailEvent := (tendsto_s5Tail hr ha hac).eventually_le_const
    (by norm_num : (0 : ℝ) < 1 / 6)
  filter_upwards [eventually_s5_parameters hr ha hac, eventually_s5_sizes hr,
    hAevent, hCevent, hTailEvent, eventually_ge_atTop (3 : ℕ)] with d hparams hd hA hCpow hTail hd3
  rcases hparams with ⟨hα, hα1, hαρ, hρ, hρhalf⟩
  rcases hd with ⟨hm, hL, hLL, hML, hD, hN⟩
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hd1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (show 1 < d by omega)
  have hlog : 0 < Real.log (d : ℝ) := by linarith
  have hαinv : (alpha a r d)⁻¹ = ((d : ℝ) / (a * Real.log d)) ^ (1 / (r : ℝ)) :=
    alpha_inv_s5 ha hr0 hdR hlog
  refine ⟨hα, hαρ, hρhalf, hm, hαinv, ?_⟩
  have hρ1 : rho a (s5Theta r a) r d < 1 := by linarith
  have hCpos : 0 < s5C r a d := by
    rw [s5C]
    exact cStar_pos hρ1 _
  have hC1 : 1 ≤ s5C r a d := by
    rw [s5C]
    exact one_le_cStar hρ.le hρ1 _
  have hA0 : 0 ≤ s5A r a d := by
    rw [s5A]
    exact mul_nonneg (mul_nonneg (by norm_num) (s5H_pos hr).le) (add_nonneg
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _))
        (Real.rpow_nonneg hα.le _))
      (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg hα.le _)))
  have hB0 : 0 ≤ s5B r a (s5Theta r a) d := by
    rw [s5B]
    exact mul_nonneg (mul_nonneg (by norm_num) (s5H_pos hr).le) (add_nonneg
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _))
        (Real.rpow_nonneg hα.le _))
      (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg hα.le _)))
  have hbpos : 0 < s5b r a d := div_pos hρ hα
  have hb1 : 1 ≤ s5b r a d := by
    rw [s5b]
    exact (one_le_div hα).2 hαρ.le
  have hA1 : s5A r a d < 1 := by linarith
  intro G hG0 hGb hGrec N hN1 hNrm
  have hrec' : ∀ J, J ≤ Nstar r d → G J ≤ s5C r a d *
      (1 + ∑ k ∈ Icc 1 (2 * r - 1), s5Coeff r a d (Nstar r d) k * G (J + k)) := by
    intro J hJ
    by_cases hJ0 : J = 0
    · subst J
      have hsum0 : 0 ≤ ∑ k ∈ Icc 1 (2 * r - 1), s5Coeff r a d (Nstar r d) k * G k := by
        apply Finset.sum_nonneg
        intro k hk
        exact mul_nonneg (s5Coeff_nonneg ha) (hG0 _)
      have hzero : G 0 ≤ 1 := by simpa using hGb 0
      have hright : 1 ≤ s5C r a d *
          (1 + ∑ k ∈ Icc 1 (2 * r - 1), s5Coeff r a d (Nstar r d) k * G k) := by
        calc
          1 ≤ s5C r a d := hC1
          _ = s5C r a d * 1 := by ring
          _ ≤ s5C r a d *
              (1 + ∑ k ∈ Icc 1 (2 * r - 1), s5Coeff r a d (Nstar r d) k * G k) :=
            mul_le_mul_of_nonneg_left (by linarith) hCpos.le
      simpa only [zero_add] using hzero.trans hright
    · exact (hGrec J (Nat.pos_of_ne_zero hJ0)).trans (by
        simpa [s5C] using s5_recRHS_le hr ha hρ hρhalf hJ hG0)
  have hcoeffA : ∀ J, J ≤ Nstar r d →
      (∑ k ∈ Icc 1 (2 * r - 1), s5Coeff r a d (Nstar r d) k) ≤ s5A r a d :=
    fun J hJ => s5_sum_coeff_le_A hr hα hα1.le
  have hcoeffB : ∀ J, J ≤ Nstar r d →
      (∑ k ∈ Icc 1 (2 * r - 1), s5Coeff r a d (Nstar r d) k * (s5b r a d) ^ k) ≤
        s5B r a (s5Theta r a) d :=
    fun J hJ => s5_sum_coeff_weight_le_B hr hα hα1 hθ0 hθ1
  have hbase : ∀ J, J ≤ Nstar r d → G J ≤ (s5b r a d) ^ J := by
    intro J hJ
    simpa [s5b] using hGb J
  have hbound : G N ≤ (s5C r a d) ^ (D d) *
      (1 / (1 - s5A r a d) + (s5B r a (s5Theta r a) d) ^ (D d) * (s5b r a d) ^ N) := by
    apply PaperB.AllLinear.N3.iterate_recursion_endpoint
      (Nstar := Nstar r d) (h := 2 * r - 1) (rm := r * m d) (D := D d) (N := N)
      G (fun J k => s5Coeff r a d (Nstar r d) k) (s5C r a d) (s5A r a d)
      (s5B r a (s5Theta r a) d) (s5b r a d)
    · intro J k
      exact s5Coeff_nonneg ha
    · exact hCpos
    · exact hC1
    · exact hA1
    · exact hB0
    · exact hbpos
    · exact hrec'
    · exact hcoeffA
    · exact hcoeffB
    · exact hbase
    · exact le_rfl
    · exact hNrm
  have hbN : (s5b r a d) ^ N ≤ (s5b r a d) ^ (r * m d) := pow_le_pow_right₀ hb1 hNrm
  have htailN : (s5B r a (s5Theta r a) d) ^ (D d) * (s5b r a d) ^ N ≤
      (s5B r a (s5Theta r a) d) ^ (D d) * (s5b r a d) ^ (r * m d) :=
    mul_le_mul_of_nonneg_left hbN (pow_nonneg hB0 _)
  have hden : 0 < 1 - s5A r a d := by linarith
  have hinvA : 1 / (1 - s5A r a d) ≤ 3 / 2 := by
    rw [div_le_iff₀ hden]
    linarith
  calc
    G N ≤ (s5C r a d) ^ (D d) *
        (1 / (1 - s5A r a d) + (s5B r a (s5Theta r a) d) ^ (D d) * (s5b r a d) ^ N) := hbound
    _ ≤ (s5C r a d) ^ (D d) * (3 / 2 + 1 / 6) := by
      exact mul_le_mul_of_nonneg_left (add_le_add hinvA (htailN.trans hTail))
        (pow_nonneg hCpos.le _)
    _ ≤ (6 / 5) * (3 / 2 + 1 / 6) := by
      exact mul_le_mul_of_nonneg_right hCpow (by norm_num)
    _ = 2 := by norm_num

end PaperB.L20