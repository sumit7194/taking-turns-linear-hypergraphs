import L20Defs
import PathTools

/-!
# S7: Markov's inequality (2)

This file proves `S7_markov` of `Skeleton.lean` from the pointwise inequality
`α * (1 - y^m / log(ρ/α)^m) ≤ exp(-y) * min ρ (α * exp y)` for `y ≥ 0`
and monotonicity of `Process.expectation` on weight-bounded states.
-/

open Finset
open scoped BigOperators

noncomputable section
namespace PaperB.L20

open PaperB.LemmaT

/-! ## The pointwise Markov inequality -/

lemma S7_cappedContribution_nonneg {α ρ y : ℝ} (hα : 0 ≤ α) (hρ : 0 ≤ ρ) :
    0 ≤ Real.exp (-y) * min ρ (α * Real.exp y) :=
  mul_nonneg (Real.exp_pos _).le
    (le_min hρ (mul_nonneg hα (Real.exp_pos y).le))

lemma S7_cappedContribution_ge_markov (m : ℕ) {α ρ y : ℝ}
    (hα : 0 < α) (hαρ : α < ρ) (hy : 0 ≤ y) :
    α * (1 - y ^ m / (Real.log (ρ / α)) ^ m) ≤
      Real.exp (-y) * min ρ (α * Real.exp y) := by
  have hρ : 0 < ρ := hα.trans hαρ
  have hL : 0 < Real.log (ρ / α) := Real.log_pos ((one_lt_div hα).mpr hαρ)
  by_cases hyL : y ≤ Real.log (ρ / α)
  · have hexp : Real.exp y ≤ ρ / α := by
      calc
        Real.exp y ≤ Real.exp (Real.log (ρ / α)) := Real.exp_le_exp.mpr hyL
        _ = ρ / α := Real.exp_log (div_pos hρ hα)
    have hmin : min ρ (α * Real.exp y) = α * Real.exp y := by
      apply min_eq_right
      calc
        α * Real.exp y ≤ α * (ρ / α) := (mul_le_mul_iff_of_pos_left hα).mpr hexp
        _ = ρ := by field_simp
    rw [hmin]
    have hmul : Real.exp (-y) * (α * Real.exp y) = α := by
      calc
        Real.exp (-y) * (α * Real.exp y) = α * (Real.exp (-y) * Real.exp y) := by ring
        _ = α * Real.exp (-y + y) := by rw [Real.exp_add]
        _ = α := by simp
    rw [hmul]
    have hfrac : 0 ≤ y ^ m / (Real.log (ρ / α)) ^ m :=
      div_nonneg (pow_nonneg hy m) (pow_nonneg hL.le m)
    nlinarith
  · have hLy : Real.log (ρ / α) ≤ y := (lt_of_not_ge hyL).le
    have hpow : (Real.log (ρ / α)) ^ m ≤ y ^ m :=
      pow_le_pow_left₀ hL.le hLy m
    have hfrac : 1 ≤ y ^ m / (Real.log (ρ / α)) ^ m := by
      rw [le_div_iff₀ (pow_pos hL m)]
      simpa using hpow
    have hleft : α * (1 - y ^ m / (Real.log (ρ / α)) ^ m) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hα.le (sub_nonpos.mpr hfrac)
    exact hleft.trans (S7_cappedContribution_nonneg hα.le hρ.le)

/-! ## Nonnegativity of `Y` on weight-bounded states -/

lemma S7_X_nonneg (σ : Equiv.Perm (Fin n)) (ρ : ℝ) (s : State (Fin n)) (S : Finset (Fin n))
    (hρ0 : 0 ≤ ρ) (hw : ∀ u, 0 ≤ s.weight u) :
    0 ≤ X σ ρ s S := by
  unfold X
  exact Finset.sum_nonneg fun z _ => le_min (hw z) hρ0

lemma S7_X_le_rho (σ : Equiv.Perm (Fin n)) (ρ : ℝ) (s : State (Fin n)) (S : Finset (Fin n))
    (hρ0 : 0 ≤ ρ) :
    X σ ρ s S ≤ ρ := by
  unfold X
  set filt := S.filter (fun z => (∀ y ∈ S, σ y ≤ σ z) ∧ S.erase z ⊆ s.chosen) with hfilt
  have hcard : filt.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro z1 hz1 z2 hz2
    rw [hfilt, Finset.mem_filter] at hz1 hz2
    exact σ.injective (le_antisymm (hz2.2.1 z1 hz1.1) (hz1.2.1 z2 hz2.1))
  calc
    ∑ z ∈ filt, min (s.weight z) ρ ≤ ∑ _z ∈ filt, ρ :=
      Finset.sum_le_sum fun z _ => min_le_right _ _
    _ = (filt.card : ℝ) * ρ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 1 * ρ := by
      apply mul_le_mul_of_nonneg_right _ hρ0
      exact_mod_cast hcard
    _ = ρ := one_mul ρ

lemma S7_Y_nonneg (E : Finset (Finset (Fin n))) (σ : Equiv.Perm (Fin n)) (v : Fin n) (ρ : ℝ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (s : State (Fin n)) (hs : WeightBounded ρ s) :
    0 ≤ Y E σ v ρ s := by
  unfold Y
  apply Finset.sum_nonneg
  intro S _
  have hX0 : 0 ≤ X σ ρ s S := S7_X_nonneg σ ρ s S hρ0 fun u => (hs u).1
  have hX1 : X σ ρ s S ≤ ρ := S7_X_le_rho σ ρ s S hρ0
  have hpos : 0 < 1 - X σ ρ s S := by linarith
  have hle1 : 1 - X σ ρ s S ≤ 1 := by linarith
  have hlog : Real.log (1 - X σ ρ s S) ≤ 0 := Real.log_nonpos hpos.le hle1
  linarith

/-! ## `S7_markov` -/

theorem S7_markov_proof (E : Finset (Finset (Fin n))) (σ : Equiv.Perm (Fin n)) (α ρ : ℝ)
    (hα : 0 < α) (hαρ : α < ρ) (hρ : ρ < 1) (v : Fin n) (m : ℕ) (hm : 1 ≤ m) :
    α * (1 - (proc E σ v true).expectation ρ (fun s => Y E σ v ρ s ^ m) (before σ v) (initial α) /
        Real.log (ρ / α) ^ m) ≤
      (proc E σ v true).expectation ρ
        (fun s => Real.exp (-Y E σ v ρ s) * min ρ (α * Real.exp (Y E σ v ρ s)))
        (before σ v) (initial α) := by
  have hm0 : 0 < m := lt_of_lt_of_le Nat.zero_lt_one hm
  set P := proc E σ v true with hP
  set L := Real.log (ρ / α) with hLdef
  have hρ0 : 0 ≤ ρ := le_trans hα.le hαρ.le
  have hL : 0 < L := by
    rw [hLdef]
    exact Real.log_pos ((one_lt_div hα).mpr hαρ)
  have hlin : P.expectation ρ (fun s => α * (1 - Y E σ v ρ s ^ m / L ^ m))
      (before σ v) (initial α)
      = α * (1 - P.expectation ρ (fun s => Y E σ v ρ s ^ m) (before σ v) (initial α) / L ^ m) := by
    have hfun : (fun s : State (Fin n) => α * (1 - Y E σ v ρ s ^ m / L ^ m))
        = fun s => α * 1 + (-(α / L ^ m)) * (Y E σ v ρ s ^ m) := by
      funext s
      ring
    rw [hfun]
    rw [Process.expectation_add P ρ (fun _ : State (Fin n) => α * 1)
      (fun s => (-(α / L ^ m)) * (Y E σ v ρ s ^ m)) (before σ v) (initial α)]
    rw [Process.expectation_const_mul, Process.expectation_const_mul, Process.expectation_const]
    ring
  have hmono : P.expectation ρ (fun s => α * (1 - Y E σ v ρ s ^ m / L ^ m))
      (before σ v) (initial α) ≤
      P.expectation ρ
        (fun s => Real.exp (-Y E σ v ρ s) * min ρ (α * Real.exp (Y E σ v ρ s)))
        (before σ v) (initial α) := by
    apply (Process.expectation_mono_inv P ρ
      (fun s => α * (1 - Y E σ v ρ s ^ m / L ^ m))
      (fun s => Real.exp (-Y E σ v ρ s) * min ρ (α * Real.exp (Y E σ v ρ s)))
      (fun _ s => WeightBounded ρ s) hρ0 hρ
      (fun _ _ hs => hs)
      (fun x xs s bit hs => P.step_weightBounded ρ s x bit hs hρ0 hρ)
      (fun s hs => ?_))
    · exact initial_weightBounded hα.le hαρ.le
    have hY0 : 0 ≤ Y E σ v ρ s := S7_Y_nonneg E σ v ρ hρ0 hρ s hs
    simpa [hLdef] using S7_cappedContribution_ge_markov (α := α) (ρ := ρ) m hα hαρ hY0
  calc
    α * (1 - P.expectation ρ (fun s => Y E σ v ρ s ^ m) (before σ v) (initial α) / L ^ m)
        = P.expectation ρ (fun s => α * (1 - Y E σ v ρ s ^ m / L ^ m))
            (before σ v) (initial α) := hlin.symm
    _ ≤ P.expectation ρ
          (fun s => Real.exp (-Y E σ v ρ s) * min ρ (α * Real.exp (Y E σ v ρ s)))
          (before σ v) (initial α) := hmono

end PaperB.L20
