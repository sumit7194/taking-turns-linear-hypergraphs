import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Interval
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open Finset
open scoped BigOperators

noncomputable section

namespace PaperB.AllLinear.N3

/-- The finite induction behind display (3) of Section 6.4.  Increments are
numbered `k = 1, ..., h`.  At stage `j`, the hypothesis `N + j*h ≤ Nstar`
leaves exactly enough room for all remaining recursion steps. -/
theorem iterate_recursion
    {Nstar h : ℕ} (F : ℕ → ℝ) (a : ℕ → ℕ → ℝ) (C A B b : ℝ)
    (ha : ∀ N k, 0 ≤ a N k)
    (hC : 0 < C) (hC1 : 1 ≤ C) (hA1 : A < 1) (hB : 0 ≤ B) (hb : 0 < b)
    (hrec : ∀ N, N ≤ Nstar →
      F N ≤ C * (1 + ∑ k ∈ Icc 1 h, a N k * F (N + k)))
    (hcoeffA : ∀ N, N ≤ Nstar → ∑ k ∈ Icc 1 h, a N k ≤ A)
    (hcoeffB : ∀ N, N ≤ Nstar → ∑ k ∈ Icc 1 h, a N k * b ^ k ≤ B)
    (hbase : ∀ N, N ≤ Nstar → F N ≤ b ^ N) :
    ∀ (j N : ℕ), N + j * h ≤ Nstar →
      F N ≤ C ^ j * (1 / (1 - A) + B ^ j * b ^ N) := by
  have hden : 0 < 1 - A := by linarith
  have hU : 0 ≤ 1 / (1 - A) := by positivity
  intro j
  induction j with
  | zero =>
      intro N hN
      have hNs : N ≤ Nstar := by simpa using hN
      calc
        F N ≤ b ^ N := hbase N hNs
        _ ≤ 1 / (1 - A) + b ^ N := by linarith
        _ = C ^ 0 * (1 / (1 - A) + B ^ 0 * b ^ N) := by simp
  | succ j ih =>
      intro N hNj
      have hNs : N ≤ Nstar := by omega
      have hchild : ∀ k ∈ Icc 1 h, N + k + j * h ≤ Nstar := by
        intro k hk
        have hk' := Finset.mem_Icc.mp hk
        have hNj' := hNj
        simp [Nat.add_mul] at hNj'
        omega
      have hstep : ∀ k ∈ Icc 1 h,
          a N k * F (N + k) ≤
            a N k * (C ^ j * (1 / (1 - A) + B ^ j * b ^ (N + k))) := by
        intro k hk
        exact mul_le_mul_of_nonneg_left (ih (N + k) (hchild k hk)) (ha N k)
      have hsum0 := Finset.sum_le_sum hstep
      have hsumid :
          (∑ k ∈ Icc 1 h,
              a N k * (C ^ j * (1 / (1 - A) + B ^ j * b ^ (N + k)))) =
            C ^ j * (1 / (1 - A)) * (∑ k ∈ Icc 1 h, a N k) +
              C ^ j * B ^ j * b ^ N * (∑ k ∈ Icc 1 h, a N k * b ^ k) := by
        calc
          (∑ k ∈ Icc 1 h,
              a N k * (C ^ j * (1 / (1 - A) + B ^ j * b ^ (N + k)))) =
              ∑ k ∈ Icc 1 h,
                (C ^ j * (1 / (1 - A)) * a N k +
                  C ^ j * B ^ j * b ^ N * (a N k * b ^ k)) := by
            apply Finset.sum_congr rfl
            intro k hk
            rw [pow_add]
            ring
          _ = C ^ j * (1 / (1 - A)) * (∑ k ∈ Icc 1 h, a N k) +
                C ^ j * B ^ j * b ^ N * (∑ k ∈ Icc 1 h, a N k * b ^ k) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      rw [hsumid] at hsum0
      have hcoef0 : (1 / (1 - A)) * (∑ k ∈ Icc 1 h, a N k) ≤
          (1 / (1 - A)) * A :=
        mul_le_mul_of_nonneg_left (hcoeffA N hNs) hU
      have hcoef1 : C ^ j * B ^ j * b ^ N * (∑ k ∈ Icc 1 h, a N k * b ^ k) ≤
          C ^ j * B ^ j * b ^ N * B := by
        apply mul_le_mul_of_nonneg_left (hcoeffB N hNs)
        positivity
      have hsum : (∑ k ∈ Icc 1 h, a N k * F (N + k)) ≤
          C ^ j * ((1 / (1 - A)) * A + B ^ j * b ^ N * B) := by
        calc
          (∑ k ∈ Icc 1 h, a N k * F (N + k)) ≤
              C ^ j * (1 / (1 - A)) * (∑ k ∈ Icc 1 h, a N k) +
                C ^ j * B ^ j * b ^ N * (∑ k ∈ Icc 1 h, a N k * b ^ k) := hsum0
          _ ≤ C ^ j * (1 / (1 - A)) * A + C ^ j * B ^ j * b ^ N * B := by
            exact add_le_add
              (by
                simpa [mul_assoc] using
                  mul_le_mul_of_nonneg_left hcoef0 (pow_pos hC _).le)
              hcoef1
          _ = C ^ j * ((1 / (1 - A)) * A + B ^ j * b ^ N * B) := by ring
      have hCj1 : 1 ≤ C ^ j := one_le_pow₀ hC1
      have hCpow : C ≤ C ^ (j + 1) := by
        rw [pow_succ]
        simpa using mul_le_mul_of_nonneg_right hCj1 hC.le
      have hUA : 1 + (1 / (1 - A)) * A = 1 / (1 - A) := by
        field_simp [ne_of_gt hden]
        <;> ring
      calc
        F N ≤ C * (1 + ∑ k ∈ Icc 1 h, a N k * F (N + k)) := hrec N hNs
        _ ≤ C * (1 + C ^ j * ((1 / (1 - A)) * A + B ^ j * b ^ N * B)) := by
          exact mul_le_mul_of_nonneg_left (add_le_add (le_refl 1) hsum) hC.le
        _ = C + C ^ (j + 1) * ((1 / (1 - A)) * A + B ^ j * b ^ N * B) := by
          rw [pow_succ]
          ring
        _ ≤ C ^ (j + 1) + C ^ (j + 1) * ((1 / (1 - A)) * A + B ^ j * b ^ N * B) := by
          exact add_le_add hCpow (le_refl _)
        _ = C ^ (j + 1) * (1 + (1 / (1 - A)) * A + B ^ j * b ^ N * B) := by ring
        _ = C ^ (j + 1) * (1 / (1 - A) + B ^ (j + 1) * b ^ N) := by
          rw [hUA, pow_succ B j]
          ring

/-- The endpoint used in (3): after `D` iterations, every `N ≤ rm` is in the
valid index range whenever `rm + D*h ≤ Nstar`. -/
theorem iterate_recursion_endpoint
    {Nstar h rm D N : ℕ} (F : ℕ → ℝ) (a : ℕ → ℕ → ℝ) (C A B b : ℝ)
    (ha : ∀ N k, 0 ≤ a N k)
    (hC : 0 < C) (hC1 : 1 ≤ C) (hA1 : A < 1) (hB : 0 ≤ B) (hb : 0 < b)
    (hrec : ∀ N, N ≤ Nstar →
      F N ≤ C * (1 + ∑ k ∈ Icc 1 h, a N k * F (N + k)))
    (hcoeffA : ∀ N, N ≤ Nstar → ∑ k ∈ Icc 1 h, a N k ≤ A)
    (hcoeffB : ∀ N, N ≤ Nstar → ∑ k ∈ Icc 1 h, a N k * b ^ k ≤ B)
    (hbase : ∀ N, N ≤ Nstar → F N ≤ b ^ N)
    (hrange : rm + D * h ≤ Nstar) (hN : N ≤ rm) :
    F N ≤ C ^ D * (1 / (1 - A) + B ^ D * b ^ N) := by
  apply iterate_recursion F a C A B b ha hC hC1 hA1 hB hb
    hrec hcoeffA hcoeffB hbase D N
  omega

end PaperB.AllLinear.N3
