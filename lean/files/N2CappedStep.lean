import N2CappedLocalCases

open Finset
open scoped BigOperators

namespace PaperB.LemmaT

noncomputable section

universe u

variable {V : Type u} [DecidableEq V]

/-- Internal penalty.  Charging all tracked current steps, rather than only
marked ones, is harmless: an unmarked step with `M>=1` has zero children, and
an unmarked step with `M=0` has zero penalty. -/
def stepPenalty (P : Process V) (W : Finset V) : List V → State V → ℕ
  | [], _ => 0
  | x :: xs, s => if x ∈ W then
      penalty (trackedActivated P W s x).card (if P.forcedOut s x then 1 else 0)
    else 0

/-- Additive charge at an external activated step, discounted by the current
internal penalty weight `(1-rho)^l`. -/
def stepU (P : Process V) (ρ : ℝ) (W K : Finset V) (N : ℕ) :
    List V → ℕ → State V → ℝ
  | [], _, _ => 0
  | x :: xs, l, s =>
      if x ∉ W ∧ 1 ≤ (trackedActivated P W s x).card then
        (1 - ρ) ^ l *
          ((penalty (trackedActivated P W s x).card
            (if P.forcedOut s x then 1 else 0) : ℕ) : ℝ) * P.q ρ s x *
          (1 / (1 - ρ) ^ N) * trackedProduct W K (x :: xs) s
      else 0

/-- The one-step interface required by the path recursion, now proved from
the exact capped local product bounds. -/
theorem one_step_recursion_capped (P : Process V) (ρ : ℝ)
    (W K : Finset V) (N : ℕ) (hN : W.card = N)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (xs : List V) (l : ℕ) (s : State V) (x : V)
    (hs : WeightBounded ρ s)
    (hxs : x ∈ W → x ∉ xs) (hxchosen : x ∈ W → x ∉ s.chosen)
    (hactmem : ∀ w ∈ W, P.activates s x w = true → w ∈ xs) :
    P.branchProb ρ s x false *
        (trackedProduct W K xs (P.step ρ s x false) *
          (1 - ρ) ^ (l + stepPenalty P W (x :: xs) s)) +
      P.branchProb ρ s x true *
        (trackedProduct W K xs (P.step ρ s x true) *
          (1 - ρ) ^ (l + stepPenalty P W (x :: xs) s)) ≤
      trackedProduct W K (x :: xs) s * (1 - ρ) ^ l +
        stepU P ρ W K N (x :: xs) l s := by
  classical
  have hb : 0 < 1 - ρ := by linarith
  have hbr : 1 - ρ ≤ 1 - P.q ρ s x := by
    have := P.q_le_rho ρ s x
    linarith
  have hpow : 0 ≤ (1 - ρ) ^ l := pow_nonneg hb.le l
  by_cases hxW : x ∈ W
  · have hU : stepU P ρ W K N (x :: xs) l s = 0 := by
      simp [stepU, hxW]
    rw [hU, add_zero]
    by_cases hxK : x ∈ K
    · have hxmark : x ∈ W → x ∈ K := fun _ => hxK
      by_cases hM : (trackedActivated P W s x).card = 0
      · simpa [stepPenalty, hxW] using
          (inactive_weighted_step_capped P ρ (1 - ρ) W K xs l s x hxmark hM)
      · have hMpos : 1 ≤ (trackedActivated P W s x).card := by omega
        simpa [stepPenalty, hxW] using
          (activated_weighted_step_capped P ρ (1 - ρ) W K xs l s x hxmark
            hactmem hMpos hb hbr hρ₀ hρ₁ hs)
    · simpa [stepPenalty, hxW] using
        (unmarked_weighted_step_capped P ρ (1 - ρ) W K xs l s x hxW hxK
          (hxs hxW) (hxchosen hxW) hactmem hb hρ₀ hρ₁ hs)
  · have hxmark : x ∈ W → x ∈ K := by intro h; contradiction
    have hMN : (trackedActivated P W s x).card ≤ N := by
      rw [← hN]
      exact Finset.card_le_card (Finset.filter_subset _ _)
    by_cases hM : (trackedActivated P W s x).card = 0
    · have hp : penalty 0 (if P.forcedOut s x then 1 else 0) = 0 := by
        by_cases hf : P.forcedOut s x = true <;> simp [hf, penalty]
      have hlocal := inactive_weighted_step_capped P ρ (1 - ρ) W K xs l s x hxmark hM
      rw [hM, hp] at hlocal
      simpa [stepPenalty, stepU, hxW, hM] using hlocal
    · have hMpos : 1 ≤ (trackedActivated P W s x).card := by omega
      have hlocal := activated_external_step_capped P ρ W K xs N s x hxmark
        hactmem hMpos hMN hρ₀ hρ₁ hs
      have hmul := mul_le_mul_of_nonneg_right hlocal hpow
      simp only [stepPenalty, hxW, ite_false, Nat.add_zero]
      simp only [stepU, hxW, true_and, hMpos, ite_true]
      calc
        P.branchProb ρ s x false *
            (trackedProduct W K xs (P.step ρ s x false) * (1 - ρ) ^ l) +
          P.branchProb ρ s x true *
            (trackedProduct W K xs (P.step ρ s x true) * (1 - ρ) ^ l) =
            (P.branchProb ρ s x false * trackedProduct W K xs (P.step ρ s x false) +
              P.branchProb ρ s x true * trackedProduct W K xs (P.step ρ s x true)) *
                (1 - ρ) ^ l := by ring
        _ ≤ (trackedProduct W K (x :: xs) s +
              ((penalty (trackedActivated P W s x).card
                (if P.forcedOut s x then 1 else 0) : ℕ) : ℝ) * P.q ρ s x *
              (1 / (1 - ρ) ^ N) * trackedProduct W K (x :: xs) s) *
                (1 - ρ) ^ l := hmul
        _ = trackedProduct W K (x :: xs) s * (1 - ρ) ^ l +
            (1 - ρ) ^ l *
              ((penalty (trackedActivated P W s x).card
                (if P.forcedOut s x then 1 else 0) : ℕ) : ℝ) * P.q ρ s x *
              (1 / (1 - ρ) ^ N) * trackedProduct W K (x :: xs) s := by ring

end

end PaperB.LemmaT
