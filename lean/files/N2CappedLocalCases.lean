import N2CappedLocalCore

open Finset
open scoped BigOperators

namespace PaperB.LemmaT

noncomputable section

universe u

variable {V : Type u} [DecidableEq V]

/-- A nonactivated factor different from the current vertex is unchanged. -/
lemma trackedFactor_step_of_not_activated_capped (P : Process V) (ρ : ℝ)
    (K : Finset V) (xs : List V) (s : State V) (x w : V) (bit : Bool)
    (hwx : w ≠ x) (hact : P.activates s x w = false) :
    trackedFactor K xs (P.step ρ s x bit) w =
      trackedFactor K (x :: xs) s w := by
  cases bit <;> simp [trackedFactor, Process.step, hwx, hact]

/-- With no tracked activation, an outside or marked current vertex leaves
the capped product unchanged on both branches. -/
theorem trackedProduct_step_no_activation_capped (P : Process V) (ρ : ℝ)
    (W K : Finset V) (xs : List V) (s : State V) (x : V) (bit : Bool)
    (hxmark : x ∈ W → x ∈ K)
    (hnone : ∀ w ∈ W, P.activates s x w = false) :
    trackedProduct W K xs (P.step ρ s x bit) =
      trackedProduct W K (x :: xs) s := by
  classical
  apply Finset.prod_congr rfl
  intro w hw
  have hact := hnone w hw
  by_cases hwx : w = x
  · subst w
    have hxK := hxmark hw
    cases bit <;> simp [trackedFactor, Process.step, hact, hxK]
  · exact trackedFactor_step_of_not_activated_capped P ρ K xs s x w bit hwx hact

/-- At an unmarked tracked current vertex the false child is zero. -/
theorem trackedProduct_step_false_unmarked_capped (P : Process V) (ρ : ℝ)
    (W K : Finset V) (xs : List V) (s : State V) (x : V)
    (hxW : x ∈ W) (hxK : x ∉ K) (hxs : x ∉ xs) (hxchosen : x ∉ s.chosen) :
    trackedProduct W K xs (P.step ρ s x false) = 0 := by
  classical
  rw [trackedProduct]
  apply Finset.prod_eq_zero hxW
  simp [trackedFactor, Process.step, hxK, hxs, hxchosen]

/-- Factor out the currently treated tracked vertex when no other tracked
vertex is activated. -/
theorem trackedProduct_step_eq_factor_capped (P : Process V) (ρ : ℝ)
    (W K : Finset V) (xs : List V) (s : State V) (x : V) (bit : Bool)
    (hxW : x ∈ W)
    (hother : ∀ w ∈ W, w ≠ x → P.activates s x w = false) :
    trackedProduct W K xs (P.step ρ s x bit) =
      trackedFactor K xs (P.step ρ s x bit) x *
        ∏ w ∈ W.erase x, trackedFactor K (x :: xs) s w := by
  classical
  rw [trackedProduct, ← Finset.mul_prod_erase W
    (fun w => trackedFactor K xs (P.step ρ s x bit) w) hxW]
  congr 1
  apply Finset.prod_congr rfl
  intro w hw
  have hwx : w ≠ x := (Finset.mem_erase.mp hw).1
  exact trackedFactor_step_of_not_activated_capped P ρ K xs s x w bit hwx
    (hother w (Finset.mem_of_mem_erase hw) hwx)

lemma trackedProduct_current_eq_weight_mul_capped (W K : Finset V)
    (xs : List V) (s : State V) (x : V) (hxW : x ∈ W) :
    trackedProduct W K (x :: xs) s = s.weight x *
      ∏ w ∈ W.erase x, trackedFactor K (x :: xs) s w := by
  classical
  rw [trackedProduct, ← Finset.mul_prod_erase W
    (fun w => trackedFactor K (x :: xs) s w) hxW]
  simp [trackedFactor]

lemma trackedProduct_step_true_unmarked_capped (P : Process V) (ρ : ℝ)
    (W K : Finset V) (xs : List V) (s : State V) (x : V)
    (hxW : x ∈ W) (hxK : x ∉ K) (hxs : x ∉ xs)
    (hother : ∀ w ∈ W, w ≠ x → P.activates s x w = false) :
    trackedProduct W K xs (P.step ρ s x true) =
      ∏ w ∈ W.erase x, trackedFactor K (x :: xs) s w := by
  rw [trackedProduct_step_eq_factor_capped P ρ W K xs s x true hxW hother]
  simp [trackedFactor, Process.step, hxK, hxs]

/-- Inactive discounted step for the capped source process. -/
theorem inactive_weighted_step_capped (P : Process V) (ρ b : ℝ)
    (W K : Finset V) (xs : List V) (l : ℕ) (s : State V) (x : V)
    (hxmark : x ∈ W → x ∈ K)
    (hM : (trackedActivated P W s x).card = 0) :
    P.branchProb ρ s x false *
        (trackedProduct W K xs (P.step ρ s x false) *
          b ^ (l + penalty (trackedActivated P W s x).card
            (if P.forcedOut s x then 1 else 0))) +
      P.branchProb ρ s x true *
        (trackedProduct W K xs (P.step ρ s x true) *
          b ^ (l + penalty (trackedActivated P W s x).card
            (if P.forcedOut s x then 1 else 0))) ≤
      trackedProduct W K (x :: xs) s * b ^ l := by
  classical
  have hempty : trackedActivated P W s x = ∅ := Finset.card_eq_zero.mp hM
  have hnone : ∀ w ∈ W, P.activates s x w = false := by
    intro w hw
    cases h : P.activates s x w with
    | false => rfl
    | true =>
        have hmem : w ∈ trackedActivated P W s x := Finset.mem_filter.mpr ⟨hw, h⟩
        rw [hempty] at hmem
        contradiction
  rw [trackedProduct_step_no_activation_capped P ρ W K xs s x false hxmark hnone,
    trackedProduct_step_no_activation_capped P ρ W K xs s x true hxmark hnone]
  have hsum := P.branchProb_false_add_true ρ s x
  have hp : penalty (trackedActivated P W s x).card
      (if P.forcedOut s x then 1 else 0) = 0 := by
    rw [hM]
    by_cases hf : P.forcedOut s x = true <;> simp [hf, penalty]
  rw [hp, Nat.add_zero]
  calc
    P.branchProb ρ s x false * (trackedProduct W K (x :: xs) s * b ^ l) +
        P.branchProb ρ s x true * (trackedProduct W K (x :: xs) s * b ^ l) =
        (P.branchProb ρ s x false + P.branchProb ρ s x true) *
          (trackedProduct W K (x :: xs) s * b ^ l) := by ring
    _ = trackedProduct W K (x :: xs) s * b ^ l := by rw [hsum, one_mul]
    _ ≤ trackedProduct W K (x :: xs) s * b ^ l := le_rfl

/-- Unmarked tracked current step, including the forced-out `M=0` case. -/
theorem unmarked_weighted_step_capped (P : Process V) (ρ b : ℝ)
    (W K : Finset V) (xs : List V) (l : ℕ) (s : State V) (x : V)
    (hxW : x ∈ W) (hxK : x ∉ K) (hxs : x ∉ xs) (hxchosen : x ∉ s.chosen)
    (hactmem : ∀ w ∈ W, P.activates s x w = true → w ∈ xs)
    (hb : 0 < b) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hs : WeightBounded ρ s) :
    P.branchProb ρ s x false *
        (trackedProduct W K xs (P.step ρ s x false) *
          b ^ (l + penalty (trackedActivated P W s x).card
            (if P.forcedOut s x then 1 else 0))) +
      P.branchProb ρ s x true *
        (trackedProduct W K xs (P.step ρ s x true) *
          b ^ (l + penalty (trackedActivated P W s x).card
            (if P.forcedOut s x then 1 else 0))) ≤
      trackedProduct W K (x :: xs) s * b ^ l := by
  classical
  have hZ : 0 ≤ trackedProduct W K (x :: xs) s :=
    trackedProduct_nonneg W K (x :: xs) s (fun w => (hs w).1)
  rw [trackedProduct_step_false_unmarked_capped P ρ W K xs s x hxW hxK hxs hxchosen]
  by_cases hM : (trackedActivated P W s x).card = 0
  · have hempty : trackedActivated P W s x = ∅ := Finset.card_eq_zero.mp hM
    have hnone : ∀ w ∈ W, P.activates s x w = false := by
      intro w hw
      cases h : P.activates s x w with
      | false => rfl
      | true =>
          have hmem : w ∈ trackedActivated P W s x := Finset.mem_filter.mpr ⟨hw, h⟩
          rw [hempty] at hmem
          contradiction
    have hother : ∀ w ∈ W, w ≠ x → P.activates s x w = false := by
      intro w hw hwx
      exact hnone w hw
    rw [trackedProduct_step_true_unmarked_capped P ρ W K xs s x hxW hxK hxs hother,
      trackedProduct_current_eq_weight_mul_capped W K xs s x hxW]
    have hR : 0 ≤ ∏ w ∈ W.erase x, trackedFactor K (x :: xs) s w := by
      exact trackedProduct_nonneg (W.erase x) K (x :: xs) s (fun w => (hs w).1)
    have hpow : 0 ≤ b ^ l := pow_nonneg hb.le l
    by_cases hf : P.forcedOut s x = true
    · simp [Process.branchProb, hf, choiceProb]
      exact mul_nonneg (mul_nonneg (hs x).1 hR) hpow
    · have hf' : P.forcedOut s x = false := by
        cases h : P.forcedOut s x <;> simp_all
      simp only [hM, penalty_zero, Nat.zero_sub, Nat.add_zero]
      simp [Process.branchProb, hf', choiceProb]
      have hq : P.q ρ s x ≤ s.weight x := min_le_left _ _
      have hmul : P.q ρ s x * (∏ w ∈ W.erase x, trackedFactor K (x :: xs) s w) ≤
          s.weight x * (∏ w ∈ W.erase x, trackedFactor K (x :: xs) s w) :=
        mul_le_mul_of_nonneg_right hq hR
      have hmul' := mul_le_mul_of_nonneg_right hmul hpow
      calc
        P.q ρ s x * ((∏ w ∈ W.erase x, trackedFactor K (x :: xs) s w) * b ^ l) =
            (P.q ρ s x * (∏ w ∈ W.erase x, trackedFactor K (x :: xs) s w)) * b ^ l := by ring
        _ ≤ (s.weight x * (∏ w ∈ W.erase x, trackedFactor K (x :: xs) s w)) * b ^ l := hmul'
  · obtain ⟨w, hw⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hM)
    have hwW := (Finset.mem_filter.mp hw).1
    have hact := (Finset.mem_filter.mp hw).2
    rw [trackedProduct_step_true_capped P ρ W K xs s x w hwW hact hactmem hρ₀]
    simp only [zero_mul, mul_zero, add_zero]
    exact mul_nonneg hZ (pow_nonneg hb.le l)

end

end PaperB.LemmaT
