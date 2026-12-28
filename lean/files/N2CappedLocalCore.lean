import N2CappedCharge
import N2Recursion

open Finset
open scoped BigOperators

namespace PaperB.LemmaT

noncomputable section

universe u

variable {V : Type u} [DecidableEq V]

/-- Tracked vertices activated at the current step. -/
def trackedActivated (P : Process V) (W : Finset V) (s : State V) (x : V) : Finset V :=
  W.filter fun w => P.activates s x w = true

lemma trackedFactor_nonneg (K : Finset V) (order : List V) (s : State V) (u : V)
    (hs : 0 ≤ s.weight u) : 0 ≤ trackedFactor K order s u := by
  unfold trackedFactor
  split_ifs <;> simp_all

/-- Capped false-branch product bound.  The cap only strengthens the old
uncapped identity: `min rho (a/(1-q)) <= a/(1-q)`. -/
theorem trackedProduct_step_false_capped (P : Process V) (ρ : ℝ)
    (W K : Finset V) (xs : List V) (s : State V) (x : V)
    (hxmark : x ∈ W → x ∈ K)
    (hactmem : ∀ w ∈ W, P.activates s x w = true → w ∈ xs)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hs : WeightBounded ρ s) :
    trackedProduct W K xs (P.step ρ s x false) ≤
      trackedProduct W K (x :: xs) s /
        (1 - P.q ρ s x) ^ (trackedActivated P W s x).card := by
  classical
  have hs' : WeightBounded ρ (P.step ρ s x false) :=
    P.step_weightBounded ρ s x false hs hρ₀ hρ₁
  have hfactor : ∀ w ∈ W,
      trackedFactor K xs (P.step ρ s x false) w ≤
        trackedFactor K (x :: xs) s w /
          (if P.activates s x w = true then 1 - P.q ρ s x else 1) := by
    intro w hw
    by_cases hact : P.activates s x w = true
    · have hwxs := hactmem w hw hact
      have hwx : w ≠ x := by
        intro h
        subst w
        rw [P.activates_self s x] at hact
        contradiction
      simp only [hact, ite_true]
      simp [trackedFactor, Process.step, hact, hwx, hwxs]
    · have hact' : P.activates s x w = false := by
        cases h : P.activates s x w <;> simp_all
      simp only [hact, ite_false, div_one]
      by_cases hwx : w = x
      · subst w
        have hxK := hxmark hw
        simp [trackedFactor, Process.step, hact, hxK]
      · simp [trackedFactor, Process.step, hact, hwx]
  calc
    trackedProduct W K xs (P.step ρ s x false) ≤
        ∏ w ∈ W, (trackedFactor K (x :: xs) s w /
          (if P.activates s x w = true then 1 - P.q ρ s x else 1)) := by
      apply Finset.prod_le_prod₀
      · intro w hw
        exact trackedFactor_nonneg K xs (P.step ρ s x false) w (hs' w).1
      · exact hfactor
    _ = (∏ w ∈ W, trackedFactor K (x :: xs) s w) /
        ∏ w ∈ W, (if P.activates s x w = true then 1 - P.q ρ s x else 1) := by
      rw [Finset.prod_div_distrib]
    _ = trackedProduct W K (x :: xs) s /
        (1 - P.q ρ s x) ^ (trackedActivated P W s x).card := by
      rw [Finset.prod_ite]
      simp [trackedActivated, trackedProduct]

/-- The selected child vanishes after any tracked activation. -/
theorem trackedProduct_step_true_capped (P : Process V) (ρ : ℝ)
    (W K : Finset V) (xs : List V) (s : State V) (x w : V)
    (hwW : w ∈ W) (hact : P.activates s x w = true)
    (hactmem : ∀ u ∈ W, P.activates s x u = true → u ∈ xs)
    (hρ₀ : 0 ≤ ρ) : trackedProduct W K xs (P.step ρ s x true) = 0 := by
  classical
  have hwxs := hactmem w hwW hact
  have hwx : w ≠ x := by
    intro h
    subst w
    rw [P.activates_self s x] at hact
    contradiction
  rw [trackedProduct]
  apply Finset.prod_eq_zero hwW
  simp [trackedFactor, Process.step, hact, hwxs, hwx, hρ₀]

/-- Conditional expectation after an activated outside or marked step for the
exact capped process. -/
theorem activated_expectation_reciprocal_capped (P : Process V) (ρ : ℝ)
    (W K : Finset V) (xs : List V) (s : State V) (x : V)
    (hxmark : x ∈ W → x ∈ K)
    (hactmem : ∀ w ∈ W, P.activates s x w = true → w ∈ xs)
    (hM : 1 ≤ (trackedActivated P W s x).card)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hs : WeightBounded ρ s) :
    P.branchProb ρ s x false * trackedProduct W K xs (P.step ρ s x false) +
      P.branchProb ρ s x true * trackedProduct W K xs (P.step ρ s x true) ≤
      trackedProduct W K (x :: xs) s /
        (1 - P.q ρ s x) ^ (penalty (trackedActivated P W s x).card
          (if P.forcedOut s x then 1 else 0)) := by
  classical
  have hZ : 0 ≤ trackedProduct W K (x :: xs) s :=
    trackedProduct_nonneg W K (x :: xs) s (fun w => (hs w).1)
  have hq : P.q ρ s x < 1 := P.q_lt_one ρ s x hρ₁
  have hA : 0 < 1 - P.q ρ s x := by linarith
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega :
    0 < (trackedActivated P W s x).card)
  have hwW := (Finset.mem_filter.mp hw).1
  have hact := (Finset.mem_filter.mp hw).2
  have hfalse := trackedProduct_step_false_capped P ρ W K xs s x
    hxmark hactmem hρ₀ hρ₁ hs
  have htrue := trackedProduct_step_true_capped P ρ W K xs s x w
    hwW hact hactmem hρ₀
  have hpf : 0 ≤ P.branchProb ρ s x false :=
    P.branchProb_nonneg ρ s x false hs hρ₀ hρ₁
  rw [htrue]
  simp only [mul_zero, add_zero]
  calc
    P.branchProb ρ s x false * trackedProduct W K xs (P.step ρ s x false) ≤
        P.branchProb ρ s x false *
          (trackedProduct W K (x :: xs) s /
            (1 - P.q ρ s x) ^ (trackedActivated P W s x).card) :=
      mul_le_mul_of_nonneg_left hfalse hpf
    _ ≤ trackedProduct W K (x :: xs) s /
        (1 - P.q ρ s x) ^ (penalty (trackedActivated P W s x).card
          (if P.forcedOut s x then 1 else 0)) := by
      by_cases hf : P.forcedOut s x = true
      · simp [Process.branchProb, hf, choiceProb, penalty]
      · have hf' : P.forcedOut s x = false := by
          cases h : P.forcedOut s x <;> simp_all
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega :
          (trackedActivated P W s x).card ≠ 0)
        rw [hk]
        simp only [hf', ite_false, penalty_zero, Nat.add_sub_cancel]
        simp only [Process.branchProb, hf', choiceProb, Bool.false_eq_true,
          ↓reduceIte]
        exact PaperB.case_two_expectation (1 - P.q ρ s x) (1 - P.q ρ s x)
          (trackedProduct W K (x :: xs) s) k hA le_rfl hZ

/-- Additive external-step bound for the exact capped process. -/
theorem activated_external_step_capped (P : Process V) (ρ : ℝ)
    (W K : Finset V) (xs : List V) (N : ℕ) (s : State V) (x : V)
    (hxmark : x ∈ W → x ∈ K)
    (hactmem : ∀ w ∈ W, P.activates s x w = true → w ∈ xs)
    (hM : 1 ≤ (trackedActivated P W s x).card)
    (hMN : (trackedActivated P W s x).card ≤ N)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hs : WeightBounded ρ s) :
    P.branchProb ρ s x false * trackedProduct W K xs (P.step ρ s x false) +
      P.branchProb ρ s x true * trackedProduct W K xs (P.step ρ s x true) ≤
      trackedProduct W K (x :: xs) s +
        ((penalty (trackedActivated P W s x).card
          (if P.forcedOut s x then 1 else 0) : ℕ) : ℝ) * P.q ρ s x *
          (1 / (1 - ρ) ^ N) * trackedProduct W K (x :: xs) s := by
  classical
  have hrec := activated_expectation_reciprocal_capped P ρ W K xs s x
    hxmark hactmem hM hρ₀ hρ₁ hs
  have hZ : 0 ≤ trackedProduct W K (x :: xs) s :=
    trackedProduct_nonneg W K (x :: xs) s (fun w => (hs w).1)
  have hq₀ : 0 ≤ P.q ρ s x := P.q_nonneg ρ s x (hs x).1 hρ₀
  have hqρ : P.q ρ s x ≤ ρ := P.q_le_rho ρ s x
  have hJN : penalty (trackedActivated P W s x).card
      (if P.forcedOut s x then 1 else 0) ≤ N := by
    by_cases hf : P.forcedOut s x = true <;> simp [hf, penalty] <;> omega
  exact hrec.trans (PaperB.external_step_increase (P.q ρ s x) ρ
    (trackedProduct W K (x :: xs) s)
    (penalty (trackedActivated P W s x).card
      (if P.forcedOut s x then 1 else 0)) N hq₀ hqρ hρ₁ hZ hJN)

/-- Internal discounted activated step for the exact capped process. -/
theorem activated_weighted_step_capped (P : Process V) (ρ b : ℝ)
    (W K : Finset V) (xs : List V) (l : ℕ) (s : State V) (x : V)
    (hxmark : x ∈ W → x ∈ K)
    (hactmem : ∀ w ∈ W, P.activates s x w = true → w ∈ xs)
    (hM : 1 ≤ (trackedActivated P W s x).card)
    (hb : 0 < b) (hbr : b ≤ 1 - P.q ρ s x)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hs : WeightBounded ρ s) :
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
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega :
    0 < (trackedActivated P W s x).card)
  have hwW := (Finset.mem_filter.mp hw).1
  have hact := (Finset.mem_filter.mp hw).2
  have hfalse := trackedProduct_step_false_capped P ρ W K xs s x
    hxmark hactmem hρ₀ hρ₁ hs
  have htrue := trackedProduct_step_true_capped P ρ W K xs s x w
    hwW hact hactmem hρ₀
  have hpf : 0 ≤ P.branchProb ρ s x false :=
    P.branchProb_nonneg ρ s x false hs hρ₀ hρ₁
  rw [htrue]
  simp only [zero_mul, mul_zero, add_zero]
  have hpow : 0 ≤ b ^ (l + penalty (trackedActivated P W s x).card
      (if P.forcedOut s x then 1 else 0)) := pow_nonneg hb.le _
  calc
    P.branchProb ρ s x false *
        (trackedProduct W K xs (P.step ρ s x false) *
          b ^ (l + penalty (trackedActivated P W s x).card
            (if P.forcedOut s x then 1 else 0))) ≤
      P.branchProb ρ s x false *
        ((trackedProduct W K (x :: xs) s /
          (1 - P.q ρ s x) ^ (trackedActivated P W s x).card) *
          b ^ (l + penalty (trackedActivated P W s x).card
            (if P.forcedOut s x then 1 else 0))) := by
      apply mul_le_mul_of_nonneg_left _ hpf
      exact mul_le_mul_of_nonneg_right hfalse hpow
    _ ≤ trackedProduct W K (x :: xs) s * b ^ l := by
      by_cases hf : P.forcedOut s x = true
      · simpa [Process.branchProb, hf, choiceProb, penalty] using
          (PaperB.modified_weighted_step (1 - P.q ρ s x) b
            (trackedProduct W K (x :: xs) s)
            (trackedActivated P W s x).card l hb hbr hZ)
      · have hf' : P.forcedOut s x = false := by
          cases h : P.forcedOut s x <;> simp_all
        simpa [Process.branchProb, hf', choiceProb, penalty] using
          (PaperB.original_weighted_step (1 - P.q ρ s x) b
            (trackedProduct W K (x :: xs) s)
            (trackedActivated P W s x).card l hM hb hbr hZ)

end

end PaperB.LemmaT
