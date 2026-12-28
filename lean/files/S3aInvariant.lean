import N2CappedStep
import PathTools
import Mathlib.Data.List.Sort

/-!
# S3a: the reachable-state invariant for the capped path recursion

The invariant is relative to the fixed terminal list `future`.  The list `ys`
is the part of the walking prefix still to be processed, so `ys ++ future` is
exactly the list of untreated vertices relevant to the decorated product.
No property is asserted at unreachable states.
-/

open Finset
open scoped BigOperators

namespace PaperB.LemmaT

noncomputable section

universe u
variable {V : Type u} [DecidableEq V]

/-- Tracked vertices which have already been treated. -/
def treated (W : Finset V) (order : List V) : Finset V :=
  W.filter fun w => w ∉ order

/-- The reachable-state invariant used by `Process.path_le`. -/
structure S3aInv (P : Process V) (ρ : ℝ) (W : Finset V) (future : List V)
    (ys : List V) (l : ℕ) (s : State V) : Prop where
  nodup : (ys ++ future).Nodup
  sorted : ys.Pairwise (fun x y => P.rank x < P.rank y)
  weight : WeightBounded ρ s
  chosen : ∀ w ∈ s.chosen, w ∉ ys ++ future
  activated : ∀ x ∈ ys, ∀ w ∈ W, P.rank x < P.rank w → w ∈ ys ++ future
  budget : l ≤ W.card * (treated W (ys ++ future)).card

/-- Activation increases the rank. -/
lemma rank_lt_of_activates (P : Process V) (s : State V) (x w : V)
    (h : P.activates s x w = true) : P.rank x < P.rank w := by
  have h' := of_decide_eq_true h
  exact h'.1

/-- A step costs at most `|W|`, and costs nothing outside `W`. -/
lemma stepPenalty_le (P : Process V) (W : Finset V) (x : V) (xs : List V)
    (s : State V) :
    stepPenalty P W (x :: xs) s ≤ if x ∈ W then W.card else 0 := by
  classical
  by_cases hx : x ∈ W
  · simp only [stepPenalty, hx, ite_true]
    have hcard : (trackedActivated P W s x).card ≤ W.card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    have hdelta : (if P.forcedOut s x then 1 else 0) ≤ 1 := by
      split <;> omega
    simp only [penalty]
    omega
  · simp [stepPenalty, hx]

/-- Removing the head adds exactly that head to the treated tracked set when
it belongs to `W`, and otherwise leaves the treated set unchanged. -/
lemma treated_cons (W : Finset V) (x : V) (ys : List V) (hx : x ∉ ys) :
    treated W ys = if x ∈ W then insert x (treated W (x :: ys)) else treated W (x :: ys) := by
  classical
  by_cases hxW : x ∈ W
  · simp only [hxW, ite_true]
    ext w
    by_cases hwx : w = x
    · subst w
      simp [treated, hx, hxW]
    · simp [treated, hwx]
  · simp only [hxW, ite_false]
    ext w
    by_cases hwx : w = x
    · subst w
      simp [treated, hxW]
    · simp [treated, hwx]

/-- Initial states satisfy the invariant.  The two order hypotheses are
purely list-theoretic and are discharged by the degeneracy order. -/
lemma S3aInv_initial (P : Process V) (ρ α : ℝ) (W : Finset V)
    (past future : List V) (hρ₀ : 0 ≤ ρ) (hα₀ : 0 ≤ α) (hαρ : α ≤ ρ)
    (hnodup : (past ++ future).Nodup)
    (hsorted : past.Pairwise (fun x y => P.rank x < P.rank y))
    (hW : ∀ w ∈ W, w ∈ past ++ future) :
    S3aInv P ρ W future past 0 (initial α) := by
  have ht : treated W (past ++ future) = ∅ := by
    ext w
    simp [treated]
    intro hwW hwPast
    exact (List.mem_append.mp (hW w hwW)).resolve_left hwPast
  exact {
    nodup := hnodup
    sorted := hsorted
    weight := by intro w; simp [WeightBounded, initial, hα₀, hαρ]
    chosen := by intro w hw; simp [initial] at hw
    activated := by intro x hx w hw hr; exact hW w hw
    budget := by simp [ht]
  }

/-- The invariant is closed under both branches of one process step. -/
lemma S3aInv_step (P : Process V) (ρ : ℝ) (W : Finset V) (future : List V)
    (x : V) (xs : List V) (l : ℕ) (s : State V) (bit : Bool)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (h : S3aInv P ρ W future (x :: xs) l s) :
    S3aInv P ρ W future xs (l + stepPenalty P W (x :: xs) s)
      (P.step ρ s x bit) := by
  classical
  have hnd : (x :: (xs ++ future)).Nodup := by simpa using h.nodup
  have hxnot : x ∉ xs ++ future := (List.nodup_cons.mp hnd).1
  have htailnodup : (xs ++ future).Nodup := (List.nodup_cons.mp hnd).2
  have hsort : (x :: xs).Pairwise (fun x y => P.rank x < P.rank y) := h.sorted
  have htreated : treated W (xs ++ future) =
      if x ∈ W then insert x (treated W ((x :: xs) ++ future))
      else treated W ((x :: xs) ++ future) := by
    simpa only [List.cons_append] using treated_cons W x (xs ++ future) hxnot
  have hpen := stepPenalty_le P W x xs s
  have hbudget : l + stepPenalty P W (x :: xs) s ≤
      W.card * (treated W (xs ++ future)).card := by
    by_cases hxW : x ∈ W
    · simp only [hxW, ite_true] at hpen htreated
      have hxold : x ∉ treated W ((x :: xs) ++ future) := by
        simp [treated]
      have hcard : (treated W (xs ++ future)).card =
          (treated W ((x :: xs) ++ future)).card + 1 := by
        rw [htreated, Finset.card_insert_of_notMem hxold]
      rw [hcard, Nat.mul_succ]
      exact Nat.add_le_add h.budget hpen
    · simp only [hxW, ite_false, Nat.add_zero] at hpen htreated
      rw [htreated]
      have := h.budget
      omega
  exact {
    nodup := htailnodup
    sorted := (List.pairwise_cons.mp hsort).2
    weight := P.step_weightBounded ρ s x bit h.weight hρ₀ hρ₁
    chosen := by
      intro w hw
      cases bit with
      | false =>
          have hwold : w ∈ s.chosen := by simpa [Process.step] using hw
          have hnot := h.chosen w hwold
          simp only [List.cons_append, List.mem_cons, not_or] at hnot
          exact hnot.2
      | true =>
          have hw' : w = x ∨ w ∈ s.chosen := by simpa [Process.step] using hw
          rcases hw' with rfl | hwold
          · exact hxnot
          · have hnot := h.chosen w hwold
            simp only [List.cons_append, List.mem_cons, not_or] at hnot
            exact hnot.2
    activated := by
      intro z hz w hw hzw
      have hwold := h.activated z (List.mem_cons_of_mem x hz) w hw hzw
      simp only [List.cons_append, List.mem_cons] at hwold
      rcases hwold with hwx | hwtail
      · have hxz := (List.pairwise_cons.mp hsort).1 z hz
        subst w
        omega
      · exact hwtail
    budget := hbudget
  }

/-- The invariant supplies the weight hypothesis of the one-step theorem. -/
lemma S3aInv_weightBounded {P : Process V} {ρ : ℝ} {W : Finset V}
    {future ys : List V} {l : ℕ} {s : State V}
    (h : S3aInv P ρ W future ys l s) : WeightBounded ρ s := h.weight

/-- The current head is absent from the untreated tail. -/
lemma S3aInv_head_notMem_tail {P : Process V} {ρ : ℝ} {W : Finset V}
    {future xs : List V} {l : ℕ} {s : State V} {x : V}
    (h : S3aInv P ρ W future (x :: xs) l s) : x ∉ xs ++ future := by
  have hnd : (x :: (xs ++ future)).Nodup := by simpa using h.nodup
  exact (List.nodup_cons.mp hnd).1

/-- A currently untreated vertex has not previously been chosen. -/
lemma S3aInv_head_notChosen {P : Process V} {ρ : ℝ} {W : Finset V}
    {future xs : List V} {l : ℕ} {s : State V} {x : V}
    (h : S3aInv P ρ W future (x :: xs) l s) : x ∉ s.chosen := by
  intro hx
  have hnot := h.chosen x hx
  apply hnot
  simp

/-- Activated tracked vertices lie in the whole untreated tail. -/
lemma S3aInv_activated_mem {P : Process V} {ρ : ℝ} {W : Finset V}
    {future xs : List V} {l : ℕ} {s : State V} {x : V}
    (h : S3aInv P ρ W future (x :: xs) l s) :
    ∀ w ∈ W, P.activates s x w = true → w ∈ xs ++ future := by
  intro w hw hact
  have hrank := rank_lt_of_activates P s x w hact
  have hwmem := h.activated x (by simp) w hw hrank
  simp only [List.cons_append, List.mem_cons] at hwmem
  rcases hwmem with hwx | hwtail
  · subst w
    exact (Nat.lt_irrefl _ hrank).elim
  · exact hwtail

/-- The one-step capped recursion with every state hypothesis discharged by
`S3aInv`.  Notice that the one-step suffix is `xs ++ future`. -/
lemma one_step_recursion_capped_S3a (P : Process V) (ρ : ℝ)
    (W K : Finset V) (N : ℕ) (hN : W.card = N) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (future xs : List V) (l : ℕ) (s : State V) (x : V)
    (h : S3aInv P ρ W future (x :: xs) l s) :
    P.branchProb ρ s x false *
        (trackedProduct W K (xs ++ future) (P.step ρ s x false) *
          (1 - ρ) ^ (l + stepPenalty P W (x :: xs) s)) +
      P.branchProb ρ s x true *
        (trackedProduct W K (xs ++ future) (P.step ρ s x true) *
          (1 - ρ) ^ (l + stepPenalty P W (x :: xs) s)) ≤
      trackedProduct W K (x :: (xs ++ future)) s * (1 - ρ) ^ l +
        stepU P ρ W K N (x :: (xs ++ future)) l s := by
  exact one_step_recursion_capped P ρ W K N hN hρ₀ hρ₁ (xs ++ future) l s x
    h.weight (fun _ => S3aInv_head_notMem_tail h)
    (fun _ => S3aInv_head_notChosen h) (S3aInv_activated_mem h)

/-- The total penalty is at most `|W|^2` at every reachable state. -/
lemma S3aInv_budget_le_sq {P : Process V} {ρ : ℝ} {W : Finset V}
    {future ys : List V} {l : ℕ} {s : State V}
    (h : S3aInv P ρ W future ys l s) : l ≤ W.card ^ 2 := by
  calc
    l ≤ W.card * (treated W (ys ++ future)).card := h.budget
    _ ≤ W.card * W.card :=
      Nat.mul_le_mul_left _ (Finset.card_le_card (Finset.filter_subset _ _))
    _ = W.card ^ 2 := by ring

/-- Dropping the internal discount gives a state-independent charge envelope.
This is the form needed by `PathTools.lean`, whose `U` has no `l` argument. -/
lemma stepU_le_zero (P : Process V) (ρ : ℝ) (W K : Finset V) (N : ℕ)
    (ys : List V) (l : ℕ) (s : State V) (hs : WeightBounded ρ s)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    stepU P ρ W K N ys l s ≤ stepU P ρ W K N ys 0 s := by
  classical
  cases ys with
  | nil => simp [stepU]
  | cons x xs =>
      by_cases hc : x ∉ W ∧ 1 ≤ (trackedActivated P W s x).card
      · simp only [stepU, hc, ite_true, pow_zero, one_mul]
        let C : ℝ :=
          ((penalty (trackedActivated P W s x).card
            (if P.forcedOut s x then 1 else 0) : ℕ) : ℝ) * P.q ρ s x *
            (1 / (1 - ρ) ^ N) * trackedProduct W K (x :: xs) s
        have hq : 0 ≤ P.q ρ s x := P.q_nonneg ρ s x (hs x).1 hρ₀
        have hZ : 0 ≤ trackedProduct W K (x :: xs) s :=
          trackedProduct_nonneg W K (x :: xs) s (fun w => (hs w).1)
        have hC : 0 ≤ C := by
          dsimp [C]
          exact mul_nonneg
            (mul_nonneg
              (mul_nonneg (Nat.cast_nonneg _) hq)
              (one_div_nonneg.mpr (pow_nonneg (by linarith) _))) hZ
        have hp : (1 - ρ) ^ l ≤ 1 :=
          pow_le_one₀ (by linarith) (by linarith)
        calc
          (1 - ρ) ^ l *
              ((penalty (trackedActivated P W s x).card
                (if P.forcedOut s x then 1 else 0) : ℕ) : ℝ) * P.q ρ s x *
              (1 / (1 - ρ) ^ N) * trackedProduct W K (x :: xs) s =
              (1 - ρ) ^ l * C := by dsimp [C]; ring
          _ ≤ 1 * C := mul_le_mul_of_nonneg_right hp hC
          _ = ((penalty (trackedActivated P W s x).card
                (if P.forcedOut s x then 1 else 0) : ℕ) : ℝ) * P.q ρ s x *
              (1 / (1 - ρ) ^ N) * trackedProduct W K (x :: xs) s := by
                dsimp [C]; ring
      · simp only [stepU, hc, ite_false]
        exact le_rfl

/-- `Process.path_le` specialized to the S3a invariant and the capped
one-step recursion, using the safe un-discounted charge envelope. -/
theorem path_le_S3a (P : Process V) (ρ : ℝ) (W K : Finset V) (N : ℕ)
    (hN : W.card = N) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (future : List V) :
    ∀ (order : List V) (l : ℕ) (s : State V), S3aInv P ρ W future order l s →
      (1 - ρ) ^ (N ^ 2) * P.expectation ρ (trackedProduct W K future) order s ≤
        trackedProduct W K (order ++ future) s * (1 - ρ) ^ l +
          ∑ i ∈ range order.length,
            P.expectation ρ (stepU P ρ W K N ((order.drop i) ++ future) 0) (order.take i) s := by
  apply P.path_le ρ (1 - ρ)
    (fun ys s => trackedProduct W K (ys ++ future) s)
    (stepPenalty P W) (N ^ 2) (fun ys s => stepU P ρ W K N (ys ++ future) 0 s)
    (S3aInv P ρ W future) hρ₀ hρ₁ (by linarith) (by linarith)
  · intro ys l s h
    exact h.weight
  · intro s l h
    exact trackedProduct_nonneg W K future s (fun w => (h.weight w).1)
  · intro s l h
    simpa [hN] using S3aInv_budget_le_sq h
  · intro x xs l s bit h
    exact S3aInv_step P ρ W future x xs l s bit hρ₀ hρ₁ h
  · intro x xs l s h
    have hlocal := one_step_recursion_capped_S3a P ρ W K N hN hρ₀ hρ₁ future xs l s x h
    have hU := stepU_le_zero P ρ W K N (x :: (xs ++ future)) l s h.weight hρ₀ hρ₁
    have hadd := add_le_add_right hU
      (trackedProduct W K (x :: (xs ++ future)) s * (1 - ρ) ^ l)
    simpa only [List.cons_append] using hlocal.trans hadd

/-- The list underlying `fullOrder` has no duplicates. -/
lemma permOrder_nodup {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ((List.finRange n).map σ.symm).Nodup :=
  (List.nodup_finRange n).map σ.symm.injective

/-- The list underlying `fullOrder` is strictly sorted by `σ`. -/
lemma permOrder_pairwise {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ((List.finRange n).map σ.symm).Pairwise
      (fun x y => (σ x : ℕ) < (σ y : ℕ)) := by
  rw [List.pairwise_map]
  simpa using (List.sortedLT_finRange n).pairwise

/-- Filtering the degeneracy order, as in `before`, preserves sortedness. -/
lemma permOrder_filter_pairwise {n : ℕ} (σ : Equiv.Perm (Fin n))
    (p : Fin n → Bool) :
    (((List.finRange n).map σ.symm).filter p).Pairwise
      (fun x y => (σ x : ℕ) < (σ y : ℕ)) :=
  (permOrder_pairwise σ).filter p

/-- Terminal decorated products are nonnegative on reachable states. -/
lemma S3aInv_trackedProduct_nonneg {P : Process V} {ρ : ℝ} {W K : Finset V}
    {future : List V} {l : ℕ} {s : State V}
    (h : S3aInv P ρ W future [] l s) :
    0 ≤ trackedProduct W K future s := by
  exact trackedProduct_nonneg W K future s (fun w => (h.weight w).1)

end
end PaperB.LemmaT

#print axioms PaperB.LemmaT.S3aInv_initial
#print axioms PaperB.LemmaT.S3aInv_step
#print axioms PaperB.LemmaT.S3aInv_budget_le_sq
#print axioms PaperB.LemmaT.one_step_recursion_capped_S3a
#print axioms PaperB.LemmaT.path_le_S3a
