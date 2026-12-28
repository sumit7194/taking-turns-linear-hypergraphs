import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Ring

open Finset
open scoped BigOperators

/-!
# Lemma T for the capped finite Boolean-path process

This is a standalone formalization of Lemma T in Section 6.3 of Paper B.
The process definitions are adapted from `16_paper_B_lean/checks/Integration`.
Unlike that older component, `step` has the cap `min ρ` in the paper's
weight update. No hypergraph hypothesis is needed for this lemma.
-/

namespace PaperB.LemmaT

noncomputable section

universe u

structure Process (V : Type u) [DecidableEq V] where
  blocks : V → Finset (Finset V)
  rank : V → ℕ
  target : V
  modified : Bool

structure State (V : Type u) where
  weight : V → ℝ
  chosen : Finset V

variable {V : Type u} [DecidableEq V]

def Process.activates (P : Process V) (s : State V) (x w : V) : Bool :=
  decide (P.rank x < P.rank w ∧
    ∃ S ∈ P.blocks w,
      x ∈ S ∧ (∀ y ∈ S, P.rank y ≤ P.rank x) ∧ S.erase x ⊆ s.chosen)

def Process.forcedOut (P : Process V) (s : State V) (x : V) : Bool :=
  P.modified && decide (P.rank x < P.rank P.target) && P.activates s x P.target

def Process.q (_P : Process V) (ρ : ℝ) (s : State V) (x : V) : ℝ :=
  min (s.weight x) ρ

/-- The transition in Section 6.2, including the cap `min ρ`. -/
def Process.step (P : Process V) (ρ : ℝ) (s : State V) (x : V) (b : Bool) : State V where
  weight := fun w =>
    if P.activates s x w = true then
      cond b 0 (min ρ (s.weight w / (1 - P.q ρ s x)))
    else s.weight w
  chosen := cond b (insert x s.chosen) s.chosen

def choiceProb (q : ℝ) (forcedOut b : Bool) : ℝ :=
  cond forcedOut (cond b 0 1) (cond b q (1 - q))

def Process.branchProb (P : Process V) (ρ : ℝ) (s : State V) (x : V) (b : Bool) : ℝ :=
  choiceProb (P.q ρ s x) (P.forcedOut s x) b

/-- Finite weighted-sum semantics over the remaining treatment order. -/
def Process.expectation (P : Process V) (ρ : ℝ) (f : State V → ℝ) :
    List V → State V → ℝ
  | [], s => f s
  | x :: xs, s =>
      P.branchProb ρ s x false * P.expectation ρ f xs (P.step ρ s x false) +
      P.branchProb ρ s x true * P.expectation ρ f xs (P.step ρ s x true)

def initial (α : ℝ) : State V := ⟨fun _ => α, ∅⟩

/-- One decorated-product factor. Membership in `order` means untreated. -/
def trackedFactor (K : Finset V) (order : List V) (s : State V) (u : V) : ℝ :=
  if u ∈ order then s.weight u
  else if u ∈ K then s.weight u
  else if u ∈ s.chosen then 1 else 0

def trackedProduct (W K : Finset V) (order : List V) (s : State V) : ℝ :=
  ∏ u ∈ W, trackedFactor K order s u

/-- The cap invariant needed by Lemma T. -/
def WeightBounded (ρ : ℝ) (s : State V) : Prop :=
  ∀ w, 0 ≤ s.weight w ∧ s.weight w ≤ ρ

lemma Process.q_nonneg (P : Process V) (ρ : ℝ) (s : State V) (x : V)
    (hs : 0 ≤ s.weight x) (hρ : 0 ≤ ρ) : 0 ≤ P.q ρ s x :=
  le_min hs hρ

lemma Process.q_le_rho (P : Process V) (ρ : ℝ) (s : State V) (x : V) :
    P.q ρ s x ≤ ρ :=
  min_le_right _ _

lemma Process.q_lt_one (P : Process V) (ρ : ℝ) (s : State V) (x : V)
    (hρ : ρ < 1) : P.q ρ s x < 1 :=
  lt_of_le_of_lt (P.q_le_rho ρ s x) hρ

/-- The capped transition preserves nonnegativity and the upper bound `ρ`. -/
lemma Process.step_weightBounded (P : Process V) (ρ : ℝ) (s : State V)
    (x : V) (b : Bool) (hs : WeightBounded ρ s)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) : WeightBounded ρ (P.step ρ s x b) := by
  intro w
  by_cases hact : P.activates s x w = true
  · cases b with
    | false =>
        have hw : (P.step ρ s x false).weight w =
            min ρ (s.weight w / (1 - P.q ρ s x)) := by
          simp [Process.step, hact]
        rw [hw]
        constructor
        · exact le_min hρ₀ (div_nonneg (hs w).1
            (sub_nonneg.mpr (P.q_lt_one ρ s x hρ₁).le))
        · exact min_le_left _ _
    | true => simp [Process.step, hact, hρ₀]
  · have hact' : P.activates s x w = false := by
      cases h : P.activates s x w <;> simp_all
    simpa [Process.step, hact'] using hs w

lemma Process.branchProb_nonneg (P : Process V) (ρ : ℝ) (s : State V)
    (x : V) (b : Bool) (hs : WeightBounded ρ s)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) : 0 ≤ P.branchProb ρ s x b := by
  have hq₀ : 0 ≤ P.q ρ s x := P.q_nonneg ρ s x (hs x).1 hρ₀
  have hq₁ : P.q ρ s x ≤ 1 := (P.q_lt_one ρ s x hρ₁).le
  cases hf : P.forcedOut s x <;> cases b <;>
    simp [Process.branchProb, choiceProb, hf, hq₀, sub_nonneg.mpr hq₁]

lemma Process.branchProb_false_add_true (P : Process V) (ρ : ℝ) (s : State V) (x : V) :
    P.branchProb ρ s x false + P.branchProb ρ s x true = 1 := by
  cases hf : P.forcedOut s x <;> simp [Process.branchProb, choiceProb, hf]

lemma Process.branchProb_true_le_rho (P : Process V) (ρ : ℝ) (s : State V)
    (x : V) (hρ₀ : 0 ≤ ρ) : P.branchProb ρ s x true ≤ ρ := by
  cases hf : P.forcedOut s x <;>
    simp [Process.branchProb, choiceProb, hf, hρ₀, P.q_le_rho]

lemma mem_chosen_step (P : Process V) (ρ : ℝ) (s : State V)
    (x w : V) (b : Bool) (hw : w ∈ s.chosen) : w ∈ (P.step ρ s x b).chosen := by
  cases b <;> simp [Process.step, hw]

lemma not_mem_chosen_step (P : Process V) (ρ : ℝ) (s : State V)
    (x w : V) (b : Bool) (hwx : w ≠ x) (hw : w ∉ s.chosen) :
    w ∉ (P.step ρ s x b).chosen := by
  cases b <;> simp [Process.step, hwx, hw]

/-- Once an unmarked tracked vertex is known to be chosen, it can be erased
from the decorated product, provided it is not in the untreated suffix. -/
lemma trackedProduct_eq_erase_of_chosen (W K : Finset V) (future : List V)
    (s : State V) (x : V) (hxW : x ∈ W) (hxK : x ∉ K)
    (hxFuture : x ∉ future) (hxchosen : x ∈ s.chosen) :
    trackedProduct W K future s = trackedProduct (W.erase x) K future s := by
  classical
  rw [trackedProduct, trackedProduct, ← Finset.mul_prod_erase W
    (fun u => trackedFactor K future s u) hxW]
  simp [trackedFactor, hxFuture, hxK, hxchosen]

lemma trackedProduct_eq_zero_of_not_chosen (W K : Finset V) (future : List V)
    (s : State V) (x : V) (hxW : x ∈ W) (hxK : x ∉ K)
    (hxFuture : x ∉ future) (hxchosen : x ∉ s.chosen) :
    trackedProduct W K future s = 0 := by
  classical
  rw [trackedProduct]
  apply Finset.prod_eq_zero hxW
  simp [trackedFactor, hxFuture, hxK, hxchosen]

lemma expectation_trackedProduct_eq_erase_of_chosen
    (P : Process V) (ρ : ℝ) (W K : Finset V) (future : List V) (x : V)
    (hxW : x ∈ W) (hxK : x ∉ K) (hxFuture : x ∉ future) :
    ∀ (order : List V) (s : State V), x ∈ s.chosen →
      P.expectation ρ (trackedProduct W K future) order s =
        P.expectation ρ (trackedProduct (W.erase x) K future) order s := by
  intro order
  induction order with
  | nil =>
      intro s hxchosen
      exact trackedProduct_eq_erase_of_chosen W K future s x hxW hxK hxFuture hxchosen
  | cons y ys ih =>
      intro s hxchosen
      simp only [Process.expectation]
      rw [ih (P.step ρ s y false) (mem_chosen_step P ρ s y x false hxchosen),
        ih (P.step ρ s y true) (mem_chosen_step P ρ s y x true hxchosen)]

lemma expectation_trackedProduct_eq_zero_of_not_chosen
    (P : Process V) (ρ : ℝ) (W K : Finset V) (future : List V) (x : V)
    (hxW : x ∈ W) (hxK : x ∉ K) (hxFuture : x ∉ future) :
    ∀ (order : List V) (s : State V), x ∉ order → x ∉ s.chosen →
      P.expectation ρ (trackedProduct W K future) order s = 0 := by
  intro order
  induction order with
  | nil =>
      intro s _ hxchosen
      exact trackedProduct_eq_zero_of_not_chosen W K future s x hxW hxK hxFuture hxchosen
  | cons y ys ih =>
      intro s hxorder hxchosen
      have hxy : x ≠ y := by
        intro h
        apply hxorder
        simp [h]
      have hxys : x ∉ ys := fun h => hxorder (List.mem_cons_of_mem y h)
      simp only [Process.expectation]
      rw [ih (P.step ρ s y false) hxys
          (not_mem_chosen_step P ρ s y x false hxy hxchosen),
        ih (P.step ρ s y true) hxys
          (not_mem_chosen_step P ρ s y x true hxy hxchosen)]
      ring

/-- If every tracked vertex is either untreated or marked, its factor is its
current weight, so the product is at most `ρ ^ |W|` pointwise. -/
lemma trackedProduct_le_rho_pow_of_weights (W K : Finset V) (future : List V)
    (s : State V) (hW : ∀ w ∈ W, w ∈ future ∨ w ∈ K) (hs : WeightBounded ρ s) :
    trackedProduct W K future s ≤ ρ ^ W.card := by
  classical
  have hfactor : ∀ u ∈ W, trackedFactor K future s u = s.weight u := by
    intro u hu
    rcases hW u hu with huFuture | huK
    · simp [trackedFactor, huFuture]
    · simp [trackedFactor, huK]
  calc
    trackedProduct W K future s = ∏ u ∈ W, s.weight u := by
      apply Finset.prod_congr rfl hfactor
    _ ≤ ∏ _u ∈ W, ρ := by
      exact Finset.prod_le_prod₀ (fun u _ => (hs u).1) (fun u _ => (hs u).2)
    _ = ρ ^ W.card := by simp

/-- **Lemma T, expectation form, at an arbitrary stopping time.** The list
`order` is the prefix still to be processed and `future` is the untreated
suffix used in the terminal decorated product. Starting with the full prefix
before `v` and taking `future = []` also gives the fully processed version.
Both original and modified processes are covered by the `modified` flag. -/
theorem expectation_trackedProduct_le_rho_pow
    (P : Process V) (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    ∀ (order future : List V) (W K : Finset V) (s : State V),
      (order ++ future).Nodup → K ⊆ W →
      (∀ w ∈ W, w ∉ K → w ∈ order ++ future) →
      (∀ w ∈ order, w ∉ s.chosen) → WeightBounded ρ s →
      P.expectation ρ (trackedProduct W K future) order s ≤ ρ ^ W.card := by
  intro order future
  induction order with
  | nil =>
      intro W K s _ _ huntreated _ hs
      simp only [Process.expectation]
      apply trackedProduct_le_rho_pow_of_weights W K future s _ hs
      intro w hwW
      by_cases hwK : w ∈ K
      · exact Or.inr hwK
      · exact Or.inl (by simpa using huntreated w hwW hwK)
  | cons x xs ih =>
      intro W K s hnodup hKW huntreated hchosen hs
      have hxnot : x ∉ xs ++ future := (List.nodup_cons.mp hnodup).1
      have hxsNodup : (xs ++ future).Nodup := (List.nodup_cons.mp hnodup).2
      have hxs : x ∉ xs := fun h => hxnot (List.mem_append_left future h)
      have hxFuture : x ∉ future := fun h => hxnot (List.mem_append_right xs h)
      have hbf : 0 ≤ P.branchProb ρ s x false :=
        P.branchProb_nonneg ρ s x false hs hρ₀ hρ₁
      have hbt : 0 ≤ P.branchProb ρ s x true :=
        P.branchProb_nonneg ρ s x true hs hρ₀ hρ₁
      have hchosenTail : ∀ b : Bool, ∀ w ∈ xs, w ∉ (P.step ρ s x b).chosen := by
        intro b w hw
        apply not_mem_chosen_step P ρ s x w b
        · intro hwx
          subst w
          exact hxs hw
        · exact hchosen w (List.mem_cons_of_mem x hw)
      by_cases hxW : x ∈ W
      · by_cases hxK : x ∈ K
        · have htail : ∀ w ∈ W, w ∉ K → w ∈ xs ++ future := by
            intro w hwW hwK
            have hwx : w ≠ x := by
              intro h
              subst w
              exact hwK hxK
            rcases List.mem_cons.mp (huntreated w hwW hwK) with h | h
            · exact (hwx h).elim
            · exact h
          have hf := ih W K (P.step ρ s x false) hxsNodup hKW htail
            (hchosenTail false) (P.step_weightBounded ρ s x false hs hρ₀ hρ₁)
          have ht := ih W K (P.step ρ s x true) hxsNodup hKW htail
            (hchosenTail true) (P.step_weightBounded ρ s x true hs hρ₀ hρ₁)
          simp only [Process.expectation]
          calc
            P.branchProb ρ s x false *
                  P.expectation ρ (trackedProduct W K future) xs (P.step ρ s x false) +
                P.branchProb ρ s x true *
                  P.expectation ρ (trackedProduct W K future) xs (P.step ρ s x true)
                ≤ P.branchProb ρ s x false * ρ ^ W.card +
                    P.branchProb ρ s x true * ρ ^ W.card :=
              add_le_add (mul_le_mul_of_nonneg_left hf hbf)
                (mul_le_mul_of_nonneg_left ht hbt)
            _ = ρ ^ W.card := by
              rw [← add_mul, P.branchProb_false_add_true, one_mul]
        · have hKWerase : K ⊆ W.erase x := by
            intro w hwK
            apply Finset.mem_erase.mpr
            constructor
            · intro h
              subst w
              exact hxK hwK
            · exact hKW hwK
          have htail : ∀ w ∈ W.erase x, w ∉ K → w ∈ xs ++ future := by
            intro w hwW hwK
            have hwx : w ≠ x := (Finset.mem_erase.mp hwW).1
            rcases List.mem_cons.mp
              (huntreated w (Finset.mem_of_mem_erase hwW) hwK) with h | h
            · exact (hwx h).elim
            · exact h
          have htErase := ih (W.erase x) K (P.step ρ s x true) hxsNodup hKWerase htail
            (hchosenTail true) (P.step_weightBounded ρ s x true hs hρ₀ hρ₁)
          have htEq := expectation_trackedProduct_eq_erase_of_chosen
            P ρ W K future x hxW hxK hxFuture xs (P.step ρ s x true) (by simp [Process.step])
          have hfZero := expectation_trackedProduct_eq_zero_of_not_chosen
            P ρ W K future x hxW hxK hxFuture xs (P.step ρ s x false) hxs
            (by simp [Process.step, hchosen x (by simp)])
          have hcardPos : 0 < W.card := Finset.card_pos.mpr ⟨x, hxW⟩
          obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hcardPos)
          have herase : (W.erase x).card = n := by
            rw [Finset.card_erase_of_mem hxW, hn]
            simp
          rw [herase] at htErase
          simp only [Process.expectation]
          rw [hfZero, htEq]
          simp only [mul_zero, zero_add]
          calc
            P.branchProb ρ s x true *
                  P.expectation ρ (trackedProduct (W.erase x) K future) xs
                    (P.step ρ s x true) ≤ P.branchProb ρ s x true * ρ ^ n :=
              mul_le_mul_of_nonneg_left htErase hbt
            _ ≤ ρ * ρ ^ n :=
              mul_le_mul_of_nonneg_right (P.branchProb_true_le_rho ρ s x hρ₀)
                (pow_nonneg hρ₀ n)
            _ = ρ ^ W.card := by rw [hn, pow_succ]; ring
      · have htail : ∀ w ∈ W, w ∉ K → w ∈ xs ++ future := by
          intro w hwW hwK
          have hwx : w ≠ x := by
            intro h
            subst w
            exact hxW hwW
          rcases List.mem_cons.mp (huntreated w hwW hwK) with h | h
          · exact (hwx h).elim
          · exact h
        have hf := ih W K (P.step ρ s x false) hxsNodup hKW htail
          (hchosenTail false) (P.step_weightBounded ρ s x false hs hρ₀ hρ₁)
        have ht := ih W K (P.step ρ s x true) hxsNodup hKW htail
          (hchosenTail true) (P.step_weightBounded ρ s x true hs hρ₀ hρ₁)
        simp only [Process.expectation]
        calc
          P.branchProb ρ s x false *
                P.expectation ρ (trackedProduct W K future) xs (P.step ρ s x false) +
              P.branchProb ρ s x true *
                P.expectation ρ (trackedProduct W K future) xs (P.step ρ s x true)
              ≤ P.branchProb ρ s x false * ρ ^ W.card +
                  P.branchProb ρ s x true * ρ ^ W.card :=
            add_le_add (mul_le_mul_of_nonneg_left hf hbf)
              (mul_le_mul_of_nonneg_left ht hbt)
          _ = ρ ^ W.card := by
            rw [← add_mul, P.branchProb_false_add_true, one_mul]

omit [DecidableEq V] in
lemma initial_weightBounded {α ρ : ℝ} (hα : 0 ≤ α) (hαρ : α ≤ ρ) :
    WeightBounded ρ (initial α : State V) := fun _ => ⟨hα, hαρ⟩

/-- **Lemma T, normalized form.** For `N = W.card`, uniformity in the process,
hypergraph data, stopping time and decorated set yields `F(N) ≤ (ρ/α)^N` after
taking the supremum in the paper. -/
theorem lemma_T (P : Process V) {α ρ : ℝ} (hα : 0 < α) (hαρ : α ≤ ρ)
    (hρ₁ : ρ < 1) (order future : List V) (W K : Finset V)
    (hnodup : (order ++ future).Nodup) (hKW : K ⊆ W)
    (huntreated : ∀ w ∈ W, w ∉ K → w ∈ order ++ future) :
    P.expectation ρ (trackedProduct W K future) order (initial α) / α ^ W.card ≤
      (ρ / α) ^ W.card := by
  have hρ₀ : 0 ≤ ρ := le_trans hα.le hαρ
  have h := expectation_trackedProduct_le_rho_pow P ρ hρ₀ hρ₁
    order future W K (initial α) hnodup hKW huntreated
    (by intro w _; simp [initial]) (initial_weightBounded hα.le hαρ)
  rw [div_pow]
  exact (div_le_div_iff_of_pos_right (pow_pos hα W.card)).mpr h

end
end PaperB.LemmaT
