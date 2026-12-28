import S2Terminal
import PathTools

/-! Outcome sums and the split at the target for the finite-path process. -/

open Finset
open scoped BigOperators

namespace PaperB.L20.S2

open PaperB.LemmaT

noncomputable section

universe u
variable {V : Type u} [DecidableEq V]

local instance : ∀ (p : Prop), Decidable p := Classical.propDecidable

/-- Indicator that the final chosen set contains `v`. -/
def vertexEvent (v : V) (s : State V) : ℝ := if v ∈ s.chosen then 1 else 0

/-- Grouping paths by final chosen set gives the vertex-event expectation. -/
theorem sum_outcome_expectation [Fintype V] (P : Process V) (ρ : ℝ)
    (s : State V) (order : List V) (v : V) :
    (∑ I with v ∈ I, P.expectation ρ (fun t => if t.chosen = I then 1 else 0) order s) =
      P.expectation ρ (vertexEvent v) order s := by
  classical
  simp only [Process.expectation_eq_sum_pathMass]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro bits hbits
  by_cases hv : v ∈ (P.run ρ s order bits).chosen <;>
    simp [vertexEvent, hv]

lemma expectation_vertexEvent_eq_zero (P : Process V) (ρ : ℝ)
    (s : State V) (order : List V) (hv : P.target ∉ order)
    (hs : P.target ∉ s.chosen) :
    P.expectation ρ (vertexEvent P.target) order s = 0 := by
  induction order generalizing s with
  | nil => simp [Process.expectation, vertexEvent, hs]
  | cons x xs ih =>
      have hx : P.target ≠ x := by intro h; subst x; exact hv (by simp)
      have hxs : P.target ∉ xs := by intro h; exact hv (by simp [h])
      simp only [Process.expectation]
      rw [ih (P.step ρ s x false) hxs (by simpa [Process.step] using hs),
        ih (P.step ρ s x true) hxs (by simp [Process.step, hx, hs])]
      ring

lemma expectation_vertexEvent_eq_one (P : Process V) (ρ : ℝ)
    (s : State V) (order : List V) (hs : P.target ∈ s.chosen) :
    P.expectation ρ (vertexEvent P.target) order s = 1 := by
  induction order generalizing s with
  | nil => simp [Process.expectation, vertexEvent, hs]
  | cons x xs ih =>
      simp only [Process.expectation]
      rw [ih (P.step ρ s x false) (mem_chosen_step P ρ s x P.target false hs),
        ih (P.step ρ s x true) (mem_chosen_step P ρ s x P.target true hs)]
      rw [← add_mul, P.branchProb_false_add_true, one_mul]

/-- Treating the target itself gives its current capped weight. -/
lemma expectation_target_with_after (P : Process V) (ρ : ℝ)
    (s : State V) (after : List V) (hafter : P.target ∉ after)
    (hs : P.target ∉ s.chosen) :
    P.expectation ρ (vertexEvent P.target) (P.target :: after) s =
      min (s.weight P.target) ρ := by
  have hfalse : P.target ∉ (P.step ρ s P.target false).chosen := by
    simpa [Process.step] using hs
  have htrue : P.target ∈ (P.step ρ s P.target true).chosen := by
    simp [Process.step]
  simp only [Process.expectation]
  rw [expectation_vertexEvent_eq_zero P ρ _ after hafter hfalse,
    expectation_vertexEvent_eq_one P ρ _ after htrue]
  simp [Process.branchProb, Process.forcedOut, choiceProb, Process.q]

/-- Split the order immediately before the target. -/
theorem expectation_before_target (P : Process V) (ρ : ℝ)
    (s : State V) (before after : List V) (hbefore : P.target ∉ before)
    (hafter : P.target ∉ after) (hs : P.target ∉ s.chosen) :
    P.expectation ρ (vertexEvent P.target) (before ++ P.target :: after) s =
      P.expectation ρ (fun t => min (t.weight P.target) ρ) before s := by
  rw [Process.expectation_append]
  rw [Process.expectation_eq_sum_pathMass, Process.expectation_eq_sum_pathMass]
  apply Finset.sum_congr rfl
  intro bits hb
  have hlen : bits.length = before.length := (mem_bitLists before.length bits).mp hb
  have hvrun : P.target ∉ (P.run ρ s before bits).chosen := by
    intro hmem
    have hinit := mem_run_chosen_of_not_mem P ρ s before bits hlen hbefore hmem
    exact hs hinit
  rw [expectation_target_with_after P ρ (P.run ρ s before bits) after hafter hvrun]

/-- The parts of an order strictly before and strictly after `v`. -/
def listBefore (rank : V → ℕ) (v : V) (order : List V) : List V :=
  order.filter fun u => decide (rank u < rank v)

def listAfter (rank : V → ℕ) (v : V) (order : List V) : List V :=
  order.filter fun u => decide (rank v < rank u)

lemma listBefore_eq_take_idxOf {rank : V → ℕ} {order : List V} {v : V}
    (hsort : order.Pairwise (fun a b => rank a < rank b)) (hv : v ∈ order) :
    listBefore rank v order = order.take (order.idxOf v) := by
  classical
  have hi := List.idxOf_lt_length_of_mem hv
  have hvdrop : v ∈ order.drop (order.idxOf v) := by
    rw [List.drop_eq_getElem_cons hi, List.getElem_idxOf hi]
    simp
  have hpre : ∀ x ∈ order.take (order.idxOf v), rank x < rank v := by
    intro x hx
    exact hsort.rel_of_mem_take_of_mem_drop hx hvdrop
  have hpost : ∀ x ∈ order.drop (order.idxOf v + 1), ¬ rank x < rank v := by
    intro x hx
    have hlt := rank_lt_of_mem_drop_succ_idxOf hsort hv hx
    exact not_lt_of_ge hlt.le
  have hdecomp := decompose_at_idxOf order hv
  unfold listBefore
  conv_lhs => rw [← hdecomp]
  simp only [List.filter_append, List.filter_cons]
  have htake : (order.take (order.idxOf v)).filter (fun u => decide (rank u < rank v)) =
      order.take (order.idxOf v) := by
    apply List.filter_eq_self.mpr
    intro x hx
    simp [hpre x hx]
  have hdrop : (order.drop (order.idxOf v + 1)).filter (fun u => decide (rank u < rank v)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx
    simp [hpost x hx]
  simp [htake, hdrop]

lemma listAfter_eq_drop_idxOf {rank : V → ℕ} {order : List V} {v : V}
    (hsort : order.Pairwise (fun a b => rank a < rank b)) (hv : v ∈ order) :
    listAfter rank v order = order.drop (order.idxOf v + 1) := by
  classical
  have hi := List.idxOf_lt_length_of_mem hv
  have hvdrop : v ∈ order.drop (order.idxOf v) := by
    rw [List.drop_eq_getElem_cons hi, List.getElem_idxOf hi]
    simp
  have hpre : ∀ x ∈ order.take (order.idxOf v), ¬ rank v < rank x := by
    intro x hx
    have hlt := hsort.rel_of_mem_take_of_mem_drop hx hvdrop
    exact not_lt_of_ge hlt.le
  have hpost : ∀ x ∈ order.drop (order.idxOf v + 1), rank v < rank x := by
    intro x hx
    exact rank_lt_of_mem_drop_succ_idxOf hsort hv hx
  have hdecomp := decompose_at_idxOf order hv
  unfold listAfter
  conv_lhs => rw [← hdecomp]
  simp only [List.filter_append, List.filter_cons]
  have htake : (order.take (order.idxOf v)).filter (fun u => decide (rank v < rank u)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx
    simp [hpre x hx]
  have hdrop : (order.drop (order.idxOf v + 1)).filter (fun u => decide (rank v < rank u)) =
      order.drop (order.idxOf v + 1) := by
    apply List.filter_eq_self.mpr
    intro x hx
    simp [hpost x hx]
  simp [htake, hdrop]

/-- A strict sorted order splits at any member into its before and after parts. -/
theorem order_eq_listBefore_append_listAfter {rank : V → ℕ} {order : List V} {v : V}
    (hsort : order.Pairwise (fun a b => rank a < rank b)) (hv : v ∈ order) :
    order = listBefore rank v order ++ v :: listAfter rank v order := by
  rw [listBefore_eq_take_idxOf hsort hv, listAfter_eq_drop_idxOf hsort hv]
  exact (decompose_at_idxOf order hv).symm

end
end PaperB.L20.S2
