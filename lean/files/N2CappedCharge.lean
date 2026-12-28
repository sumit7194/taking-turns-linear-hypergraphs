import LemmaT
import Mathlib.Algebra.BigOperators.Ring.Finset

open Finset
open scoped BigOperators

namespace PaperB.LemmaT

noncomputable section

universe u

variable {V : Type u} [DecidableEq V]

lemma trackedProduct_nonneg (W K : Finset V) (order : List V) (s : State V)
    (hs : ∀ w, 0 ≤ s.weight w) : 0 ≤ trackedProduct W K order s := by
  classical
  apply Finset.prod_nonneg
  intro u hu
  unfold trackedFactor
  split_ifs <;> simp_all

@[simp] lemma Process.activates_self (P : Process V) (s : State V) (x : V) :
    P.activates s x x = false := by
  simp [Process.activates]

/-- Overlap-safe finite-product extension for the capped source process. -/
lemma prod_charge_extension (W R : Finset V) (x : V) (f g : V → ℝ)
    (hxW : x ∉ W) (hxR : x ∉ R)
    (hW : ∀ u ∈ W, g u = f u)
    (hnew : ∀ u ∈ R, u ∉ W → g u = 1) :
    (∏ u ∈ insert x (W ∪ R), g u) = g x * ∏ u ∈ W, f u := by
  classical
  have hx : x ∉ W ∪ R := by simp [hxW, hxR]
  rw [prod_insert hx]
  congr 1
  have hunion : W ∪ R = W ∪ (R \ W) := by
    ext u
    simp only [mem_union, mem_sdiff]
    tauto
  rw [hunion]
  have hdisj : Disjoint W (R \ W) := by
    apply Finset.disjoint_left.mpr
    intro u huW hu
    exact (mem_sdiff.mp hu).2 huW
  rw [prod_union hdisj]
  have hprodW : (∏ u ∈ W, g u) = ∏ u ∈ W, f u := prod_congr rfl hW
  have hprodR : (∏ u ∈ R \ W, g u) = 1 := by
    apply prod_eq_one
    intro u hu
    exact hnew u (mem_sdiff.mp hu).1 (mem_sdiff.mp hu).2
  rw [hprodW, hprodR, mul_one]

/-- Section 6.3's charge inequality for the exact capped process. -/
theorem trackedProduct_charge (W R K : Finset V) (xs : List V)
    (s : State V) (x : V) (q : ℝ)
    (hxW : x ∉ W) (hxR : x ∉ R) (hq : q ≤ s.weight x)
    (huntreated : ∀ u ∈ R, u ∉ W → u ∉ xs)
    (hunmarked : ∀ u ∈ R, u ∉ W → u ∉ K)
    (hchosen : ∀ u ∈ R, u ∉ W → u ∈ s.chosen)
    (hZ : 0 ≤ trackedProduct W K (x :: xs) s) :
    q * trackedProduct W K (x :: xs) s ≤
      trackedProduct (insert x (W ∪ R)) (insert x K) (x :: xs) s := by
  classical
  let f : V → ℝ := trackedFactor K (x :: xs) s
  let g : V → ℝ := trackedFactor (insert x K) (x :: xs) s
  have hW : ∀ u ∈ W, g u = f u := by
    intro u huW
    have hux : u ≠ x := by
      intro h
      subst u
      exact hxW huW
    simp [f, g, trackedFactor, hux]
  have hnew : ∀ u ∈ R, u ∉ W → g u = 1 := by
    intro u huR huW
    have hux : u ≠ x := by
      intro h
      subst u
      exact hxR huR
    have huxs : u ∉ xs := huntreated u huR huW
    have huK : u ∉ K := hunmarked u huR huW
    have huI : u ∈ s.chosen := hchosen u huR huW
    simp [g, trackedFactor, hux, huxs, huK, huI]
  have hprod := prod_charge_extension W R x f g hxW hxR hW hnew
  have hgx : g x = s.weight x := by simp [g, trackedFactor]
  change q * (∏ u ∈ W, f u) ≤ ∏ u ∈ insert x (W ∪ R), g u
  rw [hprod, hgx]
  exact mul_le_mul_of_nonneg_right hq hZ

theorem process_q_trackedProduct_charge (P : Process V) (ρ : ℝ)
    (W R K : Finset V) (xs : List V) (s : State V) (x : V)
    (hxW : x ∉ W) (hxR : x ∉ R)
    (huntreated : ∀ u ∈ R, u ∉ W → u ∉ xs)
    (hunmarked : ∀ u ∈ R, u ∉ W → u ∉ K)
    (hchosen : ∀ u ∈ R, u ∉ W → u ∈ s.chosen)
    (hs : WeightBounded ρ s) :
    P.q ρ s x * trackedProduct W K (x :: xs) s ≤
      trackedProduct (insert x (W ∪ R)) (insert x K) (x :: xs) s := by
  apply trackedProduct_charge W R K xs s x (P.q ρ s x) hxW hxR
    (min_le_left _ _) huntreated hunmarked hchosen
  exact trackedProduct_nonneg W K (x :: xs) s (fun w => (hs w).1)

lemma charge_card_bounds (W R : Finset V) (x : V) (N : ℕ)
    (hcard : W.card = N) (hxW : x ∉ W) (hxR : x ∉ R) :
    N + 1 ≤ (insert x (W ∪ R)).card ∧
      (insert x (W ∪ R)).card ≤ N + 1 + R.card := by
  classical
  have hx : x ∉ W ∪ R := by simp [hxW, hxR]
  rw [card_insert_of_notMem hx]
  have hl := card_le_card (show W ⊆ W ∪ R from subset_union_left)
  have hu := card_union_le W R
  omega

lemma charge_card_bounds_two (W R₁ R₂ : Finset V) (x : V) (N r : ℕ)
    (hr : 2 ≤ r) (hcard : W.card = N)
    (hR₁ : R₁.card ≤ r - 1) (hR₂ : R₂.card ≤ r - 1)
    (hxW : x ∉ W) (hxR₁ : x ∉ R₁) (hxR₂ : x ∉ R₂) :
    N + 1 ≤ (insert x (W ∪ (R₁ ∪ R₂))).card ∧
      (insert x (W ∪ (R₁ ∪ R₂))).card ≤ N + (2 * r - 1) := by
  have hxR : x ∉ R₁ ∪ R₂ := by simp [hxR₁, hxR₂]
  rcases charge_card_bounds W (R₁ ∪ R₂) x N hcard hxW hxR with ⟨hlo, hhi⟩
  have hR : (R₁ ∪ R₂).card ≤ R₁.card + R₂.card := card_union_le _ _
  constructor
  · exact hlo
  · omega

end

end PaperB.LemmaT
