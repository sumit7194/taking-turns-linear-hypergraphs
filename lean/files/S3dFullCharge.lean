import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Elementary counting facts for full charges

These lemmas are purely combinatorial and do not depend on the process.  In a
linear hypergraph two distinct vertices determine an edge.  In a fixed vertex
order, an edge with a prescribed last vertex also determines its activation
time (the second-last vertex).
-/

open Finset
open scoped BigOperators

namespace PaperB.L20

variable {V : Type*} [DecidableEq V]

lemma S3d_edge_eq_of_two_mem {E : Finset (Finset V)} {e f : Finset V} {x y : V}
    (hlinear : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → (e ∩ f).card ≤ 1)
    (he : e ∈ E) (hf : f ∈ E) (hxe : x ∈ e) (hxf : x ∈ f)
    (hye : y ∈ e) (hyf : y ∈ f) (hxy : x ≠ y) : e = f := by
  classical
  by_contra hef
  have hsub : ({x, y} : Finset V) ⊆ e ∩ f := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl <;> simp [hxe, hxf, hye, hyf]
  have hcard := card_le_card hsub
  have htwo : ({x, y} : Finset V).card = 2 := by simp [hxy]
  have hcap := hlinear e he f hf hef
  omega

lemma activation_time_unique {V : Type*} (rank : V → ℕ)
    (hrank : Function.Injective rank) {S : Finset V} {x x' : V}
    (hx : x ∈ S) (hx' : x' ∈ S)
    (hxmax : ∀ y ∈ S, rank y ≤ rank x) (hx'max : ∀ y ∈ S, rank y ≤ rank x') :
    x = x' := by
  apply hrank
  exact le_antisymm (hx'max x hx) (hxmax x' hx')

/-- The number of block-decorated ordered pairs of vertices of `W`. -/
lemma card_pairChargeIndex_le (W : Finset V) (B : V → Finset (Finset V)) (d N : ℕ)
    (hW : W.card = N) (hB : ∀ w ∈ W, (B w).card ≤ d) :
    (W.sigma fun w => (B w).product W).card ≤ d * N ^ 2 := by
  classical
  calc
    (W.sigma fun w => (B w).product W).card =
        ∑ w ∈ W, ((B w).product W).card := by simp
    _ = ∑ w ∈ W, (B w).card * W.card := by simp [card_product]
    _ ≤ ∑ _w ∈ W, d * N := by
      apply sum_le_sum
      intro w hw
      exact Nat.mul_le_mul (hB w hw) (le_of_eq hW)
    _ = d * N ^ 2 := by
      simp [hW, pow_two, Nat.mul_left_comm]

/-- A family of pair charges parametrized by a block and an ordered pair of
vertices of `W` has at most `d * N^2` elements.  No injectivity of the charge
constructor is needed: surjectivity onto the charges suffices. -/
lemma card_pairCharges_le_of_surjOn {α : Type*} [DecidableEq α]
    (W : Finset V) (B : V → Finset (Finset V)) (d N : ℕ)
    (hW : W.card = N) (hB : ∀ w ∈ W, (B w).card ≤ d)
    (charges : Finset α) (f : (Σ w : V, Finset V × V) → α)
    (hsurj : Set.SurjOn f
      ↑(W.sigma fun w => (B w).product W) ↑charges) :
    charges.card ≤ d * N ^ 2 := by
  exact (card_le_card_of_surjOn f hsurj).trans (card_pairChargeIndex_le W B d N hW hB)

/-- The number of block-decorated single vertices of `W`. -/
lemma card_targetChargeIndex_le (W : Finset V) (B : V → Finset (Finset V)) (d N : ℕ)
    (hW : W.card = N) (hB : ∀ w ∈ W, (B w).card ≤ d) :
    (W.sigma B).card ≤ d * N := by
  classical
  calc
    (W.sigma B).card = ∑ w ∈ W, (B w).card := by simp
    _ ≤ ∑ _w ∈ W, d := by
      apply sum_le_sum
      intro w hw
      exact hB w hw
    _ = d * N := by simp [hW, Nat.mul_comm]

/-- The analogous count for target charges, which need only one vertex of `W`
and one of its blocks. -/
lemma card_targetCharges_le_of_surjOn {α : Type*} [DecidableEq α]
    (W : Finset V) (B : V → Finset (Finset V)) (d N : ℕ)
    (hW : W.card = N) (hB : ∀ w ∈ W, (B w).card ≤ d)
    (charges : Finset α) (f : (Σ w : V, Finset V) → α)
    (hsurj : Set.SurjOn f ↑(W.sigma B) ↑charges) :
    charges.card ≤ d * N := by
  exact (card_le_card_of_surjOn f hsurj).trans (card_targetChargeIndex_le W B d N hW hB)

end PaperB.L20
