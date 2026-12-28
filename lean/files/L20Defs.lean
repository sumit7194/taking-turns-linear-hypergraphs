import LemmaT
import Assembly
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Fixed definitions from `Skeleton.lean`, separated to avoid proof-module import cycles. -/

open Finset
open scoped BigOperators
open PaperB.LemmaT

noncomputable section
namespace PaperB.L20

/-- The hypergraph data with ONE fixed degeneracy order `σ`. -/
structure Ordered {n : ℕ} (E : Finset (Finset (Fin n))) (r d : ℕ) (σ : Equiv.Perm (Fin n)) : Prop where
  uniform : ∀ e ∈ E, e.card = r + 1
  linear : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → (e ∩ f).card ≤ 1
  degenerate : ∀ v : Fin n, {e : Finset (Fin n) | e ∈ E ∧ v ∈ e ∧ ∀ u ∈ e, σ u ≤ σ v}.ncard ≤ d

variable {n : ℕ}

/-- The blocks of `v`: the edges whose last vertex is `v`, without `v`. -/
def blocks (E : Finset (Finset (Fin n))) (σ : Equiv.Perm (Fin n)) (v : Fin n) :
    Finset (Finset (Fin n)) :=
  (E.filter fun e => v ∈ e ∧ ∀ u ∈ e, σ u ≤ σ v).image fun e => e.erase v

/-- The process of Section 1.1 of PROOFS.md (`md = true`: the modified process for the target `v`). -/
def proc (E : Finset (Finset (Fin n))) (σ : Equiv.Perm (Fin n)) (v : Fin n) (md : Bool) :
    Process (Fin n) where
  blocks := blocks E σ
  rank := fun u => (σ u : ℕ)
  target := v
  modified := md

/-- All vertices in the order `σ`. -/
def fullOrder (σ : Equiv.Perm (Fin n)) : List (Fin n) := (List.finRange n).map σ.symm

/-- The vertices before `v`, in the order `σ`. -/
def before (σ : Equiv.Perm (Fin n)) (v : Fin n) : List (Fin n) :=
  (fullOrder σ).filter fun u => decide (σ u < σ v)

/-- `F(N)` for one fixed hypergraph, order, target and process: the supremum of
`E[Z_t(W,K)] / α^N` over decorated sets of size `N` and times before `v`. -/
def F (E : Finset (Finset (Fin n))) (σ : Equiv.Perm (Fin n)) (v : Fin n) (md : Bool)
    (α ρ : ℝ) (N : ℕ) : ℝ :=
  sSup {y : ℝ | ∃ (W K : Finset (Fin n)) (past future : List (Fin n)),
    past ++ future = before σ v ∧ W.card = N ∧ K ⊆ W ∧ (∀ w ∈ W, σ w < σ v) ∧
    y = (proc E σ v md).expectation ρ (trackedProduct W K future) past (initial α) / α ^ N}

/-- `X_S` read from the state before `v`: a treated vertex keeps the weight it had at its own step. -/
def X (σ : Equiv.Perm (Fin n)) (ρ : ℝ) (s : State (Fin n)) (S : Finset (Fin n)) : ℝ :=
  ∑ z ∈ S.filter (fun z => (∀ y ∈ S, σ y ≤ σ z) ∧ S.erase z ⊆ s.chosen), min (s.weight z) ρ

/-- `Y` read from the state before `v`. -/
def Y (E : Finset (Finset (Fin n))) (σ : Equiv.Perm (Fin n)) (v : Fin n) (ρ : ℝ)
    (s : State (Fin n)) : ℝ :=
  ∑ S ∈ blocks E σ v, -Real.log (1 - X σ ρ s S)

/-- The probability that the output of the process is `I`. -/
def law (E : Finset (Finset (Fin n))) (σ : Equiv.Perm (Fin n)) (α ρ : ℝ) (v : Fin n)
    (I : Finset (Fin n)) : ℝ :=
  (proc E σ v false).expectation ρ (fun s => if s.chosen = I then 1 else 0)
    (fullOrder σ) (initial α)

/-- The right side of the recursion (6) of PROOFS.md, with `h = 2r-1`. -/
def recRHS (r d : ℕ) (α ρ : ℝ) (G : ℕ → ℝ) (N : ℕ) : ℝ :=
  ((1 - ρ)⁻¹) ^ (N ^ 2) * (1 + 4 * ((1 - ρ)⁻¹) ^ N *
    ((d : ℝ) * (N : ℝ) ^ 2 * α ^ (2 * r - 1) * G (N + (2 * r - 1)) +
      (N : ℝ) ^ 3 * ∑ k ∈ Ico 1 (2 * r - 1), α ^ k * G (N + k)))

end PaperB.L20
