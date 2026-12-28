
import S3RawB

open Finset
open scoped BigOperators
open PaperB.LemmaT

noncomputable section
namespace PaperB.L20

variable {n : ℕ}

/-- Exact S3b interface, proved by the multiplicity-preserving raw-index sum. -/
lemma S3b_pointwise_charge_proof (E : Finset (Finset (Fin n))) (r d : ℕ)
    (σ : Equiv.Perm (Fin n)) (hE : Ordered E r d σ)
    (v : Fin n) (md : Bool) (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (N : ℕ) (W K : Finset (Fin n)) (hKW : K ⊆ W)
    (x : Fin n) (xs : List (Fin n)) (s : State (Fin n)) (hs : WeightBounded ρ s)
    (hchosen : ∀ u ∈ s.chosen, u ∉ xs)
    (hxs : ∀ y ∈ xs, (σ x : ℕ) < (σ y : ℕ)) :
    stepU (proc E σ v md) ρ W K N (x :: xs) 0 s ≤
      (1 / (1 - ρ) ^ N) *
        ∑ c ∈ S3ChargeCandidates E σ v W K x,
          trackedProduct (S3ChargeDecorated W K c).1 (S3ChargeDecorated W K c).2
            (x :: xs) s := by
  exact S3Raw_pointwise_charge E σ v md ρ hρ₀ hρ₁ N W K hKW x xs s hs hchosen hxs

end PaperB.L20
