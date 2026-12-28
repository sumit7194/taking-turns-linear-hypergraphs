import L20Defs
import S3ePairConcrete
import S3eTargetConcrete

/-! Structural charge candidates and their weighted finite families for S3. -/

open Finset
open scoped BigOperators
open PaperB.LemmaT

noncomputable section
namespace PaperB.L20

variable {n : ℕ}

/-- A structural ordered-pair charge at `x`.  The two blocks contain `x` as
their last vertex; the prerequisite sets are the blocks with `x` erased. -/
def S3PairCandidate (E : Finset (Finset (Fin n))) (σ : Equiv.Perm (Fin n))
    (W K : Finset (Fin n)) (x : Fin n) (c : Finset (Fin n) × Finset (Fin n)) : Prop :=
  c.2 = insert x K ∧ x ∉ W ∧
    ∃ w ∈ W, ∃ w' ∈ W, w ≠ w' ∧
      ∃ S ∈ blocks E σ w, ∃ T ∈ blocks E σ w',
        x ∈ S ∧ x ∈ T ∧
        (∀ y ∈ S, (σ y : ℕ) ≤ (σ x : ℕ)) ∧
        (∀ y ∈ T, (σ y : ℕ) ≤ (σ x : ℕ)) ∧
        c.1 = insert x (W ∪ (S.erase x ∪ T.erase x))

/-- A structural target charge at `x`: one tracked activated vertex and one
block of the target. -/
def S3TargetCandidate (E : Finset (Finset (Fin n))) (σ : Equiv.Perm (Fin n))
    (v : Fin n) (W K : Finset (Fin n)) (x : Fin n)
    (c : Finset (Fin n) × Finset (Fin n)) : Prop :=
  c.2 = insert x K ∧ x ∉ W ∧
    ∃ w ∈ W, ∃ S ∈ blocks E σ w, ∃ T ∈ blocks E σ v,
      x ∈ S ∧ x ∈ T ∧
      (∀ y ∈ S, (σ y : ℕ) ≤ (σ x : ℕ)) ∧
      (∀ y ∈ T, (σ y : ℕ) ≤ (σ x : ℕ)) ∧
      c.1 = insert x (W ∪ (S.erase x ∪ T.erase x))

def S3ChargeCandidate (E : Finset (Finset (Fin n))) (σ : Equiv.Perm (Fin n))
    (v : Fin n) (W K : Finset (Fin n)) (x : Fin n)
    (c : Finset (Fin n) × Finset (Fin n)) : Prop :=
  S3PairCandidate E σ W K x c ∨ S3TargetCandidate E σ v W K x c

/-- Raw charge indices.  Unlike a decorated output, these retain the ordered
pair/target witness and therefore preserve charge multiplicity. -/
abbrev S3ChargeRaw (n : ℕ) := PairChargeData n ⊕ TargetChargeData n

def S3RawPairCandidate (E : Finset (Finset (Fin n))) (σ : Equiv.Perm (Fin n))
    (W : Finset (Fin n)) (x : Fin n) (c : PairChargeData n) : Prop :=
  c.x = x ∧ x ∉ W ∧ c.w₁ ∈ W ∧ c.w₂ ∈ W ∧ c.w₁ ≠ c.w₂ ∧
    c.S₁ ∈ blocks E σ c.w₁ ∧ c.S₂ ∈ blocks E σ c.w₂ ∧
    x ∈ c.S₁ ∧ x ∈ c.S₂ ∧
    (∀ y ∈ c.S₁, (σ y : ℕ) ≤ (σ x : ℕ)) ∧
    (∀ y ∈ c.S₂, (σ y : ℕ) ≤ (σ x : ℕ))

def S3RawTargetCandidate (E : Finset (Finset (Fin n))) (σ : Equiv.Perm (Fin n))
    (v : Fin n) (W : Finset (Fin n)) (x : Fin n) (c : TargetChargeData n) : Prop :=
  c.x = x ∧ x ∉ W ∧ c.w ∈ W ∧ c.S ∈ blocks E σ c.w ∧ c.T ∈ blocks E σ v ∧
    x ∈ c.S ∧ x ∈ c.T ∧
    (∀ y ∈ c.S, (σ y : ℕ) ≤ (σ x : ℕ)) ∧
    (∀ y ∈ c.T, (σ y : ℕ) ≤ (σ x : ℕ))

def S3RawChargeCandidate (E : Finset (Finset (Fin n))) (σ : Equiv.Perm (Fin n))
    (v : Fin n) (W : Finset (Fin n)) (x : Fin n) (c : S3ChargeRaw n) : Prop :=
  match c with
  | Sum.inl p => S3RawPairCandidate E σ W x p
  | Sum.inr t => S3RawTargetCandidate E σ v W x t

/-- The decorated output of an indexed charge. -/
def S3ChargeDecorated (W K : Finset (Fin n)) (c : S3ChargeRaw n) :
    Finset (Fin n) × Finset (Fin n) :=
  match c with
  | Sum.inl p =>
      (insert p.x (W ∪ (p.S₁.erase p.x ∪ p.S₂.erase p.x)), insert p.x K)
  | Sum.inr t =>
      (insert t.x (W ∪ (t.S.erase t.x ∪ t.T.erase t.x)), insert t.x K)

/-- All indexed structural charges at `x`. -/
noncomputable def S3ChargeCandidates (E : Finset (Finset (Fin n)))
    (σ : Equiv.Perm (Fin n)) (v : Fin n) (W K : Finset (Fin n)) (x : Fin n) :
    Finset (S3ChargeRaw n) := by
  classical
  exact Finset.univ.filter fun c => S3RawChargeCandidate E σ v W x c

/-- Indexed structural charges of one exact decorated size. -/
noncomputable def S3ChargesAt (E : Finset (Finset (Fin n)))
    (σ : Equiv.Perm (Fin n)) (v : Fin n) (W K : Finset (Fin n)) (x : Fin n) (j : ℕ) :=
  (S3ChargeCandidates E σ v W K x).filter fun c => (S3ChargeDecorated W K c).1.card = j

/-- Normalized expected mass, summed over indexed charges (not outputs). -/
noncomputable def S3ChargeMass (E : Finset (Finset (Fin n)))
    (σ : Equiv.Perm (Fin n)) (v : Fin n) (md : Bool) (α ρ : ℝ)
    (G : ℕ → ℝ) (W K : Finset (Fin n)) (x : Fin n) (j : ℕ) : ℝ :=
  ∑ _c ∈ S3ChargesAt E σ v W K x j, α ^ j * G j

end PaperB.L20
