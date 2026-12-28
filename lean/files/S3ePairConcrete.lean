import S3ePairBound
import Mathlib.Tactic.DeriveFintype

open Finset

noncomputable section
namespace PaperB.L20

variable {n : ℕ}

@[ext]
structure PairChargeData (n : ℕ) where
  x : Fin n
  w₁ : Fin n
  w₂ : Fin n
  S₁ : Finset (Fin n)
  S₂ : Finset (Fin n)
  deriving Fintype, DecidableEq

structure PairOverlapSpec {n : ℕ} (E : Finset (Finset (Fin n)))
    (σ : Equiv.Perm (Fin n)) (W : Finset (Fin n)) (c : PairChargeData n) : Prop where
  w₁_mem : c.w₁ ∈ W
  w₂_mem : c.w₂ ∈ W
  S₁_mem : c.S₁ ∈ blocks E σ c.w₁
  S₂_mem : c.S₂ ∈ blocks E σ c.w₂
  x_mem₁ : c.x ∈ c.S₁
  x_mem₂ : c.x ∈ c.S₂
  max₁ : ∀ z ∈ c.S₁, σ z ≤ σ c.x
  max₂ : ∀ z ∈ c.S₂, σ z ≤ σ c.x
  old : ∃ y ∈ W, y ∈ c.S₁.erase c.x ∪ c.S₂.erase c.x

/-- All ordered pair-charge indices having an old prerequisite, independently
of the jump `k` and of any process state. -/
def PairOverlapCharge (E : Finset (Finset (Fin n))) (σ : Equiv.Perm (Fin n))
    (W : Finset (Fin n)) : Type _ :=
  {c : PairChargeData n // PairOverlapSpec E σ W c}

noncomputable instance (E : Finset (Finset (Fin n))) (σ : Equiv.Perm (Fin n))
    (W : Finset (Fin n)) : Fintype (PairOverlapCharge E σ W) := by
  classical
  unfold PairOverlapCharge
  infer_instance

/-- The decorated set associated with a pair-charge index. -/
def pairChargeDecorated {E : Finset (Finset (Fin n))} {σ : Equiv.Perm (Fin n)}
    {W : Finset (Fin n)} (K : Finset (Fin n)) (c : PairOverlapCharge E σ W) :
    Finset (Fin n) × Finset (Fin n) :=
  (insert c.1.x (W ∪ (c.1.S₁.erase c.1.x ∪ c.1.S₂.erase c.1.x)), insert c.1.x K)

lemma card_PairOverlapCharge_le {E : Finset (Finset (Fin n))} {σ : Equiv.Perm (Fin n)}
    (hlinear : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → (e ∩ f).card ≤ 1)
    (W : Finset (Fin n)) :
    Fintype.card (PairOverlapCharge E σ W) ≤ 2 * W.card ^ 3 := by
  classical
  refine card_pair_overlap_le hlinear
    (fun c : PairOverlapCharge E σ W => c.1.x)
    (fun c => c.1.w₁) (fun c => c.1.w₂)
    (fun c => c.1.S₁) (fun c => c.1.S₂)
    (fun c => c.2.w₁_mem) (fun c => c.2.w₂_mem)
    (fun c => c.2.S₁_mem) (fun c => c.2.S₂_mem)
    (fun c => c.2.x_mem₁) (fun c => c.2.x_mem₂)
    (fun c => c.2.max₁) (fun c => c.2.max₂)
    (fun c => c.2.old) ?_
  intro i j hx hw₁ hw₂ hS₁ hS₂
  apply Subtype.ext
  exact PairChargeData.ext hx hw₁ hw₂ hS₁ hS₂

end PaperB.L20
