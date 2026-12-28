import S3eTargetBound
import Mathlib.Tactic.DeriveFintype

open Finset

noncomputable section
namespace PaperB.L20

variable {n : ℕ}

@[ext]
structure TargetChargeData (n : ℕ) where
  x : Fin n
  w : Fin n
  S : Finset (Fin n)
  T : Finset (Fin n)
  deriving Fintype, DecidableEq

structure TargetOverlapSpec {n : ℕ} (E : Finset (Finset (Fin n)))
    (σ : Equiv.Perm (Fin n)) (W : Finset (Fin n)) (v : Fin n)
    (c : TargetChargeData n) : Prop where
  w_mem : c.w ∈ W
  S_mem : c.S ∈ blocks E σ c.w
  T_mem : c.T ∈ blocks E σ v
  x_memS : c.x ∈ c.S
  x_memT : c.x ∈ c.T
  maxS : ∀ z ∈ c.S, σ z ≤ σ c.x
  maxT : ∀ z ∈ c.T, σ z ≤ σ c.x
  old : ∃ y ∈ W, y ∈ c.S.erase c.x ∪ c.T.erase c.x

/-- All target-charge indices having an old prerequisite, independently of
the jump `k` and of any process state. -/
def TargetOverlapCharge (E : Finset (Finset (Fin n))) (σ : Equiv.Perm (Fin n))
    (W : Finset (Fin n)) (v : Fin n) : Type _ :=
  {c : TargetChargeData n // TargetOverlapSpec E σ W v c}

noncomputable instance (E : Finset (Finset (Fin n))) (σ : Equiv.Perm (Fin n))
    (W : Finset (Fin n)) (v : Fin n) : Fintype (TargetOverlapCharge E σ W v) := by
  classical
  unfold TargetOverlapCharge
  infer_instance

/-- The decorated set associated with a target-charge index. -/
def targetChargeDecorated {E : Finset (Finset (Fin n))} {σ : Equiv.Perm (Fin n)}
    {W : Finset (Fin n)} {v : Fin n} (K : Finset (Fin n))
    (c : TargetOverlapCharge E σ W v) : Finset (Fin n) × Finset (Fin n) :=
  (insert c.1.x (W ∪ (c.1.S.erase c.1.x ∪ c.1.T.erase c.1.x)), insert c.1.x K)

lemma card_TargetOverlapCharge_le {E : Finset (Finset (Fin n))} {σ : Equiv.Perm (Fin n)}
    (hlinear : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → (e ∩ f).card ≤ 1)
    (W : Finset (Fin n)) (v : Fin n) :
    Fintype.card (TargetOverlapCharge E σ W v) ≤ 2 * W.card ^ 2 := by
  classical
  refine card_target_overlap_le hlinear
    (fun c : TargetOverlapCharge E σ W v => c.1.x)
    (fun c => c.1.w) (fun c => c.1.S) (fun c => c.1.T)
    (fun c => c.2.w_mem) (fun c => c.2.S_mem) (fun c => c.2.T_mem)
    (fun c => c.2.x_memS) (fun c => c.2.x_memT)
    (fun c => c.2.maxS) (fun c => c.2.maxT)
    (fun c => c.2.old) ?_
  intro i j hx hw hS hT
  apply Subtype.ext
  exact TargetChargeData.ext hx hw hS hT

end PaperB.L20
