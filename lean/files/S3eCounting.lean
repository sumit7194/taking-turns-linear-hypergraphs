import L20Defs
import Mathlib.Data.Fintype.Card

open Finset
open scoped BigOperators

noncomputable section
namespace PaperB.L20

variable {n : ℕ}

/-- Two distinct edges of a linear hypergraph are determined by any two
of their vertices. -/
lemma edge_eq_of_two_mem {E : Finset (Finset (Fin n))}
    (hlinear : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → (e ∩ f).card ≤ 1)
    {e f : Finset (Fin n)} (he : e ∈ E) (hf : f ∈ E)
    {a b : Fin n} (hae : a ∈ e) (hbe : b ∈ e)
    (haf : a ∈ f) (hbf : b ∈ f) (hab : a ≠ b) : e = f := by
  by_contra hef
  have hcard := hlinear e he f hf hef
  have hsub : {a, b} ⊆ e ∩ f := by
    intro u hu
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl <;> simp [hae, hbe, haf, hbf]
  have htwo : 2 ≤ (e ∩ f).card := by
    have := card_le_card hsub
    simpa [hab] using this
  omega

lemma mem_blocks_iff {E : Finset (Finset (Fin n))} {σ : Equiv.Perm (Fin n)}
    {v : Fin n} {S : Finset (Fin n)} :
    S ∈ blocks E σ v ↔ ∃ e ∈ E, v ∈ e ∧ (∀ u ∈ e, σ u ≤ σ v) ∧ e.erase v = S := by
  simp [blocks, and_assoc]

/-- Blocks with the same last vertex are determined by any one of their
vertices. -/
lemma block_eq_of_common_mem {E : Finset (Finset (Fin n))}
    {σ : Equiv.Perm (Fin n)}
    (hlinear : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → (e ∩ f).card ≤ 1)
    {v y : Fin n} {S T : Finset (Fin n)}
    (hS : S ∈ blocks E σ v) (hT : T ∈ blocks E σ v)
    (hyS : y ∈ S) (hyT : y ∈ T) : S = T := by
  rw [mem_blocks_iff] at hS hT
  obtain ⟨e, heE, hev, hemax, heS⟩ := hS
  obtain ⟨f, hfE, hfv, hfmax, hfT⟩ := hT
  have hye : y ∈ e.erase v := by simpa [heS] using hyS
  have hyf : y ∈ f.erase v := by simpa [hfT] using hyT
  have hyv : y ≠ v := (mem_erase.mp hye).1
  have hef : e = f := edge_eq_of_two_mem hlinear heE hfE
    (mem_of_mem_erase hye) hev (mem_of_mem_erase hyf) hfv hyv
  rw [← heS, ← hfT, hef]

/-- The vertex activating a fixed block is its unique last vertex. -/
lemma activation_vertex_unique {σ : Equiv.Perm (Fin n)} {S : Finset (Fin n)}
    {x x' : Fin n} (hx : x ∈ S) (hx' : x' ∈ S)
    (hmax : ∀ y ∈ S, σ y ≤ σ x) (hmax' : ∀ y ∈ S, σ y ≤ σ x') : x = x' := by
  apply σ.injective
  exact le_antisymm (hmax' x hx) (hmax x' hx')

/-- Recover the two blocks and the activating vertex from an old prerequisite
in the first block. -/
lemma overlap_recovery {E : Finset (Finset (Fin n))} {σ : Equiv.Perm (Fin n)}
    (hlinear : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → (e ∩ f).card ≤ 1)
    {w₁ w₂ w₁' w₂' y : Fin n} {x x' : Fin n}
    {S₁ S₂ S₁' S₂' : Finset (Fin n)}
    (hw : w₁ = w₁') (hw₂ : w₂ = w₂')
    (hS₁ : S₁ ∈ blocks E σ w₁) (hS₁' : S₁' ∈ blocks E σ w₁')
    (hS₂ : S₂ ∈ blocks E σ w₂) (hS₂' : S₂' ∈ blocks E σ w₂')
    (hy₁ : y ∈ S₁) (hy₁' : y ∈ S₁')
    (hx₁ : x ∈ S₁) (hx₁' : x' ∈ S₁')
    (hx₂ : x ∈ S₂) (hx₂' : x' ∈ S₂')
    (hmax₁ : ∀ z ∈ S₁, σ z ≤ σ x) (hmax₁' : ∀ z ∈ S₁', σ z ≤ σ x')
    (hmax₂ : ∀ z ∈ S₂, σ z ≤ σ x) (hmax₂' : ∀ z ∈ S₂', σ z ≤ σ x') :
    x = x' ∧ S₁ = S₁' ∧ S₂ = S₂' := by
  subst w₁'
  subst w₂'
  have hS : S₁ = S₁' := block_eq_of_common_mem hlinear hS₁ hS₁' hy₁ hy₁'
  subst S₁'
  have hx : x = x' := activation_vertex_unique hx₁ hx₁' hmax₁ hmax₁'
  subst x'
  exact ⟨rfl, rfl, block_eq_of_common_mem hlinear hS₂ hS₂' hx₂ hx₂'⟩

end PaperB.L20
