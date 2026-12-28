import S3aInvariant

/-! Expectation monotonicity on the reachable S3a states before a fixed suffix. -/

open Finset
open scoped BigOperators

namespace PaperB.LemmaT
noncomputable section
universe u
variable {V : Type u} [DecidableEq V]

lemma Process.expectation_mono_S3aInv (P : Process V) (ρ α : ℝ)
    (W : Finset V) (pre tail : List V) (f g : State V → ℝ)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hα₀ : 0 ≤ α) (hαρ : α ≤ ρ)
    (hnodup : (pre ++ tail).Nodup)
    (hsorted : pre.Pairwise (fun x y => P.rank x < P.rank y))
    (hW : ∀ w ∈ W, w ∈ pre ++ tail)
    (hfg : ∀ s l, S3aInv P ρ W tail [] l s → f s ≤ g s) :
    P.expectation ρ f pre (initial α) ≤ P.expectation ρ g pre (initial α) := by
  apply P.expectation_mono_inv ρ f g
    (fun ys s => ∃ l, S3aInv P ρ W tail ys l s) hρ₀ hρ₁
  · intro ys s h
    obtain ⟨l, h⟩ := h
    exact h.weight
  · intro x xs s bit h
    obtain ⟨l, h⟩ := h
    exact ⟨l + stepPenalty P W (x :: xs) s,
      S3aInv_step P ρ W tail x xs l s bit hρ₀ hρ₁ h⟩
  · intro s h
    obtain ⟨l, h⟩ := h
    exact hfg s l h
  · exact ⟨0, S3aInv_initial P ρ α W pre tail hρ₀ hα₀ hαρ hnodup hsorted hW⟩

end
end PaperB.LemmaT
