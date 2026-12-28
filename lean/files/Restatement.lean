import Skeleton
/-! An independent restatement of Theorem 1 in plain Mathlib terms, derived from `theorem_L`.
It uses none of the definitions `InLinear` and `FracChromLE`, so a reader can check the meaning from this file alone.
Written by an AI session (Claude) that wrote neither the paper nor the proof. -/
open Finset
theorem bridge_theorem1 (r : ℕ) (hr : 2 ≤ r) (C : ℝ) (hC : (r : ℝ) * (2 * (r : ℝ) - 1) / ((r : ℝ) - 1) < C) :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ (n : ℕ) (E : Finset (Finset (Fin n))),
      (∀ e ∈ E, e.card = r + 1) →
      (∀ e ∈ E, ∀ f ∈ E, e ≠ f → (e ∩ f).card ≤ 1) →
      (∃ σ : Fin n → ℕ, Function.Injective σ ∧ ∀ v : Fin n, ∀ T : Finset (Finset (Fin n)),
          (∀ e ∈ T, e ∈ E ∧ v ∈ e ∧ ∀ u ∈ e, σ u ≤ σ v) → T.card ≤ d) →
      ∃ w : Finset (Fin n) → ℝ, (∀ I, 0 ≤ w I) ∧ (∑ I, w I = 1) ∧
        (∀ I, 0 < w I → ∀ e ∈ E, ∃ x ∈ e, x ∉ I) ∧
        (∀ v : Fin n, 1 / ((C * (d : ℝ) / Real.log (d : ℝ)) ^ ((1 : ℝ) / (r : ℝ))) ≤ ∑ I ∈ Finset.univ.filter (fun I => v ∈ I), w I) := by
  obtain ⟨d₀, h⟩ := PaperB.L20.theorem_L r hr C hC
  refine ⟨d₀, fun d hd n E h1 h2 h3 => ?_⟩
  obtain ⟨σ, hσ, h4⟩ := h3
  classical
  -- turn an injective ranking into a permutation with the same order
  let T : Finset ℕ := Finset.univ.image σ
  have hT : T.card = n := by rw [Finset.card_image_of_injective _ hσ]; simp
  let iso := T.orderIsoOfFin hT
  have hm : ∀ v, σ v ∈ T := fun v => Finset.mem_image_of_mem _ (Finset.mem_univ v)
  let τ : Fin n → Fin n := fun v => iso.symm ⟨σ v, hm v⟩
  have hle : ∀ u v, τ u ≤ τ v ↔ σ u ≤ σ v := by
    intro u v; simp only [τ, OrderIso.le_iff_le]; exact Iff.rfl
  have hinj : Function.Injective τ := fun u v huv =>
    hσ (le_antisymm ((hle u v).1 huv.le) ((hle v u).1 huv.ge))
  let π : Equiv.Perm (Fin n) := Equiv.ofBijective τ (Finite.injective_iff_bijective.1 hinj)
  have hE : PaperB.AllLinear.N3.InLinear E r d := by
    refine ⟨h1, h2, π, fun v => ?_⟩
    have := h4 v (E.filter fun e => v ∈ e ∧ ∀ u ∈ e, σ u ≤ σ v) (by
      intro e he; simpa [Finset.mem_filter] using he)
    refine le_trans (le_of_eq ?_) this
    rw [← Set.ncard_coe_finset]
    congr 1
    ext e
    simp only [Set.mem_ofPred_eq, Finset.coe_filter]
    exact and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun u _ => hle u v
  obtain ⟨w, a, b, c, e⟩ := h d hd n E hE
  refine ⟨w, a, b, fun I hI f hf => Finset.not_subset.1 (c I hI.ne' f hf), fun v => ?_⟩
  have := e v
  rwa [← mul_div_assoc] at this
#print axioms bridge_theorem1
