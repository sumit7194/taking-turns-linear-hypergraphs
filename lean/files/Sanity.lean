import Assembly
/-! Sanity checks of the two definitions. -/
open Finset PaperB.AllLinear.N3
namespace Sanity

/-- Two triples sharing one vertex. -/
def E₂ : Finset (Finset (Fin 5)) := {{0, 1, 4}, {2, 3, 4}}

/-- The hypothesis of the theorem can be met: `E₂` is 3-uniform, linear and 2-degenerate. -/
theorem inLinear_E₂ : InLinear E₂ 2 2 where
  uniform := by decide
  linear := by decide
  degenerate := ⟨Equiv.refl _, fun v => by
    refine (Set.ncard_le_ncard (t := (E₂ : Set (Finset (Fin 5)))) (fun e he => he.1) (Finset.finite_toSet _)).trans ?_
    rw [Set.ncard_coe_finset]; decide⟩

/-- Two edges that share two vertices are NOT allowed. -/
theorem not_linear : ¬ InLinear ({{0, 1, 2}, {0, 1, 3}} : Finset (Finset (Fin 4))) 2 2 := by
  intro h
  exact absurd (h.linear {0, 1, 2} (by decide) {0, 1, 3} (by decide) (by decide)) (by decide)

/-- The conclusion is not empty: with at least one edge, no value below or equal to `1` is possible
for a hypergraph with one edge, because the edge would be contained in the random set surely. -/
theorem fracChrom_gt_one {n : ℕ} {E : Finset (Finset (Fin n))} {e : Finset (Fin n)} (he : e ∈ E)
    {κ : ℝ} (hκ : 0 < κ) (h : FracChromLE E κ) : 1 < κ := by
  obtain ⟨w, h0, h1, hind, hv⟩ := h
  by_contra hle
  rw [not_lt] at hle
  have hone : (1 : ℝ) ≤ 1 / κ := by rw [le_div_iff₀ hκ]; linarith
  -- some set has positive weight
  obtain ⟨I, hI⟩ : ∃ I, w I ≠ 0 := by
    by_contra hc
    push_neg at hc
    simp [hc] at h1
  obtain ⟨v, hve, hvI⟩ := Finset.not_subset.mp (hind I hI e he)
  have hlt : ∑ J with v ∈ J, w J < ∑ J, w J := by
    apply Finset.sum_lt_sum_of_subset (i := I) (Finset.filter_subset _ _) (Finset.mem_univ _)
    · simp [hvI]
    · exact lt_of_le_of_ne (h0 I) (Ne.symm hI)
    · intro j _ _; exact h0 j
  linarith [hv v]
end Sanity
#print axioms Sanity.inLinear_E₂
#print axioms Sanity.fracChrom_gt_one
