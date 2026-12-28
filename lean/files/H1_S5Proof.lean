import S5Iteration
import S5FinalH2

/-!
# H1 helper: assembly of the S5 analysis statement

Combines `eventually_s5_iteration` (m8) and `S5_final_inequality_eventually`
(m16) at `θ = s5Theta r a` into the exact frozen `S5_analysis` statement.
-/

open Finset Filter
open scoped BigOperators Topology

noncomputable section
namespace PaperB.L20

open PaperB.AllLinear.N3

theorem H1_S5_analysis_proof (r : ℕ) (hr : 2 ≤ r) (a : ℝ) (ha : 0 < a)
    (hac : a < PaperB.AllLinear.N3.criticalA r) (δ : ℝ) (hδ : 0 < δ) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∃ (α ρ : ℝ) (m : ℕ),
      0 < α ∧ α < ρ ∧ ρ ≤ 1 / 2 ∧ 1 ≤ m ∧
      α⁻¹ = ((d : ℝ) / (a * Real.log d)) ^ (1 / (r : ℝ)) ∧
      (∀ G : ℕ → ℝ, (∀ N, 0 ≤ G N) → (∀ N, G N ≤ (ρ / α) ^ N) →
        (∀ N, 1 ≤ N → G N ≤ recRHS r d α ρ G N) → ∀ N, 1 ≤ N → N ≤ r * m → G N ≤ 2) ∧
      (1 + δ)⁻¹ ≤ 1 - 2 * (-Real.log (1 - ρ) / ρ) ^ m *
        (∏ j ∈ range m, ((d : ℝ) * α ^ r + j * ρ)) / Real.log (ρ / α) ^ m := by
  have h1 := eventually_s5_iteration (r := r) (a := a) hr ha hac
  have h2 := S5_final_inequality_eventually (r := r) hr (a := a) (θ := s5Theta r a) ha
    (s5Theta_pos hr hac) (s5Theta_upper hr ha hac) (s5_a_lt_cap hr ha hac) hδ
  have hboth := h1.and h2
  rw [Filter.eventually_atTop] at hboth
  obtain ⟨d₀, hd₀⟩ := hboth
  refine ⟨d₀, fun d hd => ?_⟩
  obtain ⟨⟨hα, hαρ, hρhalf, hm, hαinv, hiter⟩, hfinal⟩ := hd₀ d hd
  refine ⟨alpha a r d, rho a (s5Theta r a) r d, m d,
    hα, hαρ, hρhalf, hm, hαinv, ?_, ?_⟩
  · intro G hG0 hGb hGrec N hN1 hNrm
    exact hiter G hG0 hGb hGrec N hN1 hNrm
  · exact hfinal

end PaperB.L20
