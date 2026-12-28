import L20Defs
import S1Law
import S2Identity
import S4Moment
import S6
import S7
import S3Interface
import H1_S5Proof

/-!
# Paper B, Theorem L: the skeleton

All seven formerly open steps are proved in their modules. `theorem_L` is assembled from them.
Definitions may not be changed. A lemma statement may only be changed if it is wrong or not usable;
then the coordinator records why, and `theorem_L` must still compile.
-/

open Finset
open scoped BigOperators
open PaperB.LemmaT

noncomputable section
namespace PaperB.L20

/-! ## Definitions (fixed) -/

/-! ## The open steps -/

/-- S1. The process gives a probability distribution on independent sets. -/
lemma S1_law (E : Finset (Finset (Fin n))) (r d : ℕ) (σ : Equiv.Perm (Fin n)) (hr : 2 ≤ r)
    (hE : Ordered E r d σ) (α ρ : ℝ) (hα : 0 < α) (hαρ : α ≤ ρ) (hρ : ρ < 1) (v : Fin n) :
    (∀ I, 0 ≤ law E σ α ρ v I) ∧ (∑ I, law E σ α ρ v I = 1) ∧
    (∀ I, law E σ α ρ v I ≠ 0 → ∀ e ∈ E, ¬ e ⊆ I) ∧
    (∀ (v' : Fin n) (I), law E σ α ρ v' I = law E σ α ρ v I) := by
  exact S1_law_proof E r d σ hr hE α ρ hα hαρ hρ v

/-- S2. The identity (1): the change to the modified process. -/
lemma S2_identity (E : Finset (Finset (Fin n))) (r d : ℕ) (σ : Equiv.Perm (Fin n)) (hr : 2 ≤ r)
    (hE : Ordered E r d σ) (α ρ : ℝ) (hα : 0 < α) (hαρ : α ≤ ρ) (hρ : ρ < 1) (v : Fin n) :
    ∑ I with v ∈ I, law E σ α ρ v I =
      (proc E σ v true).expectation ρ
        (fun s => Real.exp (-Y E σ v ρ s) * min ρ (α * Real.exp (Y E σ v ρ s)))
        (before σ v) (initial α) := by
  exact S2_identity_proof E r d σ hr hE α ρ hα hαρ hρ v

/-- S3. The charge recursion (6). -/
lemma S3_recursion (E : Finset (Finset (Fin n))) (r d : ℕ) (σ : Equiv.Perm (Fin n)) (hr : 2 ≤ r)
    (hE : Ordered E r d σ) (α ρ : ℝ) (hα : 0 < α) (hαρ : α ≤ ρ) (hρ : ρ ≤ 1 / 2)
    (v : Fin n) (md : Bool) (N : ℕ) (hN : 1 ≤ N) :
    F E σ v md α ρ N ≤ recRHS r d α ρ (F E σ v md α ρ) N := by
  exact S3_recursion_from_parts E r d σ hr hE α ρ hα hαρ hρ v md N hN

/-- S4. The moment bound from a bound on `F`. -/
lemma S4_moment (E : Finset (Finset (Fin n))) (r d : ℕ) (σ : Equiv.Perm (Fin n)) (hr : 2 ≤ r)
    (hE : Ordered E r d σ) (α ρ : ℝ) (hα : 0 < α) (hαρ : α ≤ ρ) (hρ : ρ ≤ 1 / 2)
    (v : Fin n) (m : ℕ) (M : ℝ) (hM : 1 ≤ M)
    (hF : ∀ N, 1 ≤ N → N ≤ r * m → F E σ v true α ρ N ≤ M) :
    (proc E σ v true).expectation ρ (fun s => Y E σ v ρ s ^ m) (before σ v) (initial α) ≤
      M * (-Real.log (1 - ρ) / ρ) ^ m * ∏ j ∈ range m, ((d : ℝ) * α ^ r + j * ρ) := by
  exact S4.S4_moment_proof E r d σ hr hE α ρ hα hαρ hρ v m M hM hF

/-- S5. Pure analysis: choice of `θ`, iteration, and the limits. Nothing about hypergraphs. -/
lemma S5_analysis (r : ℕ) (hr : 2 ≤ r) (a : ℝ) (ha : 0 < a)
    (hac : a < PaperB.AllLinear.N3.criticalA r) (δ : ℝ) (hδ : 0 < δ) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∃ (α ρ : ℝ) (m : ℕ),
      0 < α ∧ α < ρ ∧ ρ ≤ 1 / 2 ∧ 1 ≤ m ∧
      α⁻¹ = ((d : ℝ) / (a * Real.log d)) ^ (1 / (r : ℝ)) ∧
      (∀ G : ℕ → ℝ, (∀ N, 0 ≤ G N) → (∀ N, G N ≤ (ρ / α) ^ N) →
        (∀ N, 1 ≤ N → G N ≤ recRHS r d α ρ G N) → ∀ N, 1 ≤ N → N ≤ r * m → G N ≤ 2) ∧
      (1 + δ)⁻¹ ≤ 1 - 2 * (-Real.log (1 - ρ) / ρ) ^ m *
        (∏ j ∈ range m, ((d : ℝ) * α ^ r + j * ρ)) / Real.log (ρ / α) ^ m := by
  exact H1_S5_analysis_proof r hr a ha hac δ hδ

/-- S6. `0 ≤ F(N) ≤ (ρ/α)^N` (Lemma T, already proved in `LemmaT.lean`, moved to `F`). -/
lemma S6_F_bounds (E : Finset (Finset (Fin n))) (σ : Equiv.Perm (Fin n)) (α ρ : ℝ) (hα : 0 < α)
    (hαρ : α ≤ ρ) (hρ : ρ < 1) (v : Fin n) (md : Bool) (N : ℕ) :
    0 ≤ F E σ v md α ρ N ∧ F E σ v md α ρ N ≤ (ρ / α) ^ N := by
  exact S6_F_bounds_proof E σ α ρ hα hαρ hρ v md N

/-- S7. Markov's inequality (2). -/
lemma S7_markov (E : Finset (Finset (Fin n))) (σ : Equiv.Perm (Fin n)) (α ρ : ℝ) (hα : 0 < α)
    (hαρ : α < ρ) (hρ : ρ < 1) (v : Fin n) (m : ℕ) (hm : 1 ≤ m) :
    α * (1 - (proc E σ v true).expectation ρ (fun s => Y E σ v ρ s ^ m) (before σ v) (initial α) /
        Real.log (ρ / α) ^ m) ≤
      (proc E σ v true).expectation ρ
        (fun s => Real.exp (-Y E σ v ρ s) * min ρ (α * Real.exp (Y E σ v ρ s)))
        (before σ v) (initial α) := by
  exact S7_markov_proof E σ α ρ hα hαρ hρ v m hm

/-! ## Assembly (proved from S1 to S7) -/

theorem penultimate (r : ℕ) (hr : 2 ≤ r) (a : ℝ) (ha : 0 < a)
    (hac : a < PaperB.AllLinear.N3.criticalA r) (δ : ℝ) (hδ : 0 < δ) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ (n : ℕ) (E : Finset (Finset (Fin n))),
      PaperB.AllLinear.N3.InLinear E r d →
        PaperB.AllLinear.N3.FracChromLE E ((1 + δ) *
          (((d : ℝ) / (a * Real.log d)) ^ (1 / (r : ℝ)))) := by
  obtain ⟨d₀, h₀⟩ := S5_analysis r hr a ha hac δ hδ
  refine ⟨d₀, fun d hd n E hE => ?_⟩
  obtain ⟨α, ρ, m, hα, hαρ, hρ, hm, hαinv, hiter, hfin⟩ := h₀ d hd
  obtain ⟨σ, hσ⟩ := hE.degenerate
  have hO : Ordered E r d σ := ⟨hE.uniform, hE.linear, hσ⟩
  have hρ1 : ρ < 1 := by linarith
  have hκ : (1 + δ) * (((d : ℝ) / (a * Real.log d)) ^ (1 / (r : ℝ))) = (α * (1 + δ)⁻¹)⁻¹ := by
    rw [← hαinv, mul_inv, inv_inv, mul_comm]
  rw [hκ]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    refine ⟨fun _ => 1, fun _ => zero_le_one, by simp, ?_, fun v => v.elim0⟩
    intro I _ e he
    have h1 := hE.uniform e he
    have h2 : e.card = 0 := by rw [Finset.card_eq_zero]; exact Subsingleton.elim _ _
    omega
  · let v₀ : Fin n := ⟨0, hn⟩
    obtain ⟨h0, h1, hind, hsame⟩ := S1_law E r d σ hr hO α ρ hα hαρ.le hρ1 v₀
    refine PaperB.AllLinear.N3.fracChromLE_of_hitting h0 h1 hind fun v => ?_
    have hFv : ∀ N, 1 ≤ N → N ≤ r * m → F E σ v true α ρ N ≤ 2 :=
      hiter (F E σ v true α ρ)
        (fun N => (S6_F_bounds E σ α ρ hα hαρ.le hρ1 v true N).1)
        (fun N => (S6_F_bounds E σ α ρ hα hαρ.le hρ1 v true N).2)
        (fun N hN => S3_recursion E r d σ hr hO α ρ hα hαρ.le hρ v true N hN)
    have hmom := S4_moment E r d σ hr hO α ρ hα hαρ.le hρ v m 2 (by norm_num) hFv
    have hmar := S7_markov E σ α ρ hα hαρ hρ1 v m hm
    have hid := S2_identity E r d σ hr hO α ρ hα hαρ.le hρ1 v
    have hL : 0 < Real.log (ρ / α) := Real.log_pos ((one_lt_div hα).mpr hαρ)
    have hdiv := div_le_div_of_nonneg_right hmom (pow_pos hL m).le
    calc α * (1 + δ)⁻¹ ≤ _ := mul_le_mul_of_nonneg_left (hfin.trans (by linarith)) hα.le
      _ ≤ _ := hmar
      _ = ∑ I with v ∈ I, law E σ α ρ v I := hid.symm
      _ = ∑ I with v ∈ I, law E σ α ρ v₀ I := Finset.sum_congr rfl fun I _ => hsame v I

/-- **Theorem L**, with the fixed statement of the brief. -/
theorem theorem_L (r : ℕ) (hr : 2 ≤ r) (C : ℝ)
    (hC : (r : ℝ) * (2 * r - 1) / (r - 1) < C) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ (n : ℕ) (E : Finset (Finset (Fin n))),
      PaperB.AllLinear.N3.InLinear E r d →
      PaperB.AllLinear.N3.FracChromLE E ((C * (d / Real.log d)) ^ (1 / (r : ℝ))) :=
  PaperB.AllLinear.N3.theorem_L_of_penultimate_bound r hr
    (fun a ha hac δ hδ => penultimate r hr a ha hac δ hδ) C hC

end PaperB.L20
