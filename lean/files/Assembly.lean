import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Powerset

set_option maxHeartbeats 800000

open Finset

noncomputable section

namespace PaperB.AllLinear.N3

/-- (r+1)-uniform, linear, d-degenerate. Nothing is assumed about short cycles. -/
structure InLinear {n : ℕ} (E : Finset (Finset (Fin n))) (r d : ℕ) : Prop where
  uniform : ∀ e ∈ E, e.card = r + 1
  linear : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → (e ∩ f).card ≤ 1
  degenerate : ∃ σ : Equiv.Perm (Fin n), ∀ v : Fin n,
    {e : Finset (Fin n) | e ∈ E ∧ v ∈ e ∧ ∀ u ∈ e, σ u ≤ σ v}.ncard ≤ d

/-- A random independent set hitting every vertex with probability at least `1/κ`. -/
def FracChromLE {n : ℕ} (E : Finset (Finset (Fin n))) (κ : ℝ) : Prop :=
  ∃ w : Finset (Fin n) → ℝ, (∀ I, 0 ≤ w I) ∧ (∑ I, w I = 1) ∧
    (∀ I, w I ≠ 0 → ∀ e ∈ E, ¬ e ⊆ I) ∧ ∀ v : Fin n, 1 / κ ≤ ∑ I with v ∈ I, w I

/-- `criticalA r` is `c₀ = (1-r/(2r-1))/r` in Section 6.5. -/
noncomputable def criticalA (r : ℕ) : ℝ :=
  ((r : ℝ) - 1) / ((r : ℝ) * (2 * (r : ℝ) - 1))

/-- The open lower bound for `C` in the fixed statement of `theorem_L`. -/
noncomputable def threshold (r : ℕ) : ℝ :=
  (r : ℝ) * (2 * (r : ℝ) - 1) / ((r : ℝ) - 1)

lemma criticalA_pos {r : ℕ} (hr : 2 ≤ r) : 0 < criticalA r := by
  have hrR : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr0 : 0 < (r : ℝ) := by linarith
  have hh : 0 < 2 * (r : ℝ) - 1 := by linarith
  exact div_pos (by linarith) (mul_pos hr0 hh)

lemma threshold_pos {r : ℕ} (hr : 2 ≤ r) : 0 < threshold r := by
  have hrR : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr0 : 0 < (r : ℝ) := by linarith
  have hh : 0 < 2 * (r : ℝ) - 1 := by linarith
  exact div_pos (mul_pos hr0 hh) (by linarith)

lemma threshold_eq_inv_criticalA {r : ℕ} (hr : 2 ≤ r) :
    threshold r = 1 / criticalA r := by
  have hrR : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr0 : 0 < (r : ℝ) := by linarith
  have hh : 0 < 2 * (r : ℝ) - 1 := by linarith
  rw [threshold, criticalA]
  field_simp [hr0.ne', hh.ne']

/-- Monotonicity of the fixed fractional-colouring predicate.  This is the
corresponding elementary assembly lemma from `16_paper_B_lean/checks/L7`. -/
lemma fracChromLE_mono {n : ℕ} {E : Finset (Finset (Fin n))} {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (h : FracChromLE E a) : FracChromLE E b := by
  rcases h with ⟨w, hw0, hwsum, hwind, hw⟩
  refine ⟨w, hw0, hwsum, hwind, fun v ↦ ?_⟩
  exact (one_div_le_one_div_of_le ha hab).trans (hw v)

/-- A finite independent-set distribution with a uniform hitting lower bound
is a fractional colouring with the reciprocal bound. -/
lemma fracChromLE_of_hitting {n : ℕ} {E : Finset (Finset (Fin n))}
    {w : Finset (Fin n) → ℝ} {a : ℝ}
    (hw0 : ∀ I, 0 ≤ w I) (hwsum : ∑ I, w I = 1)
    (hwind : ∀ I, w I ≠ 0 → ∀ e ∈ E, ¬ e ⊆ I)
    (hit : ∀ v : Fin n, a ≤ ∑ I with v ∈ I, w I) :
    FracChromLE E a⁻¹ := by
  refine ⟨w, hw0, hwsum, hwind, fun v ↦ ?_⟩
  simpa only [one_div, inv_inv] using hit v

/-- Normalize the finite-error penultimate estimate.  The parameter `a` is the
one in `alpha = (a log d/d)^(1/r)`.  No limit over hypergraphs is taken:
the threshold supplied by `hbound` is used unchanged, apart from `max ... 3`. -/
theorem normalized_bound
    (r : ℕ) (hr : 2 ≤ r) (c T : ℝ) (hc : 0 < c) (hT : T = 1 / c)
    (hbound : ∀ (a : ℝ), 0 < a → a < c → ∀ (δ : ℝ), 0 < δ →
      ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ (n : ℕ) (E : Finset (Finset (Fin n))),
        InLinear E r d →
          FracChromLE E ((1 + δ) *
            (((d : ℝ) / (a * Real.log d)) ^ (1 / (r : ℝ)))))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ (n : ℕ) (E : Finset (Finset (Fin n))),
      InLinear E r d →
        FracChromLE E ((1 + ε) *
          ((T * ((d : ℝ) / Real.log d)) ^ (1 / (r : ℝ)))) := by
  have hr0nat : r ≠ 0 := by omega
  let u : ℝ := 1 + ε / 2
  let δ : ℝ := ε / (2 + ε)
  let a : ℝ := c / u ^ r
  have hu : 0 < u := by dsimp [u]; linarith
  have hu1 : 1 < u := by dsimp [u]; linarith
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hupow : 1 < u ^ r := one_lt_pow₀ hu1 hr0nat
  have ha : 0 < a := div_pos hc (pow_pos hu _)
  have hac : a < c := by
    dsimp [a]
    rw [div_lt_iff₀ (pow_pos hu _)]
    simpa using mul_lt_mul_of_pos_left hupow hc
  obtain ⟨d₀, hd₀⟩ := hbound a ha hac δ hδ
  refine ⟨max d₀ 3, ?_⟩
  intro d hd n E hE
  have hd₀' : d₀ ≤ d := (le_max_left d₀ 3).trans hd
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by
    exact_mod_cast (le_max_right d₀ 3).trans hd
  have hdpos : 0 < (d : ℝ) := by linarith
  have hlog : 0 < Real.log (d : ℝ) := Real.log_pos (by linarith)
  have hTpos : 0 < T := by rw [hT]; positivity
  have hbase : (d : ℝ) / (a * Real.log d) =
      u ^ r * (T * ((d : ℝ) / Real.log d)) := by
    dsimp [a]
    rw [hT]
    field_simp [hlog.ne', hc.ne', (pow_pos hu _).ne']
  have hfactor : (1 + δ) * u = 1 + ε := by
    dsimp [δ, u]
    field_simp
    ring
  have heq : (1 + δ) * (((d : ℝ) / (a * Real.log d)) ^ (1 / (r : ℝ))) =
      (1 + ε) * ((T * ((d : ℝ) / Real.log d)) ^ (1 / (r : ℝ))) := by
    simp only [one_div]
    rw [hbase, Real.mul_rpow (pow_nonneg hu.le _)
      (mul_nonneg hTpos.le (div_nonneg hdpos.le hlog.le)),
      Real.pow_rpow_inv_natCast hu.le hr0nat]
    rw [← mul_assoc, hfactor]
  rw [← heq]
  exact hd₀ d hd₀' n E hE

/-- Final assembly of the fixed `theorem_L` conclusion from its finite-error
penultimate bound.  The only remaining mathematical input is `hbound`; this
theorem contains the complete choice of constants and the final algebra. -/
theorem theorem_L_of_penultimate_bound
    (r : ℕ) (hr : 2 ≤ r)
    (hbound : ∀ (a : ℝ), 0 < a → a < criticalA r → ∀ (δ : ℝ), 0 < δ →
      ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ (n : ℕ) (E : Finset (Finset (Fin n))),
        InLinear E r d →
          FracChromLE E ((1 + δ) *
            (((d : ℝ) / (a * Real.log d)) ^ (1 / (r : ℝ)))))
    (C : ℝ) (hC : threshold r < C) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ (n : ℕ) (E : Finset (Finset (Fin n))),
      InLinear E r d →
        FracChromLE E ((C * ((d : ℝ) / Real.log d)) ^ (1 / (r : ℝ))) := by
  have hr0nat : r ≠ 0 := by omega
  have hrR : (0 : ℝ) < (r : ℝ) := by
    have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have hc : 0 < criticalA r := criticalA_pos hr
  have hT : threshold r = 1 / criticalA r := threshold_eq_inv_criticalA hr
  have hTpos : 0 < threshold r := threshold_pos hr
  have hq : 1 < C / threshold r := (one_lt_div hTpos).mpr hC
  let u : ℝ := (C / threshold r) ^ (1 / (r : ℝ))
  have hu : 1 < u := by
    dsimp [u]
    exact Real.one_lt_rpow hq (by positivity)
  let ε : ℝ := u - 1
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨d₀, hd₀⟩ := normalized_bound r hr (criticalA r) (threshold r)
    hc hT hbound ε hε
  refine ⟨max d₀ 3, ?_⟩
  intro d hd n E hE
  have hd₀' : d₀ ≤ d := (le_max_left d₀ 3).trans hd
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by
    exact_mod_cast (le_max_right d₀ 3).trans hd
  have hdpos : 0 < (d : ℝ) := by linarith
  have hlog : 0 < Real.log (d : ℝ) := Real.log_pos (by linarith)
  have hu0 : 0 ≤ u := hu.le.trans' zero_le_one
  have hu_pow : u ^ r = C / threshold r := by
    dsimp [u]
    simpa only [one_div] using
      Real.rpow_inv_natCast_pow (show 0 ≤ C / threshold r by positivity) hr0nat
  have heq : (1 + ε) *
      ((threshold r * ((d : ℝ) / Real.log d)) ^ (1 / (r : ℝ))) =
      (C * ((d : ℝ) / Real.log d)) ^ (1 / (r : ℝ)) := by
    have huε : 1 + ε = u := by dsimp [ε]; ring
    have hCbase : C / threshold r * (threshold r * ((d : ℝ) / Real.log d)) =
        C * ((d : ℝ) / Real.log d) := by
      field_simp [hTpos.ne']
    simp only [one_div]
    rw [huε]
    calc
      u * ((threshold r * ((d : ℝ) / Real.log d)) ^ (r : ℝ)⁻¹) =
          (u ^ r) ^ (r : ℝ)⁻¹ *
            ((threshold r * ((d : ℝ) / Real.log d)) ^ (r : ℝ)⁻¹) := by
              rw [Real.pow_rpow_inv_natCast hu0 hr0nat]
      _ = (u ^ r * (threshold r * ((d : ℝ) / Real.log d))) ^
            (r : ℝ)⁻¹ := by
              rw [Real.mul_rpow (pow_nonneg hu0 _)
                (mul_nonneg hTpos.le (div_nonneg hdpos.le hlog.le))]
      _ = (C * ((d : ℝ) / Real.log d)) ^ (r : ℝ)⁻¹ := by
              rw [hu_pow, hCbase]
  rw [← heq]
  exact hd₀ d hd₀' n E hE

end PaperB.AllLinear.N3
