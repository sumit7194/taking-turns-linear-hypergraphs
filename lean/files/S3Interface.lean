import S3Types
import S3aProof
import S3cAssembly
import S3dRaw
import S3eRawProof
import N2CappedStep
import PathTools
import H1_ProcessBasics

/-!
# Exact interface for the five parts of S3

The charge candidates are structural: they do not depend on the random state.
The actual charges used in S3b are a subset, so expectation and `F` can be used
in S3c.  The weighted sums in S3d/S3e range over the whole prefix, not one step;
this is where uniqueness of the new marked vertex prevents a length factor.
-/

open Finset
open scoped BigOperators
open PaperB.LemmaT

noncomputable section
namespace PaperB.L20

variable {n : ℕ}

/-- S3a.  The reachable-state invariant and `path_le` give the global path
bound.  The additive term is undiscounted (`stepU ... 0`), as required by
`PathTools.Process.path_le`; the discounted one-step bound implies it. -/
lemma S3a_path (E : Finset (Finset (Fin n))) (σ : Equiv.Perm (Fin n))
    (v : Fin n) (md : Bool) (α ρ : ℝ) (hα : 0 < α) (hαρ : α ≤ ρ) (hρ : ρ < 1)
    (N : ℕ) (W K : Finset (Fin n)) (past future : List (Fin n))
    (hpast : past ++ future = before σ v) (hN : W.card = N)
    (hKW : K ⊆ W) (hW : ∀ w ∈ W, (σ w : ℕ) < (σ v : ℕ)) :
    (1 - ρ) ^ (N ^ 2) *
        (proc E σ v md).expectation ρ (trackedProduct W K future) past (initial α) ≤
      α ^ N + ∑ i ∈ range past.length,
        (proc E σ v md).expectation ρ
          (fun s => stepU (proc E σ v md) ρ W K N (past.drop i ++ future) 0 s)
          (past.take i) (initial α) := by
  exact S3a_path_proof E σ v md α ρ hα hαρ hρ N W K past future hpast hN hKW hW

/-- S3c.  Expectation of all path charges, split into full charges of size
`N+(2r-1)` and all other charges.  Every hypothesis is an admissibility
hypothesis of the current member of the supremum defining `F`. -/
lemma S3c_expectation (E : Finset (Finset (Fin n))) (r d : ℕ) (σ : Equiv.Perm (Fin n))
    (hr : 2 ≤ r) (hE : Ordered E r d σ) (v : Fin n) (md : Bool)
    (α ρ : ℝ) (hα : 0 < α) (hαρ : α ≤ ρ) (hρ : ρ < 1)
    (N : ℕ) (W K : Finset (Fin n)) (past future : List (Fin n))
    (hpast : past ++ future = before σ v) (hN : W.card = N)
    (hKW : K ⊆ W) (hW : ∀ w ∈ W, (σ w : ℕ) < (σ v : ℕ)) :
    (∑ i ∈ range past.length,
        (proc E σ v md).expectation ρ
          (fun s => stepU (proc E σ v md) ρ W K N (past.drop i ++ future) 0 s)
          (past.take i) (initial α)) ≤
      (1 / (1 - ρ) ^ N) *
        ((∑ x ∈ past.toFinset, S3ChargeMass E σ v md α ρ
            (F E σ v md α ρ) W K x (N + (2 * r - 1))) +
         (∑ x ∈ past.toFinset, ∑ k ∈ Ico 1 (2 * r - 1),
            S3ChargeMass E σ v md α ρ (F E σ v md α ρ) W K x (N + k))) := by
  exact S3c_expectation_proof E r d σ hr hE v md α ρ hα hαρ hρ N W K past future
    hpast hN hKW hW

/-- S3d.  Full-charge counting over the whole prefix.  Ordered pairs contribute
at most `d*N^2`, and target charges at most `d*N`. -/
lemma S3d_full_charge (E : Finset (Finset (Fin n))) (r d : ℕ) (σ : Equiv.Perm (Fin n))
    (hr : 2 ≤ r) (hE : Ordered E r d σ) (v : Fin n) (md : Bool)
    (α ρ : ℝ) (hα : 0 < α) (hF : ∀ j, 0 ≤ F E σ v md α ρ j)
    (N : ℕ) (W K : Finset (Fin n)) (past : List (Fin n))
    (hN : W.card = N) (hKW : K ⊆ W)
    (hW : ∀ w ∈ W, (σ w : ℕ) < (σ v : ℕ)) :
    (∑ x ∈ past.toFinset, S3ChargeMass E σ v md α ρ
        (F E σ v md α ρ) W K x (N + (2 * r - 1))) ≤
      ((d : ℝ) * (N : ℝ) ^ 2 + (d : ℝ) * (N : ℝ)) *
        (α ^ (N + (2 * r - 1)) * F E σ v md α ρ (N + (2 * r - 1))) := by
  exact S3d_full_charge_raw_proof E r d σ hr hE v md α ρ hα hF N W K past hN hKW hW

/-- S3e.  Other-charge counting over all `k` and the whole prefix.  The right
side deliberately contains the sum of weights, so no extra factor `2r-1` is
introduced. -/
lemma S3e_other_charge (E : Finset (Finset (Fin n))) (r d : ℕ) (σ : Equiv.Perm (Fin n))
    (hr : 2 ≤ r) (hE : Ordered E r d σ) (v : Fin n) (md : Bool)
    (α ρ : ℝ) (hα : 0 < α) (hF : ∀ j, 0 ≤ F E σ v md α ρ j)
    (N : ℕ) (W K : Finset (Fin n)) (past : List (Fin n))
    (hN : W.card = N) (hKW : K ⊆ W)
    (hW : ∀ w ∈ W, (σ w : ℕ) < (σ v : ℕ)) :
    (∑ x ∈ past.toFinset, ∑ k ∈ Ico 1 (2 * r - 1),
        S3ChargeMass E σ v md α ρ (F E σ v md α ρ) W K x (N + k)) ≤
      (2 * (N : ℝ) ^ 3 + 2 * (N : ℝ) ^ 2) * α ^ N *
        (∑ k ∈ Ico 1 (2 * r - 1), α ^ k * F E σ v md α ρ (N + k)) := by
  exact S3eRaw_other_charge_proof E r d σ hr hE v md α ρ hα hF N W K past hN hKW hW

/-- Pure algebra used to assemble the five parts. -/
lemma S3_final_algebra (B A E U C D H J δ ν : ℝ) (p q : ℕ)
    (hB : 0 < B) (hA : 0 < A) (hH : 0 ≤ H) (hJ : 0 ≤ J)
    (hδ : 0 ≤ δ) (hν : 1 ≤ ν)
    (ha : B ^ p * E ≤ A + U) (hc : U ≤ (1 / B ^ q) * (C + D))
    (hd : C ≤ (δ * ν ^ 2 + δ * ν) * (A * H))
    (he : D ≤ (2 * ν ^ 3 + 2 * ν ^ 2) * (A * J)) :
    E / A ≤ (B⁻¹) ^ p * (1 + 4 * (B⁻¹) ^ q * (δ * ν ^ 2 * H + ν ^ 3 * J)) := by
  have hν0 : 0 ≤ ν := by linarith
  have hν2 : ν ≤ ν ^ 2 := by nlinarith
  have hν3 : ν ^ 2 ≤ ν ^ 3 := by
    calc
      ν ^ 2 = ν * ν := by ring
      _ ≤ ν * ν ^ 2 := mul_le_mul_of_nonneg_left hν2 hν0
      _ = ν ^ 3 := by ring
  have hδν : δ * ν ≤ 3 * δ * ν ^ 2 := by
    have hs : 0 ≤ δ * ν ^ 2 := mul_nonneg hδ (sq_nonneg ν)
    nlinarith
  have h2ν : 2 * ν ^ 2 ≤ 2 * ν ^ 3 := by nlinarith
  have hAH : 0 ≤ A * H := mul_nonneg hA.le hH
  have hAJ : 0 ≤ A * J := mul_nonneg hA.le hJ
  have htermδ := mul_le_mul_of_nonneg_right hδν hAH
  have htermν := mul_le_mul_of_nonneg_right h2ν hAJ
  have hR : (δ * ν ^ 2 + δ * ν) * (A * H) +
      (2 * ν ^ 3 + 2 * ν ^ 2) * (A * J) ≤
      4 * A * (δ * ν ^ 2 * H + ν ^ 3 * J) := by
    calc
      _ ≤ (δ * ν ^ 2 + 3 * δ * ν ^ 2) * (A * H) +
          (2 * ν ^ 3 + 2 * ν ^ 3) * (A * J) := by
        exact add_le_add
          (mul_le_mul_of_nonneg_right (add_le_add (le_refl _) hδν) hAH)
          (mul_le_mul_of_nonneg_right (add_le_add (le_refl _) h2ν) hAJ)
      _ = _ := by ring
  have hbq : 0 ≤ 1 / B ^ q := by positivity
  have hcd := mul_le_mul_of_nonneg_left (add_le_add hd he) hbq
  have hcd' := mul_le_mul_of_nonneg_left hR hbq
  have hmain : B ^ p * E ≤
      A + (1 / B ^ q) * (4 * A * (δ * ν ^ 2 * H + ν ^ 3 * J)) := by
    linarith
  have htarget : B ^ p * E ≤
      A * (1 + 4 * (B⁻¹) ^ q * (δ * ν ^ 2 * H + ν ^ 3 * J)) := by
    calc
      _ ≤ A + (1 / B ^ q) * (4 * A * (δ * ν ^ 2 * H + ν ^ 3 * J)) := hmain
      _ = _ := by simp only [one_div, inv_pow]; ring
  calc
    E / A = (B ^ p * E) / (A * B ^ p) := by
      field_simp [hA.ne', (pow_pos hB p).ne']
      <;> ring
    _ ≤ (A * (1 + 4 * (B⁻¹) ^ q * (δ * ν ^ 2 * H + ν ^ 3 * J))) /
        (A * B ^ p) :=
      div_le_div_of_nonneg_right htarget (mul_pos hA (pow_pos hB p)).le
    _ = (B⁻¹) ^ p * (1 + 4 * (B⁻¹) ^ q * (δ * ν ^ 2 * H + ν ^ 3 * J)) := by
      field_simp [hA.ne', (pow_pos hB p).ne']
      <;> simp [← mul_pow, hB.ne']

/-- Assembly of S3 from exactly S3a--S3e. -/
theorem S3_recursion_from_parts (E : Finset (Finset (Fin n))) (r d : ℕ)
    (σ : Equiv.Perm (Fin n)) (hr : 2 ≤ r) (hE : Ordered E r d σ)
    (α ρ : ℝ) (hα : 0 < α) (hαρ : α ≤ ρ) (hρ : ρ ≤ 1 / 2)
    (v : Fin n) (md : Bool) (N : ℕ) (hN : 1 ≤ N) :
    F E σ v md α ρ N ≤ recRHS r d α ρ (F E σ v md α ρ) N := by
  have hρ1 : ρ < 1 := by linarith
  have hρ0 : 0 ≤ ρ := hα.le.trans hαρ
  have hF : ∀ j, 0 ≤ F E σ v md α ρ j := by
    intro j
    apply Real.sSup_nonneg
    rintro y ⟨W, K, past, future, hp, hcard, hKW, hW, rfl⟩
    exact div_nonneg
      (Process.expectation_nonneg (proc E σ v md) ρ (trackedProduct W K future) hρ0 hρ1 past (initial α)
        (initial_weightBounded hα.le hαρ)
        (fun s hs => trackedProduct_nonneg W K future s (fun u => (hs u).1)))
      (pow_nonneg hα.le j)
  apply Real.sSup_le
  · rintro y ⟨W, K, past, future, hp, hcard, hKW, hW, rfl⟩
    have ha := S3a_path E σ v md α ρ hα hαρ hρ1 N W K past future hp hcard hKW hW
    have hc := S3c_expectation E r d σ hr hE v md α ρ hα hαρ hρ1 N W K past future
      hp hcard hKW hW
    have hd := S3d_full_charge E r d σ hr hE v md α ρ hα hF N W K past hcard hKW hW
    have he := S3e_other_charge E r d σ hr hE v md α ρ hα hF N W K past hcard hKW hW
    have hJ : 0 ≤ ∑ k ∈ Ico 1 (2 * r - 1),
        α ^ k * F E σ v md α ρ (N + k) :=
      Finset.sum_nonneg fun k _ => mul_nonneg (pow_nonneg hα.le k) (hF _)
    have hfin := S3_final_algebra (1 - ρ) (α ^ N) _ _ _ _
      (α ^ (2 * r - 1) * F E σ v md α ρ (N + (2 * r - 1)))
      (∑ k ∈ Ico 1 (2 * r - 1), α ^ k * F E σ v md α ρ (N + k))
      (d : ℝ) (N : ℝ) (N ^ 2) N (by linarith) (pow_pos hα N)
      (mul_nonneg (pow_nonneg hα.le _) (hF _)) hJ (Nat.cast_nonneg _)
      (by exact_mod_cast hN : (1 : ℝ) ≤ (N : ℝ)) ha hc
      (by simpa [pow_add, mul_assoc] using hd) (by simpa only [mul_assoc] using he)
    simpa only [recRHS, one_div, inv_pow, mul_assoc] using hfin
  · have hFh := hF (N + (2 * r - 1))
    unfold recRHS
    have hb : 0 < (1 - ρ)⁻¹ := inv_pos.mpr (by linarith)
    have hsum : 0 ≤ ∑ k ∈ Ico 1 (2 * r - 1),
        α ^ k * F E σ v md α ρ (N + k) := by
      exact Finset.sum_nonneg fun k _ => mul_nonneg (pow_nonneg hα.le k) (hF _)
    positivity

end PaperB.L20
