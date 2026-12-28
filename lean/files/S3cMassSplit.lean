import H1_S3cCandidates

/-! Exact full/other partition of the mass of raw S3 candidates. -/

open Finset
open scoped BigOperators
open PaperB.LemmaT

noncomputable section
namespace PaperB.L20

variable {n : ℕ}

lemma S3c_candidate_mass_split (E : Finset (Finset (Fin n))) (r d : ℕ)
    (σ : Equiv.Perm (Fin n)) (hr : 2 ≤ r) (hE : Ordered E r d σ)
    (v : Fin n) (md : Bool) (α ρ : ℝ)
    (N : ℕ) (W K : Finset (Fin n)) (x : Fin n) (hN : W.card = N) :
    (∑ c ∈ S3ChargeCandidates E σ v W K x,
        α ^ ((S3ChargeDecorated W K c).1.card) *
          F E σ v md α ρ ((S3ChargeDecorated W K c).1.card)) =
      S3ChargeMass E σ v md α ρ (F E σ v md α ρ) W K x (N + (2 * r - 1)) +
        ∑ k ∈ Ico 1 (2 * r - 1),
          S3ChargeMass E σ v md α ρ (F E σ v md α ρ) W K x (N + k) := by
  classical
  let C := S3ChargeCandidates E σ v W K x
  let card : S3ChargeRaw n → ℕ := fun c => (S3ChargeDecorated W K c).1.card
  let weight : S3ChargeRaw n → ℝ := fun c => α ^ card c * F E σ v md α ρ (card c)
  have hb : ∀ c ∈ C, N + 1 ≤ card c ∧ card c ≤ N + (2 * r - 1) := by
    intro c hc
    exact H1_raw_candidate_card_bounds hE hN (mem_S3ChargeCandidates.mp hc)
  have hmap : ∀ c ∈ C, card c - N ∈ Ico 1 (2 * r - 1 + 1) := by
    intro c hc
    have h := hb c hc
    simp only [mem_Ico]
    omega
  have hfiber := Finset.sum_fiberwise_of_maps_to hmap weight
  have hfilter : ∀ k : ℕ, S3ChargesAt E σ v W K x (N + k) =
      C.filter fun c => card c - N = k := by
    intro k
    ext c
    simp only [S3ChargesAt, mem_filter]
    change c ∈ C ∧ card c = N + k ↔ c ∈ C ∧ card c - N = k
    have h := hb c
    by_cases hc : c ∈ C
    · have h' := h hc
      simp only [hc, true_and]
      omega
    · simp [hc]
  have hmass : (∑ k ∈ Ico 1 (2 * r - 1 + 1),
        S3ChargeMass E σ v md α ρ (F E σ v md α ρ) W K x (N + k)) =
      ∑ k ∈ Ico 1 (2 * r - 1 + 1), ∑ c ∈ C with card c - N = k, weight c := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [S3ChargeMass, hfilter]
    apply Finset.sum_congr rfl
    intro c hc
    have hcar : card c - N = k := (mem_filter.mp hc).2
    have hcb := hb c (mem_filter.mp hc).1
    have heq : card c = N + k := by omega
    change α ^ (N + k) * F E σ v md α ρ (N + k) =
      α ^ card c * F E σ v md α ρ (card c)
    rw [heq]
  have hsum : (∑ k ∈ Ico 1 (2 * r - 1 + 1),
        S3ChargeMass E σ v md α ρ (F E σ v md α ρ) W K x (N + k)) =
      ∑ c ∈ C, weight c := hmass.trans hfiber
  rw [Nat.Ico_succ_right_eq_insert_Ico (show 1 ≤ 2 * r - 1 by omega)] at hsum
  rw [sum_insert (by simp : 2 * r - 1 ∉ Ico 1 (2 * r - 1))] at hsum
  simpa only [C, card, weight] using hsum.symm

end PaperB.L20
