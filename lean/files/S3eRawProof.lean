import S3eRawStructural

open Finset
open scoped BigOperators
open PaperB.LemmaT

noncomputable section
namespace PaperB.L20

variable {n : ℕ}

/-- Raw overlap indices of either charge channel. -/
abbrev S3eOverlapRaw (E : Finset (Finset (Fin n))) (σ : Equiv.Perm (Fin n))
    (W : Finset (Fin n)) (v : Fin n) : Type _ :=
  PairOverlapCharge E σ W ⊕ TargetOverlapCharge E σ W v

/-- Raw charges of one size, indexed by their activation time in the prefix. -/
abbrev S3eChargeIncidence (E : Finset (Finset (Fin n))) (σ : Equiv.Perm (Fin n))
    (v : Fin n) (W K : Finset (Fin n)) (past : List (Fin n)) (j : ℕ) : Type _ :=
  Σ x : ↥past.toFinset, ↥(S3ChargesAt E σ v W K x j)

lemma S3eRaw_candidate_of_mem {E : Finset (Finset (Fin n))}
    {σ : Equiv.Perm (Fin n)} {v : Fin n} {W K : Finset (Fin n)} {x : Fin n} {j : ℕ}
    {c : S3ChargeRaw n} (hc : c ∈ S3ChargesAt E σ v W K x j) :
    S3RawChargeCandidate E σ v W x c := by
  classical
  rw [S3ChargesAt, mem_filter] at hc
  rw [S3ChargeCandidates, mem_filter] at hc
  exact hc.1.2

lemma S3eRaw_card_of_mem {E : Finset (Finset (Fin n))}
    {σ : Equiv.Perm (Fin n)} {v : Fin n} {W K : Finset (Fin n)} {x : Fin n} {j : ℕ}
    {c : S3ChargeRaw n} (hc : c ∈ S3ChargesAt E σ v W K x j) :
    (S3ChargeDecorated W K c).1.card = j := by
  classical
  exact (mem_filter.mp hc).2

/-- Include a sub-full raw charge into the appropriate overlap subtype. -/
noncomputable def S3eRawToOverlap {E : Finset (Finset (Fin n))} {r d : ℕ}
    {σ : Equiv.Perm (Fin n)} (hr : 2 ≤ r) (hE : Ordered E r d σ)
    {W K : Finset (Fin n)} {v x : Fin n} {N : ℕ}
    (hN : W.card = N) (hW : ∀ w ∈ W, (σ w : ℕ) < (σ v : ℕ))
    (c : S3ChargeRaw n) (hc : S3RawChargeCandidate E σ v W x c)
    (hcard : (S3ChargeDecorated W K c).1.card < N + (2 * r - 1)) :
    S3eOverlapRaw E σ W v := by
  classical
  cases c with
  | inl p => exact Sum.inl ⟨p, S3eRaw_pairSpec hr hE hN hc hcard⟩
  | inr t => exact Sum.inr ⟨t, S3eRaw_targetSpec hr hE hN hW hc hcard⟩

/-- The overlap code of one member of the time--charge sigma type. -/
noncomputable def S3eIncidenceToOverlap {E : Finset (Finset (Fin n))} {r d : ℕ}
    {σ : Equiv.Perm (Fin n)} (hr : 2 ≤ r) (hE : Ordered E r d σ)
    {W K : Finset (Fin n)} {v : Fin n} {past : List (Fin n)} {N j : ℕ}
    (hN : W.card = N) (hW : ∀ w ∈ W, (σ w : ℕ) < (σ v : ℕ))
    (hj : j < N + (2 * r - 1)) (q : S3eChargeIncidence E σ v W K past j) :
    S3eOverlapRaw E σ W v :=
  S3eRawToOverlap hr hE hN hW q.2.1 (S3eRaw_candidate_of_mem q.2.2) (by
    rw [S3eRaw_card_of_mem q.2.2]
    exact hj)

/-- Forget the overlap proof, retaining the original raw charge data. -/
def S3eOverlapData {E : Finset (Finset (Fin n))} {σ : Equiv.Perm (Fin n)}
    {W : Finset (Fin n)} {v : Fin n} : S3eOverlapRaw E σ W v → S3ChargeRaw n
  | Sum.inl p => Sum.inl p.1
  | Sum.inr t => Sum.inr t.1

lemma S3eOverlapData_toOverlap {E : Finset (Finset (Fin n))} {r d : ℕ}
    {σ : Equiv.Perm (Fin n)} (hr : 2 ≤ r) (hE : Ordered E r d σ)
    {W K : Finset (Fin n)} {v x : Fin n} {N : ℕ}
    (hN : W.card = N) (hW : ∀ w ∈ W, (σ w : ℕ) < (σ v : ℕ))
    (c : S3ChargeRaw n) (hc : S3RawChargeCandidate E σ v W x c)
    (hcard : (S3ChargeDecorated W K c).1.card < N + (2 * r - 1)) :
    S3eOverlapData (S3eRawToOverlap hr hE hN hW c hc hcard) = c := by
  cases c <;> rfl

lemma S3eOverlapData_incidence {E : Finset (Finset (Fin n))} {r d : ℕ}
    {σ : Equiv.Perm (Fin n)} (hr : 2 ≤ r) (hE : Ordered E r d σ)
    {W K : Finset (Fin n)} {v : Fin n} {past : List (Fin n)} {N j : ℕ}
    (hN : W.card = N) (hW : ∀ w ∈ W, (σ w : ℕ) < (σ v : ℕ))
    (hj : j < N + (2 * r - 1)) (q : S3eChargeIncidence E σ v W K past j) :
    S3eOverlapData (S3eIncidenceToOverlap hr hE hN hW hj q) = q.2.1 := by
  exact S3eOverlapData_toOverlap hr hE hN hW q.2.1
    (S3eRaw_candidate_of_mem q.2.2) _

lemma S3eIncidenceToOverlap_injective {E : Finset (Finset (Fin n))} {r d : ℕ}
    {σ : Equiv.Perm (Fin n)} (hr : 2 ≤ r) (hE : Ordered E r d σ)
    {W K : Finset (Fin n)} {v : Fin n} {past : List (Fin n)} {N j : ℕ}
    (hN : W.card = N) (hW : ∀ w ∈ W, (σ w : ℕ) < (σ v : ℕ))
    (hj : j < N + (2 * r - 1)) :
    Function.Injective (S3eIncidenceToOverlap (K := K) (past := past) hr hE hN hW hj) := by
  classical
  intro q q' heq
  have hraw : q.2.1 = q'.2.1 := by
    have h := congrArg S3eOverlapData heq
    rw [S3eOverlapData_incidence, S3eOverlapData_incidence] at h
    exact h
  rcases q with ⟨⟨x, hx⟩, ⟨c, hc⟩⟩
  rcases q' with ⟨⟨x', hx'⟩, ⟨c', hc'⟩⟩
  change c = c' at hraw
  subst c'
  have hxx : x = x' := by
    have hcx := S3eRaw_candidate_of_mem hc
    have hcx' := S3eRaw_candidate_of_mem hc'
    cases c <;> exact hcx.1.symm.trans hcx'.1
  subst x'
  rfl

lemma S3eOverlapRaw_card_le {E : Finset (Finset (Fin n))} {r d : ℕ}
    {σ : Equiv.Perm (Fin n)} (hE : Ordered E r d σ)
    (W : Finset (Fin n)) (v : Fin n) (N : ℕ) (hN : W.card = N) :
    Fintype.card (S3eOverlapRaw E σ W v) ≤ 2 * N ^ 3 + 2 * N ^ 2 := by
  classical
  rw [show Fintype.card (S3eOverlapRaw E σ W v) =
    Fintype.card (PairOverlapCharge E σ W) + Fintype.card (TargetOverlapCharge E σ W v) from
      Fintype.card_sum]
  exact Nat.add_le_add
    (by simpa [hN] using card_PairOverlapCharge_le hE.linear W)
    (by simpa [hN] using card_TargetOverlapCharge_le hE.linear W v)

lemma S3eChargeIncidence_card_le {E : Finset (Finset (Fin n))} {r d : ℕ}
    {σ : Equiv.Perm (Fin n)} (hr : 2 ≤ r) (hE : Ordered E r d σ)
    {W K : Finset (Fin n)} {v : Fin n} {past : List (Fin n)} {N j : ℕ}
    (hN : W.card = N) (hW : ∀ w ∈ W, (σ w : ℕ) < (σ v : ℕ))
    (hj : j < N + (2 * r - 1)) :
    Fintype.card (S3eChargeIncidence E σ v W K past j) ≤ 2 * N ^ 3 + 2 * N ^ 2 := by
  classical
  exact (Fintype.card_le_of_injective
    (S3eIncidenceToOverlap (K := K) (past := past) hr hE hN hW hj)
    (S3eIncidenceToOverlap_injective hr hE hN hW hj)).trans
      (S3eOverlapRaw_card_le hE W v N hN)

#print axioms S3eChargeIncidence_card_le

end PaperB.L20


namespace PaperB.L20

variable {n : ℕ}

lemma S3eRaw_card_incidence (E : Finset (Finset (Fin n))) (σ : Equiv.Perm (Fin n))
    (v : Fin n) (W K : Finset (Fin n)) (past : List (Fin n)) (j : ℕ) :
    (Fintype.card (S3eChargeIncidence E σ v W K past j) : ℝ) =
      ∑ x ∈ past.toFinset, ((S3ChargesAt E σ v W K x j).card : ℝ) := by
  classical
  rw [Fintype.card_sigma]
  push_cast
  rw [Finset.univ_eq_attach]
  simp only [Fintype.card_coe]
  exact Finset.sum_attach past.toFinset
    (fun x => ((S3ChargesAt E σ v W K x j).card : ℝ))

lemma S3eRaw_sum_mass_at_le (E : Finset (Finset (Fin n))) (r d : ℕ)
    (σ : Equiv.Perm (Fin n)) (hr : 2 ≤ r) (hE : Ordered E r d σ)
    (v : Fin n) (md : Bool) (α ρ : ℝ) (hα : 0 < α)
    (hF : ∀ j, 0 ≤ F E σ v md α ρ j)
    (N k : ℕ) (W K : Finset (Fin n)) (past : List (Fin n))
    (hN : W.card = N) (hKW : K ⊆ W)
    (hW : ∀ w ∈ W, (σ w : ℕ) < (σ v : ℕ)) (hk : k < 2 * r - 1) :
    (∑ x ∈ past.toFinset, S3ChargeMass E σ v md α ρ
        (F E σ v md α ρ) W K x (N + k)) ≤
      (2 * (N : ℝ) ^ 3 + 2 * (N : ℝ) ^ 2) *
        (α ^ (N + k) * F E σ v md α ρ (N + k)) := by
  classical
  let weight : ℝ := α ^ (N + k) * F E σ v md α ρ (N + k)
  have hweight : 0 ≤ weight := mul_nonneg (pow_nonneg hα.le _) (hF _)
  have hj : N + k < N + (2 * r - 1) := by omega
  have hcard := S3eChargeIncidence_card_le hr hE (K := K) (past := past) hN hW hj
  have hcardR : (Fintype.card (S3eChargeIncidence E σ v W K past (N + k)) : ℝ) ≤
      2 * (N : ℝ) ^ 3 + 2 * (N : ℝ) ^ 2 := by exact_mod_cast hcard
  have hmass :
      (∑ x ∈ past.toFinset, S3ChargeMass E σ v md α ρ
        (F E σ v md α ρ) W K x (N + k)) =
        (Fintype.card (S3eChargeIncidence E σ v W K past (N + k)) : ℝ) * weight := by
    calc
      (∑ x ∈ past.toFinset, S3ChargeMass E σ v md α ρ
          (F E σ v md α ρ) W K x (N + k)) =
          ∑ x ∈ past.toFinset, ((S3ChargesAt E σ v W K x (N + k)).card : ℝ) * weight := by
        apply sum_congr rfl
        intro x hx
        simp [S3ChargeMass, weight]
      _ = (∑ x ∈ past.toFinset, ((S3ChargesAt E σ v W K x (N + k)).card : ℝ)) *
          weight := by rw [sum_mul]
      _ = (Fintype.card (S3eChargeIncidence E σ v W K past (N + k)) : ℝ) * weight := by
        rw [S3eRaw_card_incidence]
  change (∑ x ∈ past.toFinset, S3ChargeMass E σ v md α ρ
      (F E σ v md α ρ) W K x (N + k)) ≤
    (2 * (N : ℝ) ^ 3 + 2 * (N : ℝ) ^ 2) * weight
  rw [hmass]
  exact mul_le_mul_of_nonneg_right hcardR hweight

/-- Proof of the current indexed `S3e_other_charge` statement. -/
lemma S3eRaw_other_charge_proof (E : Finset (Finset (Fin n))) (r d : ℕ)
    (σ : Equiv.Perm (Fin n)) (hr : 2 ≤ r) (hE : Ordered E r d σ)
    (v : Fin n) (md : Bool) (α ρ : ℝ) (hα : 0 < α)
    (hF : ∀ j, 0 ≤ F E σ v md α ρ j)
    (N : ℕ) (W K : Finset (Fin n)) (past : List (Fin n))
    (hN : W.card = N) (hKW : K ⊆ W)
    (hW : ∀ w ∈ W, (σ w : ℕ) < (σ v : ℕ)) :
    (∑ x ∈ past.toFinset, ∑ k ∈ Ico 1 (2 * r - 1),
        S3ChargeMass E σ v md α ρ (F E σ v md α ρ) W K x (N + k)) ≤
      (2 * (N : ℝ) ^ 3 + 2 * (N : ℝ) ^ 2) * α ^ N *
        (∑ k ∈ Ico 1 (2 * r - 1), α ^ k * F E σ v md α ρ (N + k)) := by
  classical
  rw [Finset.sum_comm]
  calc
    (∑ k ∈ Ico 1 (2 * r - 1), ∑ x ∈ past.toFinset,
        S3ChargeMass E σ v md α ρ (F E σ v md α ρ) W K x (N + k)) ≤
      ∑ k ∈ Ico 1 (2 * r - 1),
        (2 * (N : ℝ) ^ 3 + 2 * (N : ℝ) ^ 2) *
          (α ^ (N + k) * F E σ v md α ρ (N + k)) := by
      apply sum_le_sum
      intro k hk
      exact S3eRaw_sum_mass_at_le E r d σ hr hE v md α ρ hα hF N k W K past
        hN hKW hW (mem_Ico.mp hk).2
    _ = (2 * (N : ℝ) ^ 3 + 2 * (N : ℝ) ^ 2) * α ^ N *
        (∑ k ∈ Ico 1 (2 * r - 1), α ^ k * F E σ v md α ρ (N + k)) := by
      simp_rw [pow_add]
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro k hk
      ring

#print axioms S3eRaw_other_charge_proof

end PaperB.L20
