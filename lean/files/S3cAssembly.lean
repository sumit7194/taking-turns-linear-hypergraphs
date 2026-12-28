import S3bInterface
import S3aProof
import S3cReachability
import S3cMassSplit
import S3cListSum

/-! Assembly of S3c from S3b, reachability, and the exact mass partition. -/

open Finset
open scoped BigOperators
open PaperB.LemmaT

noncomputable section
namespace PaperB.L20

variable {n : ℕ}

lemma S3c_expectation_proof (E : Finset (Finset (Fin n))) (r d : ℕ)
    (σ : Equiv.Perm (Fin n)) (hr : 2 ≤ r) (hE : Ordered E r d σ)
    (v : Fin n) (md : Bool) (α ρ : ℝ) (hα : 0 < α) (hαρ : α ≤ ρ) (hρ : ρ < 1)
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
  classical
  let P := proc E σ v md
  let full : Fin n → ℝ := fun x => S3ChargeMass E σ v md α ρ
    (F E σ v md α ρ) W K x (N + (2 * r - 1))
  let other : Fin n → ℝ := fun x => ∑ k ∈ Ico 1 (2 * r - 1),
    S3ChargeMass E σ v md α ρ (F E σ v md α ρ) W K x (N + k)
  have hρ₀ : 0 ≤ ρ := hα.le.trans hαρ
  have hb : 0 ≤ 1 / (1 - ρ) ^ N := by
    have : 0 < 1 - ρ := by linarith
    positivity
  have hnodupAll : (past ++ future).Nodup := by
    rw [hpast]
    exact before_nodup σ v
  have hnodup : past.Nodup := (List.nodup_append.mp hnodupAll).1
  have hsortedAll : (past ++ future).Pairwise
      (fun x y => (σ x : ℕ) < (σ y : ℕ)) := by
    rw [hpast]
    exact S3a_before_pairwise σ v
  have hstep : ∀ (i : ℕ) (hi : i < past.length),
      P.expectation ρ (fun s => stepU P ρ W K N (past.drop i ++ future) 0 s)
          (past.take i) (initial α) ≤
        (1 / (1 - ρ) ^ N) * (full (past[i]'hi) + other (past[i]'hi)) := by
    intro i hi
    let pre := past.take i
    let tail := past.drop i ++ future
    let x := past[i]
    let xs := past.drop (i + 1) ++ future
    have htail : tail = x :: xs := by
      simp only [tail, x, xs, List.drop_eq_getElem_cons hi, List.cons_append]
    have hsplit : pre ++ tail = before σ v := H1_take_drop_split past future hpast i
    have hnodup' : (pre ++ tail).Nodup := by
      rw [hsplit]
      exact before_nodup σ v
    have hsorted : pre.Pairwise (fun a b => P.rank a < P.rank b) := by
      have hp : past.Pairwise (fun a b => (σ a : ℕ) < (σ b : ℕ)) :=
        (List.pairwise_append.mp hsortedAll).1
      exact List.Pairwise.sublist (List.take_sublist i past) hp
    have hWmem : ∀ w ∈ W, w ∈ pre ++ tail := by
      intro w hw
      rw [hsplit, mem_before]
      exact hW w hw
    have hmono : P.expectation ρ (fun s => stepU P ρ W K N tail 0 s) pre (initial α) ≤
        P.expectation ρ (fun s => (1 / (1 - ρ) ^ N) *
          ∑ c ∈ S3ChargeCandidates E σ v W K x,
            trackedProduct (S3ChargeDecorated W K c).1 (S3ChargeDecorated W K c).2
              tail s) pre (initial α) := by
      apply P.expectation_mono_S3aInv ρ α W pre tail _ _ hρ₀ hρ hα.le hαρ
        hnodup' hsorted hWmem
      intro s l hinv
      rw [htail]
      apply S3b_pointwise_charge E r d σ hE v md ρ hρ₀ hρ N W K hKW x xs s hinv.weight
      · intro u hu
        have hnot := hinv.chosen u hu
        simp only [List.nil_append] at hnot
        rw [htail] at hnot
        simp only [List.mem_cons, not_or] at hnot
        exact hnot.2
      · exact H1_drop_step_lt σ v past future hpast hi
    have hdist : P.expectation ρ (fun s => (1 / (1 - ρ) ^ N) *
          ∑ c ∈ S3ChargeCandidates E σ v W K x,
            trackedProduct (S3ChargeDecorated W K c).1 (S3ChargeDecorated W K c).2
              tail s) pre (initial α) =
        (1 / (1 - ρ) ^ N) * ∑ c ∈ S3ChargeCandidates E σ v W K x,
          P.expectation ρ
            (trackedProduct (S3ChargeDecorated W K c).1 (S3ChargeDecorated W K c).2 tail)
            pre (initial α) := by
      rw [Process.expectation_const_mul]
      congr 1
      exact P.expectation_sum ρ (S3ChargeCandidates E σ v W K x)
        (fun c => trackedProduct (S3ChargeDecorated W K c).1
          (S3ChargeDecorated W K c).2 tail) pre (initial α)
    have hsum : (∑ c ∈ S3ChargeCandidates E σ v W K x,
          P.expectation ρ
            (trackedProduct (S3ChargeDecorated W K c).1 (S3ChargeDecorated W K c).2 tail)
            pre (initial α)) ≤
        ∑ c ∈ S3ChargeCandidates E σ v W K x,
          α ^ ((S3ChargeDecorated W K c).1.card) *
            F E σ v md α ρ ((S3ChargeDecorated W K c).1.card) := by
      apply Finset.sum_le_sum
      intro c hc
      exact H1_candidate_expectation_le_F E σ v md α ρ hα hαρ hρ N W K past future
        hpast hN hKW hW hi hc
    have hsplitmass := S3c_candidate_mass_split E r d σ hr hE v md α ρ N W K x hN
    have hfinal : P.expectation ρ (fun s => stepU P ρ W K N tail 0 s) pre (initial α) ≤
        (1 / (1 - ρ) ^ N) * (full x + other x) := by
      calc
        _ ≤ _ := hmono
        _ = _ := hdist
        _ ≤ (1 / (1 - ρ) ^ N) * ∑ c ∈ S3ChargeCandidates E σ v W K x,
            α ^ ((S3ChargeDecorated W K c).1.card) *
              F E σ v md α ρ ((S3ChargeDecorated W K c).1.card) :=
          mul_le_mul_of_nonneg_left hsum hb
        _ = (1 / (1 - ρ) ^ N) * (full x + other x) := by
          rw [hsplitmass]
    exact hfinal
  calc
    (∑ i ∈ range past.length,
        P.expectation ρ (fun s => stepU P ρ W K N (past.drop i ++ future) 0 s)
          (past.take i) (initial α)) ≤
        ∑ i ∈ range past.length, (1 / (1 - ρ) ^ N) *
          (past[i]?).elim 0 (fun x => full x + other x) := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' : i < past.length := mem_range.mp hi
      rw [List.getElem?_eq_getElem hi']
      exact hstep i hi'
    _ = (1 / (1 - ρ) ^ N) *
        (∑ i ∈ range past.length, (past[i]?).elim 0 (fun x => full x + other x)) := by
      rw [Finset.mul_sum]
    _ = (1 / (1 - ρ) ^ N) *
        ((∑ i ∈ range past.length, (past[i]?).elim 0 full) +
         (∑ i ∈ range past.length, (past[i]?).elim 0 other)) := by
      congr 1
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      cases h : past[i]? <;> simp [h]
    _ = (1 / (1 - ρ) ^ N) *
        ((∑ x ∈ past.toFinset, full x) + (∑ x ∈ past.toFinset, other x)) := by
      rw [S3c_sum_range_getElem_of_nodup past full hnodup,
        S3c_sum_range_getElem_of_nodup past other hnodup]
    _ = _ := by rfl

end PaperB.L20
