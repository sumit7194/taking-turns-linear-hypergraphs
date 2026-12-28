import S3bCharge
import S3Types

/-!
# S3b for the raw indexed charge types

Pointwise charge domination for `S3ChargeCandidates` as raw indexed witnesses
(`S3ChargeRaw = PairChargeData ⊕ TargetChargeData`), preserving ordered-pair
multiplicity.  A state-dependent choice of witnessing activation block is used
only inside the proof; the candidate conditions are structural.
-/

open Finset
open scoped BigOperators
open PaperB.LemmaT

noncomputable section
namespace PaperB.L20

variable {n : ℕ}

/-- A witnessing block for `x` activating `w`, chosen from the full activation
condition (including the chosen-prerequisite condition). -/
def S3MkPairData {n : ℕ} (x w₁ w₂ : Fin n) (S₁ S₂ : Finset (Fin n)) : PairChargeData n :=
  { x := x, w₁ := w₁, w₂ := w₂, S₁ := S₁, S₂ := S₂ }

def S3MkTargetData {n : ℕ} (x w : Fin n) (S T : Finset (Fin n)) : TargetChargeData n :=
  { x := x, w := w, S := S, T := T }

noncomputable def S3ChosenBlock {V : Type*} [DecidableEq V] (P : Process V) (s : State V) (x w : V) : Finset V :=
  if h : ∃ S ∈ P.blocks w, x ∈ S ∧ (∀ y ∈ S, P.rank y ≤ P.rank x) ∧ S.erase x ⊆ s.chosen then
    Classical.choose h
  else ∅

lemma S3ChosenBlock_spec {V : Type*} [DecidableEq V] (P : Process V) (s : State V) (x w : V)
    (h : P.activates s x w = true) :
    S3ChosenBlock P s x w ∈ P.blocks w ∧ x ∈ S3ChosenBlock P s x w ∧
      (∀ y ∈ S3ChosenBlock P s x w, P.rank y ≤ P.rank x) ∧
      (S3ChosenBlock P s x w).erase x ⊆ s.chosen := by
  classical
  unfold Process.activates at h
  have h' := of_decide_eq_true h
  obtain ⟨_, S, hS, hxS, hmax, hchosen⟩ := h'
  have hex : ∃ S ∈ P.blocks w, x ∈ S ∧ (∀ y ∈ S, P.rank y ≤ P.rank x) ∧
      S.erase x ⊆ s.chosen := ⟨S, hS, hxS, hmax, hchosen⟩
  simp only [S3ChosenBlock, dif_pos hex]
  exact Classical.choose_spec hex

lemma S3ChosenBlock_chargeReady {V : Type*} [DecidableEq V] (P : Process V)
    (W K : Finset V) (xs : List V) (s : State V) (x w w' : V)
    (hKW : K ⊆ W) (hchosen : ∀ u ∈ s.chosen, u ∉ xs)
    (hw : P.activates s x w = true) (hw' : P.activates s x w' = true) :
    ChargeReady P W K xs s x
      ((S3ChosenBlock P s x w).erase x ∪ (S3ChosenBlock P s x w').erase x) := by
  classical
  have hB := S3ChosenBlock_spec P s x w hw
  have hB' := S3ChosenBlock_spec P s x w' hw'
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [Finset.mem_union]
  · intro u hu hW
    simp only [Finset.mem_union, Finset.mem_erase] at hu
    rcases hu with ⟨huw, huS⟩ | ⟨huw, huT⟩
    · exact hchosen u (hB.2.2.2 (Finset.mem_erase.mpr ⟨huw, huS⟩))
    · exact hchosen u (hB'.2.2.2 (Finset.mem_erase.mpr ⟨huw, huT⟩))
  · intro u hu huW huK
    exact huW (hKW huK)
  · intro u hu hW
    simp only [Finset.mem_union, Finset.mem_erase] at hu
    rcases hu with ⟨huw, huS⟩ | ⟨huw, huT⟩
    · exact hB.2.2.2 (Finset.mem_erase.mpr ⟨huw, huS⟩)
    · exact hB'.2.2.2 (Finset.mem_erase.mpr ⟨huw, huT⟩)

lemma S3Raw_pairCandidate_of_activated (E : Finset (Finset (Fin n)))
    (σ : Equiv.Perm (Fin n)) (v : Fin n) (md : Bool) (W K : Finset (Fin n))
    (x : Fin n) (s : State (Fin n)) (hxW : x ∉ W)
    {w w' : Fin n} (hwW : w ∈ W) (hw'W : w' ∈ W) (hne : w ≠ w')
    (hw : (proc E σ v md).activates s x w = true)
    (hw' : (proc E σ v md).activates s x w' = true) :
    (Sum.inl (S3MkPairData x w w'
        (S3ChosenBlock (proc E σ v md) s x w) (S3ChosenBlock (proc E σ v md) s x w')) : S3ChargeRaw n)
      ∈ S3ChargeCandidates E σ v W K x := by
  classical
  have hB := S3ChosenBlock_spec (proc E σ v md) s x w hw
  have hB' := S3ChosenBlock_spec (proc E σ v md) s x w' hw'
  unfold S3ChargeCandidates
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  simp only [S3RawChargeCandidate]
  exact ⟨rfl, hxW, hwW, hw'W, hne, hB.1, hB'.1, hB.2.1, hB'.2.1, hB.2.2.1, hB'.2.2.1⟩

lemma S3Raw_targetCandidate_of_activated (E : Finset (Finset (Fin n)))
    (σ : Equiv.Perm (Fin n)) (v : Fin n) (md : Bool) (W K : Finset (Fin n))
    (x : Fin n) (s : State (Fin n)) (hxW : x ∉ W)
    {w : Fin n} (hwW : w ∈ W)
    (hw : (proc E σ v md).activates s x w = true)
    (hv : (proc E σ v md).activates s x v = true) :
    (Sum.inr (S3MkTargetData x w
        (S3ChosenBlock (proc E σ v md) s x w) (S3ChosenBlock (proc E σ v md) s x v)) : S3ChargeRaw n)
      ∈ S3ChargeCandidates E σ v W K x := by
  classical
  have hB := S3ChosenBlock_spec (proc E σ v md) s x w hw
  have hV := S3ChosenBlock_spec (proc E σ v md) s x v hv
  unfold S3ChargeCandidates
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  simp only [S3RawChargeCandidate]
  exact ⟨rfl, hxW, hwW, hB.1, hV.1, hB.2.1, hV.2.1, hB.2.2.1, hV.2.2.1⟩

/-- S3b for raw indexed charges. -/
theorem S3Raw_pointwise_charge (E : Finset (Finset (Fin n))) (σ : Equiv.Perm (Fin n))
    (v : Fin n) (md : Bool) (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (N : ℕ) (W K : Finset (Fin n)) (hKW : K ⊆ W)
    (x : Fin n) (xs : List (Fin n)) (s : State (Fin n)) (hs : WeightBounded ρ s)
    (hchosen : ∀ u ∈ s.chosen, u ∉ xs)
    (hxs : ∀ y ∈ xs, (σ x : ℕ) < (σ y : ℕ)) :
    stepU (proc E σ v md) ρ W K N (x :: xs) 0 s ≤
      (1 / (1 - ρ) ^ N) *
        ∑ c ∈ S3ChargeCandidates E σ v W K x,
          trackedProduct (S3ChargeDecorated W K c).1 (S3ChargeDecorated W K c).2
            (x :: xs) s := by
  classical
  let P := proc E σ v md
  let A := trackedActivated P W s x
  have hfactor : 0 ≤ 1 / (1 - ρ) ^ N :=
    div_nonneg zero_le_one (pow_nonneg (by linarith : 0 ≤ 1 - ρ) N)
  have hterm_nonneg : ∀ c : S3ChargeRaw n,
      0 ≤ trackedProduct (S3ChargeDecorated W K c).1 (S3ChargeDecorated W K c).2
        (x :: xs) s :=
    fun c => trackedProduct_nonneg _ _ _ s (fun u => (hs u).1)
  have hsum_nonneg : 0 ≤ ∑ c ∈ S3ChargeCandidates E σ v W K x,
      trackedProduct (S3ChargeDecorated W K c).1 (S3ChargeDecorated W K c).2
        (x :: xs) s :=
    Finset.sum_nonneg fun c _ => hterm_nonneg c
  by_cases hxW : x ∈ W
  · have hzero : stepU P ρ W K N (x :: xs) 0 s = 0 := by
      simp [stepU, hxW]
    rw [hzero]
    exact mul_nonneg hfactor hsum_nonneg
  · by_cases hM : 1 ≤ A.card
    · -- actual charge sum via m4's generic stepU_le_charge_sum
      let R : Fin n → Fin n → Finset (Fin n) := fun w w' =>
        (S3ChosenBlock P s x w).erase x ∪ (S3ChosenBlock P s x w').erase x
      have hpair : ∀ c ∈ A.offDiag, ChargeReady P W K xs s x (R c.1 c.2) := by
        intro c hc
        have hc' := Finset.mem_offDiag.mp hc
        have hwact : P.activates s x c.1 = true := by
          have hm := hc'.1
          change c.1 ∈ W.filter (fun w => P.activates s x w = true) at hm
          exact (Finset.mem_filter.mp hm).2
        have hw'act : P.activates s x c.2 = true := by
          have hm := hc'.2.1
          change c.2 ∈ W.filter (fun w => P.activates s x w = true) at hm
          exact (Finset.mem_filter.mp hm).2
        exact S3ChosenBlock_chargeReady P W K xs s x c.1 c.2 hKW hchosen hwact hw'act
      have htarget : ∀ w ∈ targetChargeIndices P W s x,
          ChargeReady P W K xs s x (R w P.target) := by
        intro w hw
        have hcond : A.card = 1 ∧ P.forcedOut s x := by
          by_contra h
          have hz : targetChargeIndices P W s x = ∅ := by
            unfold targetChargeIndices
            rw [if_neg h]
          rw [hz] at hw
          exact Finset.notMem_empty w hw
        have hmw : w ∈ A := by
          have hti : targetChargeIndices P W s x = A := by
            unfold targetChargeIndices
            rw [if_pos hcond]
          rwa [hti] at hw
        have hwact : P.activates s x w = true := by
          change w ∈ W.filter (fun z => P.activates s x z = true) at hmw
          exact (Finset.mem_filter.mp hmw).2
        have hvact : P.activates s x P.target = true :=
          activates_target_of_forcedOut P s x hcond.2
        exact S3ChosenBlock_chargeReady P W K xs s x w P.target hKW hchosen hwact hvact
      have hpoint := stepU_le_charge_sum P ρ W K N xs 0 s x R hxW hM hs hρ₀ hρ₁
        hpair htarget
      simp only [pow_zero, one_mul] at hpoint
      refine le_trans hpoint ?_
      apply mul_le_mul_of_nonneg_left _ hfactor
      -- compare actual charge sums with the raw candidate sum
      let pairRaw : Fin n × Fin n → S3ChargeRaw n := fun c =>
        Sum.inl (S3MkPairData x c.1 c.2 (S3ChosenBlock P s x c.1) (S3ChosenBlock P s x c.2))
      let targRaw : Fin n → S3ChargeRaw n := fun w =>
        Sum.inr (S3MkTargetData x w (S3ChosenBlock P s x w) (S3ChosenBlock P s x P.target))
      have hpair_mem : ∀ c ∈ A.offDiag, pairRaw c ∈ S3ChargeCandidates E σ v W K x := by
        intro c hc
        have hc' := Finset.mem_offDiag.mp hc
        have hwact : P.activates s x c.1 = true := by
          have hm := hc'.1
          change c.1 ∈ W.filter (fun w => P.activates s x w = true) at hm
          exact (Finset.mem_filter.mp hm).2
        have hw'act : P.activates s x c.2 = true := by
          have hm := hc'.2.1
          change c.2 ∈ W.filter (fun w => P.activates s x w = true) at hm
          exact (Finset.mem_filter.mp hm).2
        have hwW : c.1 ∈ W := by
          have hm := hc'.1
          change c.1 ∈ W.filter (fun w => P.activates s x w = true) at hm
          exact (Finset.mem_filter.mp hm).1
        have hw'W : c.2 ∈ W := by
          have hm := hc'.2.1
          change c.2 ∈ W.filter (fun w => P.activates s x w = true) at hm
          exact (Finset.mem_filter.mp hm).1
        exact S3Raw_pairCandidate_of_activated E σ v md W K x s hxW hwW hw'W hc'.2.2
          hwact hw'act
      have htarget_mem : ∀ w ∈ targetChargeIndices P W s x,
          targRaw w ∈ S3ChargeCandidates E σ v W K x := by
        intro w hw
        have hcond : A.card = 1 ∧ P.forcedOut s x := by
          by_contra h
          have hz : targetChargeIndices P W s x = ∅ := by
            unfold targetChargeIndices
            rw [if_neg h]
          rw [hz] at hw
          exact Finset.notMem_empty w hw
        have hmw : w ∈ A := by
          have hti : targetChargeIndices P W s x = A := by
            unfold targetChargeIndices
            rw [if_pos hcond]
          rwa [hti] at hw
        have hwact : P.activates s x w = true := by
          change w ∈ W.filter (fun z => P.activates s x z = true) at hmw
          exact (Finset.mem_filter.mp hmw).2
        have hwW : w ∈ W := by
          change w ∈ W.filter (fun z => P.activates s x z = true) at hmw
          exact (Finset.mem_filter.mp hmw).1
        have hvact : P.activates s x P.target = true :=
          activates_target_of_forcedOut P s x hcond.2
        exact S3Raw_targetCandidate_of_activated E σ v md W K x s hxW hwW hwact hvact
      have hpair_inj : ∀ a ∈ A.offDiag, ∀ b ∈ A.offDiag,
          pairRaw a = pairRaw b → a = b := by
        intro a _ b _ hab
        have hdata := Sum.inl.inj hab
        have h1 := congrArg PairChargeData.w₁ hdata
        have h2 := congrArg PairChargeData.w₂ hdata
        exact Prod.ext h1 h2
      have htarget_inj : ∀ a ∈ targetChargeIndices P W s x,
          ∀ b ∈ targetChargeIndices P W s x, targRaw a = targRaw b → a = b := by
        intro a _ b _ hab
        have hdata := Sum.inr.inj hab
        exact congrArg TargetChargeData.w hdata
      let F : S3ChargeRaw n → ℝ := fun c =>
        trackedProduct (S3ChargeDecorated W K c).1 (S3ChargeDecorated W K c).2 (x :: xs) s
      have hpair_le : (∑ c ∈ A.offDiag,
          trackedProduct (insert x (W ∪ R c.1 c.2)) (insert x K) (x :: xs) s) =
          ∑ c ∈ A.offDiag.image pairRaw, F c := by
        rw [Finset.sum_image hpair_inj]
        apply Finset.sum_congr rfl
        intro c hc
        rfl
      have htarget_le : (∑ w ∈ targetChargeIndices P W s x,
          trackedProduct (insert x (W ∪ R w P.target)) (insert x K) (x :: xs) s) =
          ∑ w ∈ (targetChargeIndices P W s x).image targRaw, F w := by
        rw [Finset.sum_image htarget_inj]
        apply Finset.sum_congr rfl
        intro w hw
        rfl
      have himage_sub : A.offDiag.image pairRaw ∪
          (targetChargeIndices P W s x).image targRaw ⊆ S3ChargeCandidates E σ v W K x := by
        intro c hc
        rcases Finset.mem_union.mp hc with hc | hc
        · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hc
          exact hpair_mem a ha
        · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hc
          exact htarget_mem a ha
      have hdisj : Disjoint (A.offDiag.image pairRaw)
          ((targetChargeIndices P W s x).image targRaw) := by
        apply Finset.disjoint_left.mpr
        intro c hc1 hc2
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hc1
        obtain ⟨b, hb, hbeq⟩ := Finset.mem_image.mp hc2
        have : (Sum.inr (S3MkTargetData x b (S3ChosenBlock P s x b)
            (S3ChosenBlock P s x P.target)) : S3ChargeRaw n) =
            Sum.inl (S3MkPairData x a.1 a.2 (S3ChosenBlock P s x a.1)
              (S3ChosenBlock P s x a.2)) := hbeq
        exact Sum.inr_ne_inl this
      calc
        (∑ c ∈ A.offDiag,
            trackedProduct (insert x (W ∪ R c.1 c.2)) (insert x K) (x :: xs) s) +
            ∑ w ∈ targetChargeIndices P W s x,
              trackedProduct (insert x (W ∪ R w P.target)) (insert x K) (x :: xs) s
            = (∑ c ∈ A.offDiag.image pairRaw, F c) +
                ∑ c ∈ (targetChargeIndices P W s x).image targRaw, F c := by
              rw [hpair_le, htarget_le]
        _ = ∑ c ∈ A.offDiag.image pairRaw ∪
              (targetChargeIndices P W s x).image targRaw, F c := by
              rw [Finset.sum_union hdisj]
        _ ≤ ∑ c ∈ S3ChargeCandidates E σ v W K x, F c :=
              Finset.sum_le_sum_of_subset_of_nonneg himage_sub
                (fun c _ _ => hterm_nonneg c)
    · have hM0 : A.card = 0 := by omega
      have hcond : ¬ (x ∉ W ∧ 1 ≤ (trackedActivated P W s x).card) := by
        intro h; exact hM h.2
      have hzero : stepU P ρ W K N (x :: xs) 0 s = 0 := by
        simp only [stepU]
        rw [if_neg]
        intro h
        exact hM h.2
      rw [hzero]
      exact mul_nonneg hfactor hsum_nonneg

end PaperB.L20
