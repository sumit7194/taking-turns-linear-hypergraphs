import L20Defs
import N2CappedStep

open Finset
open scoped BigOperators
open PaperB.LemmaT

noncomputable section
namespace PaperB.L20

universe u
variable {V : Type u} [DecidableEq V]

/-- Target charges are used only at a forced step with exactly one activated
vertex of `W`. -/
def targetChargeIndices (P : Process V) (W : Finset V) (s : State V) (x : V) : Finset V :=
  if (trackedActivated P W s x).card = 1 ∧ P.forcedOut s x then
    trackedActivated P W s x
  else ∅

lemma penalty_le_charge_count (A B : Finset V) (δ : ℕ) (hδ : δ ≤ 1)
    (hB : B = if A.card = 1 ∧ δ = 1 then A else ∅) :
    PaperB.penalty A.card δ ≤ A.offDiag.card + B.card := by
  classical
  have hBcard : B.card = if A.card = 1 ∧ δ = 1 then 1 else 0 := by
    rw [hB]
    split_ifs with h
    · simp [h.1]
    · simp
  rw [Finset.offDiag_card, hBcard]
  by_cases h0 : A.card = 0
  · simp [PaperB.penalty, h0] <;> omega
  by_cases h1 : A.card = 1
  · by_cases hd : δ = 1
    · simp [PaperB.penalty, h1, hd]
    · have hd0 : δ = 0 := by omega
      simp [PaperB.penalty, h1, hd, hd0]
  · have h2 : 2 ≤ A.card := by omega
    have ht : (if A.card = 1 ∧ δ = 1 then 1 else 0) = 0 := by simp [h1]
    rw [ht, Nat.add_zero]
    have hsq : A.card + A.card ≤ A.card * A.card := by nlinarith
    simp only [PaperB.penalty]
    omega

/-- The penalty is bounded by the sum of ordered-pair charges and the optional
singleton target charges. -/
lemma penalty_mul_le_charge_sum (A B : Finset V) (δ : ℕ) (hδ : δ ≤ 1)
    (hB : B = if A.card = 1 ∧ δ = 1 then A else ∅)
    (z : ℝ) (hz : 0 ≤ z) (f : V × V → ℝ) (g : V → ℝ)
    (hf : ∀ c ∈ A.offDiag, z ≤ f c) (hg : ∀ w ∈ B, z ≤ g w) :
    (PaperB.penalty A.card δ : ℝ) * z ≤
      (∑ c ∈ A.offDiag, f c) + ∑ w ∈ B, g w := by
  classical
  have hcount := penalty_le_charge_count A B δ hδ hB
  have hmul : (PaperB.penalty A.card δ : ℝ) * z ≤
      ((A.offDiag.card + B.card : ℕ) : ℝ) * z :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcount) hz
  have hpair : (A.offDiag.card : ℝ) * z ≤ ∑ c ∈ A.offDiag, f c := by
    calc
      (A.offDiag.card : ℝ) * z = ∑ _c ∈ A.offDiag, z := by simp
      _ ≤ ∑ c ∈ A.offDiag, f c := Finset.sum_le_sum hf
  have htarget : (B.card : ℝ) * z ≤ ∑ w ∈ B, g w := by
    calc
      (B.card : ℝ) * z = ∑ _w ∈ B, z := by simp
      _ ≤ ∑ w ∈ B, g w := Finset.sum_le_sum hg
  calc
    (PaperB.penalty A.card δ : ℝ) * z ≤ ((A.offDiag.card + B.card : ℕ) : ℝ) * z := hmul
    _ = (A.offDiag.card : ℝ) * z + (B.card : ℝ) * z := by push_cast; ring
    _ ≤ (∑ c ∈ A.offDiag, f c) + (B.card : ℝ) * z := add_le_add hpair (le_refl _)
    _ ≤ (∑ c ∈ A.offDiag, f c) + ∑ w ∈ B, g w := add_le_add (le_refl _) htarget

/-- Conditions needed to apply the one-charge inequality to a prerequisite
set `R`. -/
def ChargeReady (P : Process V) (W K : Finset V) (xs : List V)
    (s : State V) (x : V) (R : Finset V) : Prop :=
  x ∉ R ∧ (∀ u ∈ R, u ∉ W → u ∉ xs) ∧ (∀ u ∈ R, u ∉ W → u ∉ K) ∧
    ∀ u ∈ R, u ∉ W → u ∈ s.chosen

/-- Pointwise charge bound for `stepU`, with a state-independent prerequisite
function `R`. The two `ChargeReady` hypotheses are discharged for activation
blocks in the process-specific part below. -/
lemma stepU_le_charge_sum (P : Process V) (ρ : ℝ)
    (W K : Finset V) (N : ℕ) (xs : List V) (l : ℕ) (s : State V) (x : V)
    (R : V → V → Finset V) (hxW : x ∉ W)
    (hM : 1 ≤ (trackedActivated P W s x).card)
    (hs : WeightBounded ρ s) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hpair : ∀ c ∈ (trackedActivated P W s x).offDiag,
      ChargeReady P W K xs s x (R c.1 c.2))
    (htarget : ∀ w ∈ targetChargeIndices P W s x,
      ChargeReady P W K xs s x (R w P.target)) :
    stepU P ρ W K N (x :: xs) l s ≤
      (1 - ρ) ^ l * (1 / (1 - ρ) ^ N) *
        ((∑ c ∈ (trackedActivated P W s x).offDiag,
            trackedProduct (insert x (W ∪ R c.1 c.2)) (insert x K) (x :: xs) s) +
          ∑ w ∈ targetChargeIndices P W s x,
            trackedProduct (insert x (W ∪ R w P.target)) (insert x K) (x :: xs) s) := by
  classical
  let A := trackedActivated P W s x
  let B := targetChargeIndices P W s x
  let z := P.q ρ s x * trackedProduct W K (x :: xs) s
  have hZ : 0 ≤ trackedProduct W K (x :: xs) s :=
    trackedProduct_nonneg W K (x :: xs) s (fun w => (hs w).1)
  have hq : 0 ≤ P.q ρ s x := P.q_nonneg ρ s x (hs x).1 hρ₀
  have hz : 0 ≤ z := mul_nonneg hq hZ
  have hB : B = if A.card = 1 ∧ (if P.forcedOut s x then 1 else 0) = 1 then A else ∅ := by
    simp [A, B, targetChargeIndices]
  have hf : ∀ c ∈ A.offDiag, z ≤
      trackedProduct (insert x (W ∪ R c.1 c.2)) (insert x K) (x :: xs) s := by
    intro c hc
    rcases hpair c hc with ⟨hxR, huntreated, hunmarked, hchosen⟩
    exact process_q_trackedProduct_charge P ρ W (R c.1 c.2) K xs s x hxW hxR
      huntreated hunmarked hchosen hs
  have hg : ∀ w ∈ B, z ≤
      trackedProduct (insert x (W ∪ R w P.target)) (insert x K) (x :: xs) s := by
    intro w hw
    rcases htarget w hw with ⟨hxR, huntreated, hunmarked, hchosen⟩
    exact process_q_trackedProduct_charge P ρ W (R w P.target) K xs s x hxW hxR
      huntreated hunmarked hchosen hs
  have hsum := penalty_mul_le_charge_sum A B (if P.forcedOut s x then 1 else 0)
    (by split_ifs <;> omega) hB z hz
    (fun c => trackedProduct (insert x (W ∪ R c.1 c.2)) (insert x K) (x :: xs) s)
    (fun w => trackedProduct (insert x (W ∪ R w P.target)) (insert x K) (x :: xs) s)
    hf hg
  have hb : 0 ≤ (1 - ρ) ^ l * (1 / (1 - ρ) ^ N) := by
    have hpos : 0 < 1 - ρ := by linarith
    positivity
  have hmul := mul_le_mul_of_nonneg_left hsum hb
  simp only [stepU, hxW, true_and, hM, ite_true]
  dsimp only [A, B, z] at hmul
  calc
    (1 - ρ) ^ l * (PaperB.penalty (trackedActivated P W s x).card
          (if P.forcedOut s x then 1 else 0) : ℕ) * P.q ρ s x *
        (1 / (1 - ρ) ^ N) * trackedProduct W K (x :: xs) s =
      ((1 - ρ) ^ l * (1 / (1 - ρ) ^ N)) *
        ((PaperB.penalty (trackedActivated P W s x).card
          (if P.forcedOut s x then 1 else 0) : ℕ) : ℝ) *
          (P.q ρ s x * trackedProduct W K (x :: xs) s) := by ring
    _ ≤ _ := by simpa only [mul_assoc] using hmul

/-- A canonical activation block, chosen from the hypergraph and the order
alone. The current state enters only through the proof that its prerequisites
have been chosen. -/
noncomputable def activationBlock (P : Process V) (x w : V) : Finset V :=
  if h : ∃ S ∈ P.blocks w, x ∈ S ∧ ∀ y ∈ S, P.rank y ≤ P.rank x then
    Classical.choose h
  else ∅

/-- Uniqueness of blocks at `(x,w)` makes the canonical choice agree with the
block witnessing activation. -/
lemma activationBlock_spec (P : Process V) (s : State V) (x w : V)
    (hunique : ∀ S ∈ P.blocks w, ∀ T ∈ P.blocks w, x ∈ S → x ∈ T → S = T)
    (hact : P.activates s x w = true) :
    activationBlock P x w ∈ P.blocks w ∧ x ∈ activationBlock P x w ∧
      (∀ y ∈ activationBlock P x w, P.rank y ≤ P.rank x) ∧
      (activationBlock P x w).erase x ⊆ s.chosen := by
  classical
  unfold Process.activates at hact
  simp only [decide_eq_true_eq] at hact
  rcases hact with ⟨_, S, hS, hxS, hmax, hchosen⟩
  have hex : ∃ T ∈ P.blocks w, x ∈ T ∧ ∀ y ∈ T, P.rank y ≤ P.rank x :=
    ⟨S, hS, hxS, hmax⟩
  have hspec := Classical.choose_spec hex
  have heq : activationBlock P x w = S := by
    simp only [activationBlock, dif_pos hex]
    exact hunique _ hspec.1 _ hS hspec.2.1 hxS
  rw [heq]
  exact ⟨hS, hxS, hmax, hchosen⟩

/-- Prerequisites for a pair or target charge. This depends on `P`, `x`, and
the two activated vertices, but not on the current state. -/
def activationPrereqs (P : Process V) (x w w' : V) : Finset V :=
  (activationBlock P x w).erase x ∪ (activationBlock P x w').erase x

lemma chargeReady_activationPrereqs (P : Process V) (W K : Finset V)
    (xs : List V) (s : State V) (x w w' : V)
    (hKW : K ⊆ W) (hchosenFuture : ∀ u ∈ s.chosen, u ∉ xs)
    (hunique : ∀ S ∈ P.blocks w, ∀ T ∈ P.blocks w, x ∈ S → x ∈ T → S = T)
    (hunique' : ∀ S ∈ P.blocks w', ∀ T ∈ P.blocks w', x ∈ S → x ∈ T → S = T)
    (hw : P.activates s x w = true) (hw' : P.activates s x w' = true) :
    ChargeReady P W K xs s x (activationPrereqs P x w w') := by
  classical
  have hB := activationBlock_spec P s x w hunique hw
  have hB' := activationBlock_spec P s x w' hunique' hw'
  have hchosen : ∀ u ∈ activationPrereqs P x w w', u ∈ s.chosen := by
    intro u hu
    rcases Finset.mem_union.mp hu with hu | hu
    · exact hB.2.2.2 hu
    · exact hB'.2.2.2 hu
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [activationPrereqs]
  · intro u hu _
    exact hchosenFuture u (hchosen u hu)
  · intro u hu huW huK
    exact huW (hKW huK)
  · intro u hu _
    exact hchosen u hu

/-- In a linear hypergraph, two blocks of the same vertex meeting at `x` are
equal: their originating edges share both `x` and the block owner. -/
lemma blocks_eq_of_common_mem {n : ℕ} {E : Finset (Finset (Fin n))}
    {σ : Equiv.Perm (Fin n)} {w x : Fin n} {S T : Finset (Fin n)}
    (hlinear : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → (e ∩ f).card ≤ 1)
    (hS : S ∈ blocks E σ w) (hT : T ∈ blocks E σ w)
    (hxS : x ∈ S) (hxT : x ∈ T) : S = T := by
  classical
  rcases Finset.mem_image.mp hS with ⟨e, he, hSe⟩
  rcases Finset.mem_image.mp hT with ⟨f, hf, hTf⟩
  have he' := Finset.mem_filter.mp he
  have hf' := Finset.mem_filter.mp hf
  have hxe : x ∈ e := by
    rw [← hSe] at hxS
    exact (Finset.mem_erase.mp hxS).2
  have hxf : x ∈ f := by
    rw [← hTf] at hxT
    exact (Finset.mem_erase.mp hxT).2
  have hxw : x ≠ w := by
    rw [← hSe] at hxS
    exact (Finset.mem_erase.mp hxS).1
  have hef : e = f := by
    by_contra hne
    have hsub : ({x, w} : Finset (Fin n)) ⊆ e ∩ f := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hxe, hxf⟩
      · exact Finset.mem_inter.mpr ⟨he'.2.1, hf'.2.1⟩
    have hcard := Finset.card_le_card hsub
    have htwo : ({x, w} : Finset (Fin n)).card = 2 := by simp [hxw]
    have hlin := hlinear e he'.1 f hf'.1 hne
    omega
  rw [← hSe, ← hTf, hef]

lemma activates_target_of_forcedOut (P : Process V) (s : State V) (x : V)
    (hf : P.forcedOut s x = true) : P.activates s x P.target = true := by
  unfold Process.forcedOut at hf
  cases hm : P.modified <;> cases hr : decide (P.rank x < P.rank P.target) <;>
    cases ha : P.activates s x P.target <;> simp_all

/-- The pointwise charge theorem for the actual hypergraph process. -/
lemma stepU_le_activation_charge_sum {n : ℕ} (E : Finset (Finset (Fin n)))
    (r d : ℕ) (σ : Equiv.Perm (Fin n)) (hE : Ordered E r d σ)
    (v : Fin n) (md : Bool) (ρ : ℝ) (W K : Finset (Fin n)) (N : ℕ)
    (xs : List (Fin n)) (l : ℕ) (s : State (Fin n)) (x : Fin n)
    (hKW : K ⊆ W) (hchosenFuture : ∀ u ∈ s.chosen, u ∉ xs)
    (hxW : x ∉ W) (hM : 1 ≤ (trackedActivated (proc E σ v md) W s x).card)
    (hs : WeightBounded ρ s) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    stepU (proc E σ v md) ρ W K N (x :: xs) l s ≤
      (1 - ρ) ^ l * (1 / (1 - ρ) ^ N) *
        ((∑ c ∈ (trackedActivated (proc E σ v md) W s x).offDiag,
            trackedProduct
              (insert x (W ∪ activationPrereqs (proc E σ v md) x c.1 c.2))
              (insert x K) (x :: xs) s) +
          ∑ w ∈ targetChargeIndices (proc E σ v md) W s x,
            trackedProduct
              (insert x (W ∪ activationPrereqs (proc E σ v md) x w v))
              (insert x K) (x :: xs) s) := by
  classical
  let P := proc E σ v md
  apply stepU_le_charge_sum P ρ W K N xs l s x (activationPrereqs P x)
    hxW hM hs hρ₀ hρ₁
  · intro c hc
    have hc' := Finset.mem_offDiag.mp hc
    have hw : P.activates s x c.1 = true := by
      have hm := hc'.1
      change c.1 ∈ W.filter (fun w => P.activates s x w = true) at hm
      exact (Finset.mem_filter.mp hm).2
    have hw' : P.activates s x c.2 = true := by
      have hm := hc'.2.1
      change c.2 ∈ W.filter (fun w => P.activates s x w = true) at hm
      exact (Finset.mem_filter.mp hm).2
    apply chargeReady_activationPrereqs P W K xs s x c.1 c.2 hKW hchosenFuture
      _ _ hw hw'
    · intro S hS T hT hxS hxT
      exact blocks_eq_of_common_mem hE.linear hS hT hxS hxT
    · intro S hS T hT hxS hxT
      exact blocks_eq_of_common_mem hE.linear hS hT hxS hxT
  · intro w hw
    have hcond : (trackedActivated P W s x).card = 1 ∧ P.forcedOut s x := by
      by_cases h : (trackedActivated P W s x).card = 1 ∧ P.forcedOut s x
      · exact h
      · simp [targetChargeIndices, h] at hw
    have hactw : P.activates s x w = true := by
      have hm : w ∈ trackedActivated P W s x := by
        simpa [targetChargeIndices, hcond] using hw
      change w ∈ W.filter (fun z => P.activates s x z = true) at hm
      exact (Finset.mem_filter.mp hm).2
    have hactv : P.activates s x v = true :=
      activates_target_of_forcedOut P s x hcond.2
    apply chargeReady_activationPrereqs P W K xs s x w v hKW hchosenFuture
      _ _ hactw hactv
    · intro S hS T hT hxS hxT
      exact blocks_eq_of_common_mem hE.linear hS hT hxS hxT
    · intro S hS T hT hxS hxT
      exact blocks_eq_of_common_mem hE.linear hS hT hxS hxT

end PaperB.L20
