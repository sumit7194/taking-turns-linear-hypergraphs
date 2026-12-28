import L20Defs
import S3RawBridge
import H1_FProps

/-!
# H1 helper: structural properties of S3 charge candidates

Elementary facts about the candidates of `S3Interface.lean` that are needed to
bridge S3b to S3c: their marked set is a subset of their decorated set, their
size lies in `[N+1, N+(2r-1)]`, their vertices lie before `v`, and the
expectation of a candidate product is bounded by `α^j F(j)`.
-/

open Finset
open scoped BigOperators
open PaperB.LemmaT

noncomputable section
namespace PaperB.L20

variable {n : ℕ}

/-- A block of a `(r+1)`-uniform hypergraph has `r` elements. -/
lemma H1_block_card {E : Finset (Finset (Fin n))} {r d : ℕ} {σ : Equiv.Perm (Fin n)}
    (hE : Ordered E r d σ) {w : Fin n} {S : Finset (Fin n)} (hS : S ∈ blocks E σ w) :
    S.card = r := by
  classical
  rcases Finset.mem_image.mp hS with ⟨e, he, hSe⟩
  rcases Finset.mem_filter.mp he with ⟨heE, hwe, hmax⟩
  have hw : w ∈ e := hwe
  rw [← hSe, Finset.card_erase_of_mem hw, hE.uniform e heE]
  omega

lemma H1_insert_K_subset_insert {x : Fin n} {W K A B : Finset (Fin n)} (hKW : K ⊆ W) :
    insert x K ⊆ insert x (W ∪ (A ∪ B)) := by
  intro y hy
  simp only [Finset.mem_insert, Finset.mem_union] at hy ⊢
  rcases hy with rfl | hyK
  · exact Or.inl rfl
  · exact Or.inr (Or.inl (hKW hyK))

/-- The marked set of a charge candidate is contained in its decorated set. -/
lemma H1_candidate_subset {E : Finset (Finset (Fin n))} {σ : Equiv.Perm (Fin n)}
    {v : Fin n} {W K : Finset (Fin n)} {x : Fin n}
    {c : Finset (Fin n) × Finset (Fin n)}
    (hKW : K ⊆ W) (hc : S3ChargeCandidate E σ v W K x c) : c.2 ⊆ c.1 := by
  rcases hc with h | h
  · unfold S3PairCandidate at h
    rcases h with ⟨hc2, hxW, w, hwW, w', hw'W, hne, S, hS, T, hT, hxS, hxT, hmaxS, hmaxT, hc1⟩
    rw [hc2, hc1]
    exact H1_insert_K_subset_insert (A := S.erase x) (B := T.erase x) hKW
  · unfold S3TargetCandidate at h
    rcases h with ⟨hc2, hxW, w, hwW, S, hS, T, hT, hxS, hxT, hmaxS, hmaxT, hc1⟩
    rw [hc2, hc1]
    exact H1_insert_K_subset_insert (A := S.erase x) (B := T.erase x) hKW

/-- Every vertex of a charge candidate at an admissible `x` is before `v`. -/
lemma H1_candidate_lt_v {E : Finset (Finset (Fin n))} {σ : Equiv.Perm (Fin n)}
    {v : Fin n} {W K : Finset (Fin n)} {x : Fin n}
    {c : Finset (Fin n) × Finset (Fin n)}
    (hx : (σ x : ℕ) < (σ v : ℕ))
    (hW : ∀ w ∈ W, (σ w : ℕ) < (σ v : ℕ))
    (hc : S3ChargeCandidate E σ v W K x c) :
    ∀ y ∈ c.1, (σ y : ℕ) < (σ v : ℕ) := by
  have key : ∀ S T : Finset (Fin n),
      (∀ y ∈ S, (σ y : ℕ) ≤ (σ x : ℕ)) →
      (∀ y ∈ T, (σ y : ℕ) ≤ (σ x : ℕ)) →
      ∀ y ∈ insert x (W ∪ (S.erase x ∪ T.erase x)), (σ y : ℕ) < (σ v : ℕ) := by
    intro S T hmaxS hmaxT y hy
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_erase] at hy
    rcases hy with rfl | hyW | hyS | hyT
    · exact hx
    · exact hW y hyW
    · exact lt_of_le_of_lt (hmaxS y hyS.2) hx
    · exact lt_of_le_of_lt (hmaxT y hyT.2) hx
  rcases hc with h | h
  · unfold S3PairCandidate at h
    rcases h with ⟨hc2, hxW, w, hwW, w', hw'W, hne, S, hS, T, hT, hxS, hxT, hmaxS, hmaxT, hc1⟩
    rw [hc1]
    exact key S T hmaxS hmaxT
  · unfold S3TargetCandidate at h
    rcases h with ⟨hc2, hxW, w, hwW, S, hS, T, hT, hxS, hxT, hmaxS, hmaxT, hc1⟩
    rw [hc1]
    exact key S T hmaxS hmaxT

private lemma H1_insert_union_card_bounds {x : Fin n} {W S T : Finset (Fin n)}
    {r N : ℕ} (hN : W.card = N) (hxW : x ∉ W)
    (hScard : S.card = r) (hTcard : T.card = r) (hxS : x ∈ S) (hxT : x ∈ T) :
    N + 1 ≤ (insert x (W ∪ (S.erase x ∪ T.erase x))).card ∧
      (insert x (W ∪ (S.erase x ∪ T.erase x))).card ≤ N + (2 * r - 1) := by
  classical
  have hSx : (S.erase x).card = r - 1 := by
    rw [Finset.card_erase_of_mem hxS, hScard]
  have hTx : (T.erase x).card = r - 1 := by
    rw [Finset.card_erase_of_mem hxT, hTcard]
  have hxnot : x ∉ W ∪ (S.erase x ∪ T.erase x) := by
    simp [hxW]
  have hcard : (insert x (W ∪ (S.erase x ∪ T.erase x))).card =
      (W ∪ (S.erase x ∪ T.erase x)).card + 1 :=
    Finset.card_insert_of_notMem hxnot
  have hUcard : (W ∪ (S.erase x ∪ T.erase x)).card ≤ N + (r - 1) + (r - 1) := by
    calc
      (W ∪ (S.erase x ∪ T.erase x)).card ≤
          W.card + (S.erase x ∪ T.erase x).card := Finset.card_union_le _ _
      _ ≤ W.card + ((S.erase x).card + (T.erase x).card) := by
        have := Finset.card_union_le (S.erase x) (T.erase x)
        omega
      _ = N + (r - 1) + (r - 1) := by rw [hN, hSx, hTx]; omega
  have hNle : N ≤ (W ∪ (S.erase x ∪ T.erase x)).card := by
    calc N = W.card := hN.symm
      _ ≤ (W ∪ (S.erase x ∪ T.erase x)).card :=
        Finset.card_le_card Finset.subset_union_left
  have hr1 : 1 ≤ r := by
    have hpos : 0 < S.card := Finset.card_pos.mpr ⟨x, hxS⟩
    omega
  constructor <;> omega

/-- The decorated size of a structural charge candidate is between `N+1` and
`N + (2r-1)`. -/
lemma H1_candidate_card_bounds {E : Finset (Finset (Fin n))} {r d : ℕ}
    {σ : Equiv.Perm (Fin n)} (hE : Ordered E r d σ) {v : Fin n}
    {W K : Finset (Fin n)} {x : Fin n} {N : ℕ}
    {c : Finset (Fin n) × Finset (Fin n)}
    (hN : W.card = N) (hxW : x ∉ W)
    (hc : S3ChargeCandidate E σ v W K x c) :
    N + 1 ≤ c.1.card ∧ c.1.card ≤ N + (2 * r - 1) := by
  rcases hc with h | h
  · unfold S3PairCandidate at h
    rcases h with ⟨hc2, hxW', w, hwW, w', hw'W, hne, S, hS, T, hT, hxS, hxT, hmaxS, hmaxT, hc1⟩
    rw [hc1]
    exact H1_insert_union_card_bounds hN hxW (H1_block_card hE hS) (H1_block_card hE hT) hxS hxT
  · unfold S3TargetCandidate at h
    rcases h with ⟨hc2, hxW', w, hwW, S, hS, T, hT, hxS, hxT, hmaxS, hmaxT, hc1⟩
    rw [hc1]
    exact H1_insert_union_card_bounds hN hxW (H1_block_card hE hS) (H1_block_card hE hT) hxS hxT

/-- Raw indexed form of the decorated-cardinality bounds. -/
lemma H1_raw_candidate_card_bounds {E : Finset (Finset (Fin n))} {r d : ℕ}
    {σ : Equiv.Perm (Fin n)} (hE : Ordered E r d σ) {v : Fin n}
    {W K : Finset (Fin n)} {x : Fin n} {N : ℕ} {c : S3ChargeRaw n}
    (hN : W.card = N) (hc : S3RawChargeCandidate E σ v W x c) :
    N + 1 ≤ (S3ChargeDecorated W K c).1.card ∧
      (S3ChargeDecorated W K c).1.card ≤ N + (2 * r - 1) := by
  exact H1_candidate_card_bounds hE hN (S3RawChargeCandidate_not_mem_W hc)
    (S3RawChargeCandidate_output (K := K) hc)

/-- Splitting the prefix at `i` and appending `future` recovers `before σ v`. -/
lemma H1_take_drop_split {σ : Equiv.Perm (Fin n)} {v : Fin n}
    (past future : List (Fin n)) (hpast : past ++ future = before σ v) (i : ℕ) :
    past.take i ++ (past.drop i ++ future) = before σ v := by
  rw [← List.append_assoc, List.take_append_drop, hpast]

/-- The expectation of a candidate decorated product at time `i` is bounded by
`α^{|W'|} F(|W'|)`. -/
lemma H1_candidate_expectation_le_F (E : Finset (Finset (Fin n))) (σ : Equiv.Perm (Fin n))
    (v : Fin n) (md : Bool) (α ρ : ℝ) (hα : 0 < α) (hαρ : α ≤ ρ) (hρ : ρ < 1)
    (N : ℕ) (W K : Finset (Fin n)) (past future : List (Fin n))
    (hpast : past ++ future = before σ v) (hcard : W.card = N)
    (hKW : K ⊆ W) (hW : ∀ w ∈ W, (σ w : ℕ) < (σ v : ℕ))
    {i : ℕ} (hi : i < past.length)
    {c : S3ChargeRaw n} (hc : c ∈ S3ChargeCandidates E σ v W K (past[i])) :
    (proc E σ v md).expectation ρ
        (trackedProduct (S3ChargeDecorated W K c).1 (S3ChargeDecorated W K c).2
          (past.drop i ++ future)) (past.take i) (initial α) ≤
      α ^ ((S3ChargeDecorated W K c).1.card) *
        F E σ v md α ρ ((S3ChargeDecorated W K c).1.card) := by
  classical
  have hraw : S3RawChargeCandidate E σ v W (past[i]) c := mem_S3ChargeCandidates.mp hc
  have hmem : S3ChargeCandidate E σ v W K (past[i]) (S3ChargeDecorated W K c) :=
    S3RawChargeCandidate_output hraw
  have hxlt : (σ (past[i]) : ℕ) < (σ v : ℕ) := by
    have hmem_past : past[i] ∈ past := List.getElem_mem hi
    have hmem_before : past[i] ∈ before σ v := by
      rw [← hpast]
      exact List.mem_append_left future hmem_past
    rw [mem_before] at hmem_before
    exact hmem_before
  have hsplit := H1_take_drop_split past future hpast i
  have hsub := H1_candidate_subset hKW hmem
  have hlt := H1_candidate_lt_v hxlt hW hmem
  have hle := le_F (E := E) (σ := σ) (v := v) (md := md) (α := α) (ρ := ρ)
    hα hαρ hρ (W := (S3ChargeDecorated W K c).1) (K := (S3ChargeDecorated W K c).2)
    (past := past.take i) (future := past.drop i ++ future)
    (N := (S3ChargeDecorated W K c).1.card) hsplit rfl hsub hlt
  have hpos : 0 < α ^ ((S3ChargeDecorated W K c).1.card) := pow_pos hα _
  have := (div_le_iff₀ hpos).mp hle
  simpa [mul_comm] using this

/-- For a step index `i`, the remaining suffix after `past[i]` is strictly
later in the `σ` order. -/
lemma H1_drop_step_lt (σ : Equiv.Perm (Fin n)) (v : Fin n)
    (past future : List (Fin n)) (hpast : past ++ future = before σ v)
    {i : ℕ} (hi : i < past.length) :
    ∀ y ∈ past.drop (i + 1) ++ future, (σ (past[i]) : ℕ) < (σ y : ℕ) := by
  have hbefore_pair : (before σ v).Pairwise (fun x y => (σ x : ℕ) < (σ y : ℕ)) := by
    have hfull : ((List.finRange n).map σ.symm).Pairwise
        (fun x y => (σ x : ℕ) < (σ y : ℕ)) := by
      rw [List.pairwise_map]
      simpa using (List.sortedLT_finRange n).pairwise
    have hfilt := hfull.filter (fun u => decide (σ u < σ v))
    simpa [before, fullOrder] using hfilt
  have hpair : (past ++ future).Pairwise (fun x y => (σ x : ℕ) < (σ y : ℕ)) := by
    rw [hpast]; exact hbefore_pair
  have hpast_pair : past.Pairwise (fun x y => (σ x : ℕ) < (σ y : ℕ)) :=
    (List.pairwise_append.mp hpair).1
  have hcross : ∀ a ∈ past, ∀ b ∈ future, (σ a : ℕ) < (σ b : ℕ) :=
    (List.pairwise_append.mp hpair).2.2
  have hdrop_pair : (past.drop i).Pairwise (fun x y => (σ x : ℕ) < (σ y : ℕ)) :=
    List.Pairwise.sublist (List.drop_sublist i past) hpast_pair
  rw [List.drop_eq_getElem_cons hi] at hdrop_pair
  have hhead : ∀ y ∈ past.drop (i + 1), (σ (past[i]) : ℕ) < (σ y : ℕ) :=
    (List.pairwise_cons.mp hdrop_pair).1
  intro y hy
  rw [List.mem_append] at hy
  rcases hy with hy | hy
  · exact hhead y hy
  · exact hcross (past[i]) (List.getElem_mem hi) y hy

end PaperB.L20
