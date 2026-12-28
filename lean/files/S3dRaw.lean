import S3Types
import S3FullIndexed
import S3RawBridge

/-!
# S3d for the raw indexed charge API

The raw pair and target sums are fibers of the global full-charge families
`PairFullCharge` and `TargetFullCharge`.  Consequently the prefix sums retain
ordered-pair multiplicity while still having the bounds `d*N^2` and `d*N`.
-/

open Finset
open scoped BigOperators
open PaperB.LemmaT

noncomputable section
namespace PaperB.L20

variable {n : ℕ}

/-- Global full raw pair indices, as a finset rather than a subtype. -/
noncomputable def S3dRawFullPairs (E : Finset (Finset (Fin n)))
    (σ : Equiv.Perm (Fin n)) (W : Finset (Fin n)) (r N : ℕ) :
    Finset (PairChargeData n) := by
  classical
  exact Finset.univ.filter fun c => PairFullSpec E σ W r N c

/-- Global full raw target indices, as a finset rather than a subtype. -/
noncomputable def S3dRawFullTargets (E : Finset (Finset (Fin n)))
    (σ : Equiv.Perm (Fin n)) (W : Finset (Fin n)) (v : Fin n) (r N : ℕ) :
    Finset (TargetChargeData n) := by
  classical
  exact Finset.univ.filter fun c => TargetFullSpec E σ W v r N c

/-- Full raw pair indices at one time. -/
noncomputable def S3dRawPairAt (E : Finset (Finset (Fin n)))
    (σ : Equiv.Perm (Fin n)) (W K : Finset (Fin n)) (r N : ℕ) (x : Fin n) :
    Finset (PairChargeData n) := by
  classical
  exact Finset.univ.filter fun c => S3RawPairCandidate E σ W x c ∧
    (S3ChargeDecorated W K (Sum.inl c)).1.card = N + (2 * r - 1)

/-- Full raw target indices at one time. -/
noncomputable def S3dRawTargetAt (E : Finset (Finset (Fin n)))
    (σ : Equiv.Perm (Fin n)) (W K : Finset (Fin n)) (v : Fin n) (r N : ℕ)
    (x : Fin n) : Finset (TargetChargeData n) := by
  classical
  exact Finset.univ.filter fun c => S3RawTargetCandidate E σ v W x c ∧
    (S3ChargeDecorated W K (Sum.inr c)).1.card = N + (2 * r - 1)

lemma S3dRaw_pair_card_le {E : Finset (Finset (Fin n))} {r d : ℕ}
    {σ : Equiv.Perm (Fin n)} (hE : Ordered E r d σ)
    (W : Finset (Fin n)) (N : ℕ) (hN : W.card = N) :
    (S3dRawFullPairs E σ W r N).card ≤ d * N ^ 2 := by
  classical
  rw [S3dRawFullPairs, ← Fintype.card_subtype]
  exact card_PairFullCharge_le hE W N hN

lemma S3dRaw_target_card_le {E : Finset (Finset (Fin n))} {r d : ℕ}
    {σ : Equiv.Perm (Fin n)} (hE : Ordered E r d σ)
    (W : Finset (Fin n)) (v : Fin n) (N : ℕ) (hN : W.card = N) :
    (S3dRawFullTargets E σ W v r N).card ≤ d * N := by
  classical
  rw [S3dRawFullTargets, ← Fintype.card_subtype]
  exact card_TargetFullCharge_le hE W v N hN

lemma S3dRawPairAt_eq_filter (E : Finset (Finset (Fin n)))
    (σ : Equiv.Perm (Fin n)) (W K : Finset (Fin n)) (r N : ℕ) (x : Fin n) :
    S3dRawPairAt E σ W K r N x =
      (S3dRawFullPairs E σ W r N).filter fun c => c.x = x := by
  classical
  ext c
  simp only [S3dRawPairAt, S3dRawFullPairs, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨⟨hcx, hxW, hw₁, hw₂, hne, hS₁, hS₂, hx₁, hx₂, hmax₁, hmax₂⟩, hcard⟩
    subst x
    exact ⟨{
      w₁_mem := hw₁
      w₂_mem := hw₂
      ne := hne
      x_notMem := hxW
      S₁_mem := hS₁
      S₂_mem := hS₂
      x_mem₁ := hx₁
      x_mem₂ := hx₂
      max₁ := hmax₁
      max₂ := hmax₂
      full := hcard }, rfl⟩
  · rintro ⟨h, hcx⟩
    subst x
    have hcard := h.full
    refine ⟨⟨rfl, h.x_notMem, h.w₁_mem, h.w₂_mem, h.ne, h.S₁_mem, h.S₂_mem,
      h.x_mem₁, h.x_mem₂, h.max₁, h.max₂⟩, hcard⟩

lemma S3dRawTargetAt_eq_filter (E : Finset (Finset (Fin n)))
    (σ : Equiv.Perm (Fin n)) (W K : Finset (Fin n)) (v : Fin n) (r N : ℕ)
    (x : Fin n) :
    S3dRawTargetAt E σ W K v r N x =
      (S3dRawFullTargets E σ W v r N).filter fun c => c.x = x := by
  classical
  ext c
  simp only [S3dRawTargetAt, S3dRawFullTargets, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨⟨hcx, hxW, hw, hS, hT, hxS, hxT, hmaxS, hmaxT⟩, hcard⟩
    subst x
    exact ⟨{
      w_mem := hw
      x_notMem := hxW
      S_mem := hS
      T_mem := hT
      x_memS := hxS
      x_memT := hxT
      maxS := hmaxS
      maxT := hmaxT
      full := hcard }, rfl⟩
  · rintro ⟨h, hcx⟩
    subst x
    have hcard := h.full
    refine ⟨⟨rfl, h.x_notMem, h.w_mem, h.S_mem, h.T_mem, h.x_memS, h.x_memT,
      h.maxS, h.maxT⟩, hcard⟩

lemma S3dRaw_sum_pairAt_univ (E : Finset (Finset (Fin n)))
    (σ : Equiv.Perm (Fin n)) (W K : Finset (Fin n)) (r N : ℕ) (A : ℝ) :
    (∑ x, ∑ _c ∈ S3dRawPairAt E σ W K r N x, A) =
      ∑ _c ∈ S3dRawFullPairs E σ W r N, A := by
  classical
  simp_rw [S3dRawPairAt_eq_filter]
  exact Finset.sum_fiberwise (S3dRawFullPairs E σ W r N) (fun c => c.x) (fun _ => A)

lemma S3dRaw_sum_targetAt_univ (E : Finset (Finset (Fin n)))
    (σ : Equiv.Perm (Fin n)) (W K : Finset (Fin n)) (v : Fin n) (r N : ℕ) (A : ℝ) :
    (∑ x, ∑ _c ∈ S3dRawTargetAt E σ W K v r N x, A) =
      ∑ _c ∈ S3dRawFullTargets E σ W v r N, A := by
  classical
  simp_rw [S3dRawTargetAt_eq_filter]
  exact Finset.sum_fiberwise (S3dRawFullTargets E σ W v r N) (fun c => c.x) (fun _ => A)

/-- Split the raw mixed charge finset into its pair and target images. -/
lemma S3dRaw_chargesAt_eq (E : Finset (Finset (Fin n)))
    (σ : Equiv.Perm (Fin n)) (v : Fin n) (W K : Finset (Fin n))
    (r N : ℕ) (x : Fin n) :
    S3ChargesAt E σ v W K x (N + (2 * r - 1)) =
      (S3dRawPairAt E σ W K r N x).image Sum.inl ∪
        (S3dRawTargetAt E σ W K v r N x).image Sum.inr := by
  classical
  ext c
  cases c with
  | inl p =>
      rw [mem_S3ChargesAt]
      simp [S3RawChargeCandidate, S3dRawPairAt, S3dRawTargetAt]
  | inr t =>
      rw [mem_S3ChargesAt]
      simp [S3RawChargeCandidate, S3dRawPairAt, S3dRawTargetAt]

/-- The raw charge mass is the sum of the separate pair and target masses. -/
lemma S3dRaw_chargeMass_eq (E : Finset (Finset (Fin n)))
    (σ : Equiv.Perm (Fin n)) (v : Fin n) (md : Bool) (α ρ : ℝ)
    (G : ℕ → ℝ) (W K : Finset (Fin n)) (r N : ℕ) (x : Fin n) :
    S3ChargeMass E σ v md α ρ G W K x (N + (2 * r - 1)) =
      (∑ _c ∈ S3dRawPairAt E σ W K r N x,
          α ^ (N + (2 * r - 1)) * G (N + (2 * r - 1))) +
        ∑ _c ∈ S3dRawTargetAt E σ W K v r N x,
          α ^ (N + (2 * r - 1)) * G (N + (2 * r - 1)) := by
  classical
  rw [S3ChargeMass, S3dRaw_chargesAt_eq]
  have hdisj : Disjoint ((S3dRawPairAt E σ W K r N x).image Sum.inl)
      ((S3dRawTargetAt E σ W K v r N x).image Sum.inr) := by
    apply Finset.disjoint_left.mpr
    intro c hc hc'
    obtain ⟨p, hp, hpEq⟩ := mem_image.mp hc
    obtain ⟨t, ht, htEq⟩ := mem_image.mp hc'
    rw [← hpEq] at htEq
    cases htEq
  rw [Finset.sum_union hdisj,
    Finset.sum_image (fun a _ b _ h => Sum.inl.inj h),
    Finset.sum_image (fun a _ b _ h => Sum.inr.inj h)]

/-- Drop-in proof of S3d for the raw indexed charge API. -/
lemma S3d_full_charge_raw_proof (E : Finset (Finset (Fin n))) (r d : ℕ)
    (σ : Equiv.Perm (Fin n)) (hr : 2 ≤ r) (hE : Ordered E r d σ)
    (v : Fin n) (md : Bool) (α ρ : ℝ) (hα : 0 < α)
    (hF : ∀ j, 0 ≤ F E σ v md α ρ j)
    (N : ℕ) (W K : Finset (Fin n)) (past : List (Fin n))
    (hN : W.card = N) (hKW : K ⊆ W)
    (hW : ∀ w ∈ W, (σ w : ℕ) < (σ v : ℕ)) :
    (∑ x ∈ past.toFinset, S3ChargeMass E σ v md α ρ
        (F E σ v md α ρ) W K x (N + (2 * r - 1))) ≤
      ((d : ℝ) * (N : ℝ) ^ 2 + (d : ℝ) * (N : ℝ)) *
        (α ^ (N + (2 * r - 1)) * F E σ v md α ρ (N + (2 * r - 1))) := by
  classical
  let A := α ^ (N + (2 * r - 1)) * F E σ v md α ρ (N + (2 * r - 1))
  have hA : 0 ≤ A := mul_nonneg (pow_nonneg hα.le _) (hF _)
  have hp : (∑ x ∈ past.toFinset, ∑ _c ∈ S3dRawPairAt E σ W K r N x, A) ≤
      ∑ _c ∈ S3dRawFullPairs E σ W r N, A := by
    calc
      _ ≤ ∑ x, ∑ _c ∈ S3dRawPairAt E σ W K r N x, A := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        intro x hx hx'
        exact Finset.sum_nonneg fun _ _ => hA
      _ = _ := S3dRaw_sum_pairAt_univ E σ W K r N A
  have ht : (∑ x ∈ past.toFinset, ∑ _c ∈ S3dRawTargetAt E σ W K v r N x, A) ≤
      ∑ _c ∈ S3dRawFullTargets E σ W v r N, A := by
    calc
      _ ≤ ∑ x, ∑ _c ∈ S3dRawTargetAt E σ W K v r N x, A := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        intro x hx hx'
        exact Finset.sum_nonneg fun _ _ => hA
      _ = _ := S3dRaw_sum_targetAt_univ E σ W K v r N A
  have hsum := add_le_add hp ht
  have hpc := S3dRaw_pair_card_le hE W N hN
  have htc := S3dRaw_target_card_le hE W v N hN
  calc
    (∑ x ∈ past.toFinset, S3ChargeMass E σ v md α ρ
        (F E σ v md α ρ) W K x (N + (2 * r - 1))) =
        (∑ x ∈ past.toFinset, ∑ _c ∈ S3dRawPairAt E σ W K r N x, A) +
          ∑ x ∈ past.toFinset, ∑ _c ∈ S3dRawTargetAt E σ W K v r N x, A := by
      simp_rw [S3dRaw_chargeMass_eq]
      exact Finset.sum_add_distrib
    _ ≤ (∑ _c ∈ S3dRawFullPairs E σ W r N, A) +
          ∑ _c ∈ S3dRawFullTargets E σ W v r N, A := hsum
    _ = ((S3dRawFullPairs E σ W r N).card : ℝ) * A +
          ((S3dRawFullTargets E σ W v r N).card : ℝ) * A := by simp
    _ ≤ ((d * N ^ 2 : ℕ) : ℝ) * A + ((d * N : ℕ) : ℝ) * A := by
      exact add_le_add
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hpc) hA)
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr htc) hA)
    _ = ((d : ℝ) * (N : ℝ) ^ 2 + (d : ℝ) * (N : ℝ)) * A := by
      push_cast
      ring
    _ = _ := rfl

end PaperB.L20
