import S3Types
import S3eOverlapCriterion

open Finset
open scoped BigOperators
open PaperB.LemmaT

noncomputable section
namespace PaperB.L20

variable {n : ℕ}

lemma S3eRaw_block_card {E : Finset (Finset (Fin n))} {r d : ℕ}
    {σ : Equiv.Perm (Fin n)} (hE : Ordered E r d σ)
    {w : Fin n} {S : Finset (Fin n)} (hS : S ∈ blocks E σ w) : S.card = r := by
  obtain ⟨e, heE, hew, hemax, heS⟩ := mem_blocks_iff.mp hS
  rw [← heS, card_erase_of_mem hew, hE.uniform e heE]
  omega

lemma S3eRaw_block_erase_card {E : Finset (Finset (Fin n))} {r d : ℕ}
    {σ : Equiv.Perm (Fin n)} (hE : Ordered E r d σ)
    {w x : Fin n} {S : Finset (Fin n)} (hS : S ∈ blocks E σ w) (hx : x ∈ S) :
    (S.erase x).card = r - 1 := by
  rw [card_erase_of_mem hx, S3eRaw_block_card hE hS]

lemma S3eRaw_prereqs_disjoint {E : Finset (Finset (Fin n))} {σ : Equiv.Perm (Fin n)}
    (hlinear : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → (e ∩ f).card ≤ 1)
    {w w' x : Fin n} {S T : Finset (Fin n)}
    (hS : S ∈ blocks E σ w) (hT : T ∈ blocks E σ w')
    (hxS : x ∈ S) (hxT : x ∈ T) (hne : w ≠ w') :
    Disjoint (S.erase x) (T.erase x) := by
  apply Finset.disjoint_left.mpr
  intro y hyS hyT
  obtain ⟨e, heE, hew, hemax, heSe⟩ := mem_blocks_iff.mp hS
  obtain ⟨f, hfE, hfw, hfmax, hfTe⟩ := mem_blocks_iff.mp hT
  have hxeS : x ∈ e.erase w := by rw [heSe]; exact hxS
  have hxfT : x ∈ f.erase w' := by rw [hfTe]; exact hxT
  have hxe : x ∈ e := mem_of_mem_erase hxeS
  have hxf : x ∈ f := mem_of_mem_erase hxfT
  have hyeS : y ∈ (e.erase w).erase x := by rw [heSe]; exact hyS
  have hyfT : y ∈ (f.erase w').erase x := by rw [hfTe]; exact hyT
  have hye : y ∈ e := mem_of_mem_erase (mem_of_mem_erase hyeS)
  have hyf : y ∈ f := mem_of_mem_erase (mem_of_mem_erase hyfT)
  have hyx : y ≠ x := (mem_erase.mp hyS).1
  have hef : e = f := edge_eq_of_two_mem hlinear heE hfE hye hxe hyf hxf hyx
  subst f
  have hww' : w = w' := by
    apply σ.injective
    exact le_antisymm (hfmax w hew) (hemax w' hfw)
  exact hne hww'

/-- A sub-full raw pair candidate is an overlap-charge index. -/
lemma S3eRaw_pairSpec {E : Finset (Finset (Fin n))} {r d : ℕ}
    {σ : Equiv.Perm (Fin n)} (hr : 2 ≤ r) (hE : Ordered E r d σ)
    {W K : Finset (Fin n)} {x : Fin n} {N : ℕ} {c : PairChargeData n}
    (hN : W.card = N) (hc : S3RawPairCandidate E σ W x c)
    (hcard : (S3ChargeDecorated W K (Sum.inl c)).1.card < N + (2 * r - 1)) :
    PairOverlapSpec E σ W c := by
  classical
  obtain ⟨hcx, hxW, hw₁, hw₂, hne, hS₁, hS₂, hx₁, hx₂, hmax₁, hmax₂⟩ := hc
  change (insert c.x (W ∪ (c.S₁.erase c.x ∪ c.S₂.erase c.x))).card <
    N + (2 * r - 1) at hcard
  have hxW' : c.x ∉ W := by rwa [hcx]
  have hx₁' : c.x ∈ c.S₁ := by rwa [hcx]
  have hx₂' : c.x ∈ c.S₂ := by rwa [hcx]
  have hmax₁' : ∀ z ∈ c.S₁, (σ z : ℕ) ≤ (σ c.x : ℕ) := by
    intro z hz
    rw [hcx]
    exact hmax₁ z hz
  have hmax₂' : ∀ z ∈ c.S₂, (σ z : ℕ) ≤ (σ c.x : ℕ) := by
    intro z hz
    rw [hcx]
    exact hmax₂ z hz
  have hdisj : Disjoint (c.S₁.erase c.x) (c.S₂.erase c.x) :=
    S3eRaw_prereqs_disjoint hE.linear hS₁ hS₂ hx₁' hx₂' hne
  have hold : ∃ y ∈ W, y ∈ c.S₁.erase c.x ∪ c.S₂.erase c.x :=
    exists_old_of_charge_card_lt W (c.S₁.erase c.x) (c.S₂.erase c.x) c.x N r hr hN
      (S3eRaw_block_erase_card hE hS₁ hx₁') (S3eRaw_block_erase_card hE hS₂ hx₂')
      hxW' (by simp) (by simp) hdisj hcard
  exact {
    w₁_mem := hw₁
    w₂_mem := hw₂
    S₁_mem := hS₁
    S₂_mem := hS₂
    x_mem₁ := hx₁'
    x_mem₂ := hx₂'
    max₁ := by intro z hz; exact_mod_cast hmax₁' z hz
    max₂ := by intro z hz; exact_mod_cast hmax₂' z hz
    old := hold }

/-- A sub-full raw target candidate is an overlap-charge index. -/
lemma S3eRaw_targetSpec {E : Finset (Finset (Fin n))} {r d : ℕ}
    {σ : Equiv.Perm (Fin n)} (hr : 2 ≤ r) (hE : Ordered E r d σ)
    {W K : Finset (Fin n)} {v x : Fin n} {N : ℕ} {c : TargetChargeData n}
    (hN : W.card = N) (hW : ∀ w ∈ W, (σ w : ℕ) < (σ v : ℕ))
    (hc : S3RawTargetCandidate E σ v W x c)
    (hcard : (S3ChargeDecorated W K (Sum.inr c)).1.card < N + (2 * r - 1)) :
    TargetOverlapSpec E σ W v c := by
  classical
  obtain ⟨hcx, hxW, hw, hS, hT, hxS, hxT, hmaxS, hmaxT⟩ := hc
  change (insert c.x (W ∪ (c.S.erase c.x ∪ c.T.erase c.x))).card <
    N + (2 * r - 1) at hcard
  have hxW' : c.x ∉ W := by rwa [hcx]
  have hxS' : c.x ∈ c.S := by rwa [hcx]
  have hxT' : c.x ∈ c.T := by rwa [hcx]
  have hmaxS' : ∀ z ∈ c.S, (σ z : ℕ) ≤ (σ c.x : ℕ) := by
    intro z hz
    rw [hcx]
    exact hmaxS z hz
  have hmaxT' : ∀ z ∈ c.T, (σ z : ℕ) ≤ (σ c.x : ℕ) := by
    intro z hz
    rw [hcx]
    exact hmaxT z hz
  have hwv : c.w ≠ v := by
    intro h
    subst v
    exact (lt_irrefl _ (hW c.w hw))
  have hdisj : Disjoint (c.S.erase c.x) (c.T.erase c.x) :=
    S3eRaw_prereqs_disjoint hE.linear hS hT hxS' hxT' hwv
  have hold : ∃ y ∈ W, y ∈ c.S.erase c.x ∪ c.T.erase c.x :=
    exists_old_of_charge_card_lt W (c.S.erase c.x) (c.T.erase c.x) c.x N r hr hN
      (S3eRaw_block_erase_card hE hS hxS') (S3eRaw_block_erase_card hE hT hxT')
      hxW' (by simp) (by simp) hdisj hcard
  exact {
    w_mem := hw
    S_mem := hS
    T_mem := hT
    x_memS := hxS'
    x_memT := hxT'
    maxS := by intro z hz; exact_mod_cast hmaxS' z hz
    maxT := by intro z hz; exact_mod_cast hmaxT' z hz
    old := hold }

end PaperB.L20
