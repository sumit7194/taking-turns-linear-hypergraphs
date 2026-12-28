import S3Types

/-! Conversions between indexed S3 charges and the older output/spec APIs. -/

open Finset
open scoped BigOperators
open PaperB.LemmaT

noncomputable section
namespace PaperB.L20

variable {n : ℕ}

lemma S3RawPairCandidate_output {E : Finset (Finset (Fin n))}
    {σ : Equiv.Perm (Fin n)} {W K : Finset (Fin n)} {x : Fin n}
    {c : PairChargeData n} (h : S3RawPairCandidate E σ W x c) :
    S3PairCandidate E σ W K x (S3ChargeDecorated W K (Sum.inl c)) := by
  rcases h with ⟨rfl, hxW, hw₁, hw₂, hne, hS₁, hS₂, hxS₁, hxS₂, hmax₁, hmax₂⟩
  exact ⟨rfl, hxW, c.w₁, hw₁, c.w₂, hw₂, hne, c.S₁, hS₁, c.S₂, hS₂,
    hxS₁, hxS₂, hmax₁, hmax₂, rfl⟩

lemma S3RawTargetCandidate_output {E : Finset (Finset (Fin n))}
    {σ : Equiv.Perm (Fin n)} {v : Fin n} {W K : Finset (Fin n)} {x : Fin n}
    {c : TargetChargeData n} (h : S3RawTargetCandidate E σ v W x c) :
    S3TargetCandidate E σ v W K x (S3ChargeDecorated W K (Sum.inr c)) := by
  rcases h with ⟨rfl, hxW, hw, hS, hT, hxS, hxT, hmaxS, hmaxT⟩
  exact ⟨rfl, hxW, c.w, hw, c.S, hS, c.T, hT, hxS, hxT, hmaxS, hmaxT, rfl⟩

lemma S3RawChargeCandidate_output {E : Finset (Finset (Fin n))}
    {σ : Equiv.Perm (Fin n)} {v : Fin n} {W K : Finset (Fin n)} {x : Fin n}
    {c : S3ChargeRaw n} (h : S3RawChargeCandidate E σ v W x c) :
    S3ChargeCandidate E σ v W K x (S3ChargeDecorated W K c) := by
  cases c with
  | inl p => exact Or.inl (S3RawPairCandidate_output h)
  | inr t => exact Or.inr (S3RawTargetCandidate_output h)

lemma mem_S3ChargeCandidates {E : Finset (Finset (Fin n))}
    {σ : Equiv.Perm (Fin n)} {v : Fin n} {W K : Finset (Fin n)}
    {x : Fin n} {c : S3ChargeRaw n} :
    c ∈ S3ChargeCandidates E σ v W K x ↔ S3RawChargeCandidate E σ v W x c := by
  classical
  simp [S3ChargeCandidates]

lemma mem_S3ChargesAt {E : Finset (Finset (Fin n))}
    {σ : Equiv.Perm (Fin n)} {v : Fin n} {W K : Finset (Fin n)}
    {x : Fin n} {j : ℕ} {c : S3ChargeRaw n} :
    c ∈ S3ChargesAt E σ v W K x j ↔
      S3RawChargeCandidate E σ v W x c ∧ (S3ChargeDecorated W K c).1.card = j := by
  classical
  simp only [S3ChargesAt, mem_filter]
  rw [mem_S3ChargeCandidates]

lemma S3RawPairCandidate_overlapSpec {E : Finset (Finset (Fin n))}
    {σ : Equiv.Perm (Fin n)} {W : Finset (Fin n)} {x : Fin n}
    {c : PairChargeData n} (h : S3RawPairCandidate E σ W x c)
    (hold : ∃ y ∈ W, y ∈ c.S₁.erase c.x ∪ c.S₂.erase c.x) :
    PairOverlapSpec E σ W c := by
  rcases h with ⟨rfl, hxW, hw₁, hw₂, hne, hS₁, hS₂, hxS₁, hxS₂, hmax₁, hmax₂⟩
  exact {
    w₁_mem := hw₁
    w₂_mem := hw₂
    S₁_mem := hS₁
    S₂_mem := hS₂
    x_mem₁ := hxS₁
    x_mem₂ := hxS₂
    max₁ := hmax₁
    max₂ := hmax₂
    old := hold }

lemma S3RawTargetCandidate_overlapSpec {E : Finset (Finset (Fin n))}
    {σ : Equiv.Perm (Fin n)} {v : Fin n} {W : Finset (Fin n)} {x : Fin n}
    {c : TargetChargeData n} (h : S3RawTargetCandidate E σ v W x c)
    (hold : ∃ y ∈ W, y ∈ c.S.erase c.x ∪ c.T.erase c.x) :
    TargetOverlapSpec E σ W v c := by
  rcases h with ⟨rfl, hxW, hw, hS, hT, hxS, hxT, hmaxS, hmaxT⟩
  exact {
    w_mem := hw
    S_mem := hS
    T_mem := hT
    x_memS := hxS
    x_memT := hxT
    maxS := hmaxS
    maxT := hmaxT
    old := hold }


lemma S3RawChargeCandidate_not_mem_W {E : Finset (Finset (Fin n))}
    {σ : Equiv.Perm (Fin n)} {v : Fin n} {W : Finset (Fin n)} {x : Fin n}
    {c : S3ChargeRaw n} (h : S3RawChargeCandidate E σ v W x c) : x ∉ W := by
  cases c with
  | inl p => exact h.2.1
  | inr t => exact h.2.1

end PaperB.L20
