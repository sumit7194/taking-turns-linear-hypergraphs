import L20Defs
import S2Order

/-! The concrete proof of `S2_identity`. -/

open Finset
open scoped BigOperators
open PaperB.LemmaT

noncomputable section
namespace PaperB.L20

open PaperB.L20.S2

variable {n : ℕ}

lemma mem_fullOrder_S2 (σ : Equiv.Perm (Fin n)) (u : Fin n) : u ∈ fullOrder σ := by
  exact List.mem_map.mpr ⟨σ u, List.mem_finRange _, by simp⟩

@[simp] lemma mem_before_S2 {σ : Equiv.Perm (Fin n)} {u v : Fin n} :
    u ∈ before σ v ↔ (σ u : ℕ) < σ v := by
  simp [before, mem_fullOrder_S2]

lemma pairwise_fullOrder_S2 (σ : Equiv.Perm (Fin n)) :
    (fullOrder σ).Pairwise (fun a b => (σ a : ℕ) < σ b) := by
  unfold fullOrder
  rw [List.pairwise_map]
  simpa using List.pairwise_lt_finRange n

lemma pairwise_before_S2 (σ : Equiv.Perm (Fin n)) (v : Fin n) :
    (before σ v).Pairwise (fun a b => (σ a : ℕ) < σ b) := by
  exact (pairwise_fullOrder_S2 σ).filter _

@[simp] lemma mem_blocks_S2 {E : Finset (Finset (Fin n))} {σ : Equiv.Perm (Fin n)}
    {S : Finset (Fin n)} {v : Fin n} :
    S ∈ blocks E σ v ↔
      ∃ e ∈ E, v ∈ e ∧ (∀ u ∈ e, σ u ≤ σ v) ∧ e.erase v = S := by
  simp only [blocks, mem_image, mem_filter]
  constructor
  · rintro ⟨e, ⟨he, hve, hlast⟩, rfl⟩
    exact ⟨e, he, hve, hlast, rfl⟩
  · rintro ⟨e, he, hve, hlast, rfl⟩
    exact ⟨e, ⟨he, hve, hlast⟩, rfl⟩

lemma card_block_S2 {E : Finset (Finset (Fin n))} {r d : ℕ} {σ : Equiv.Perm (Fin n)}
    (hE : Ordered E r d σ) {S : Finset (Fin n)} {v : Fin n}
    (hS : S ∈ blocks E σ v) : S.card = r := by
  rcases mem_blocks_S2.mp hS with ⟨e, he, hve, _, rfl⟩
  rw [card_erase_of_mem hve, hE.uniform e he]
  simp

lemma block_not_mem_S2 {E : Finset (Finset (Fin n))} {σ : Equiv.Perm (Fin n)}
    {S : Finset (Fin n)} {v : Fin n} (hS : S ∈ blocks E σ v) : v ∉ S := by
  rcases mem_blocks_S2.mp hS with ⟨e, _, _, _, rfl⟩
  simp

lemma block_mem_le_S2 {E : Finset (Finset (Fin n))} {σ : Equiv.Perm (Fin n)}
    {S : Finset (Fin n)} {u v : Fin n} (hS : S ∈ blocks E σ v) (hu : u ∈ S) :
    (σ u : ℕ) ≤ σ v := by
  rcases mem_blocks_S2.mp hS with ⟨e, _, _, hlast, rfl⟩
  exact hlast u (mem_of_mem_erase hu)

lemma block_mem_lt_S2 {E : Finset (Finset (Fin n))} {σ : Equiv.Perm (Fin n)}
    {S : Finset (Fin n)} {u v : Fin n} (hS : S ∈ blocks E σ v) (hu : u ∈ S) :
    (σ u : ℕ) < σ v := by
  have hne : u ≠ v := by
    intro h
    subst u
    exact block_not_mem_S2 hS hu
  apply lt_of_le_of_ne (block_mem_le_S2 hS hu)
  intro h
  apply hne
  apply σ.injective
  exact Fin.ext h

lemma disjoint_blocks_S2 {E : Finset (Finset (Fin n))} {r d : ℕ}
    {σ : Equiv.Perm (Fin n)} (hE : Ordered E r d σ) {S T : Finset (Fin n)} {v : Fin n}
    (hS : S ∈ blocks E σ v) (hT : T ∈ blocks E σ v) (hST : S ≠ T) : Disjoint S T := by
  classical
  rcases mem_blocks_S2.mp hS with ⟨e, he, hve, _, rfl⟩
  rcases mem_blocks_S2.mp hT with ⟨f, hf, hvf, _, rfl⟩
  have hef : e ≠ f := by
    intro hef
    apply hST
    rw [hef]
  rw [disjoint_left]
  intro x hxe hxf
  have hc := hE.linear e he f hf hef
  have hxv := Finset.card_le_one.mp hc x
    (mem_inter.mpr ⟨mem_of_mem_erase hxe, mem_of_mem_erase hxf⟩) v
    (mem_inter.mpr ⟨hve, hvf⟩)
  exact (mem_erase.mp hxe).1 hxv

lemma exists_block_max_S2 {E : Finset (Finset (Fin n))} {r d : ℕ}
    {σ : Equiv.Perm (Fin n)} (hE : Ordered E r d σ) (hr : 1 ≤ r)
    {S : Finset (Fin n)} {v : Fin n} (hS : S ∈ blocks E σ v) :
    ∃ z ∈ S, ∀ u ∈ S, (σ u : ℕ) ≤ σ z := by
  have hpos : 0 < S.card := by rw [card_block_S2 hE hS]; omega
  exact Finset.exists_max_image S (fun u => σ u) (Finset.card_pos.mp hpos)

/-- The exact frozen statement of S2, proved from the path and terminal modules. -/
lemma S2_identity_proof (E : Finset (Finset (Fin n))) (r d : ℕ) (σ : Equiv.Perm (Fin n))
    (hr : 2 ≤ r) (hE : Ordered E r d σ) (α ρ : ℝ) (hα : 0 < α) (hαρ : α ≤ ρ)
    (hρ : ρ < 1) (v : Fin n) :
    ∑ I with v ∈ I, law E σ α ρ v I =
      (proc E σ v true).expectation ρ
        (fun s => Real.exp (-Y E σ v ρ s) * min ρ (α * Real.exp (Y E σ v ρ s)))
        (before σ v) (initial α) := by
  classical
  let P : Process (Fin n) := proc E σ v false
  let after : List (Fin n) := listAfter (fun u => (σ u : ℕ)) v (fullOrder σ)
  have hρ₀ : 0 ≤ ρ := hα.le.trans hαρ
  have hs : WeightBounded ρ (initial α : State (Fin n)) := by
    intro w
    exact ⟨hα.le, hαρ⟩
  have hsort : (before σ v).Pairwise (fun a b => P.rank a < P.rank b) := by
    simpa [P, proc] using pairwise_before_S2 σ v
  have hnodup : (before σ v).Nodup := hsort.nodup
  have horder : ∀ x ∈ before σ v, P.rank x < P.rank P.target := by
    intro x hx
    exact mem_before_S2.mp hx
  have hSorder : ∀ S ∈ P.blocks P.target, ∀ y ∈ S, y ∈ before σ v := by
    intro S hS y hy
    exact mem_before_S2.mpr (block_mem_lt_S2 hS hy)
  have hmax : ∀ S ∈ P.blocks P.target, ∃ z ∈ S, ∀ y ∈ S, P.rank y ≤ P.rank z := by
    intro S hS
    exact exists_block_max_S2 hE (by omega) hS
  have hdisj : ∀ S ∈ P.blocks P.target, ∀ T ∈ P.blocks P.target, S ≠ T → Disjoint S T := by
    intro S hS T hT hST
    exact disjoint_blocks_S2 hE hS hT hST
  have hrank : Function.Injective P.rank := by
    intro a b h
    apply σ.injective
    exact Fin.ext h
  have hchange := original_expectation_eq_modified_terminal P ρ hρ₀ hρ
    (initial α) hs (before σ v) hsort hnodup hrank horder hSorder hmax hdisj
  have hPo : original P = P := rfl
  have hPm : modified P = proc E σ v true := rfl
  rw [hPo, hPm] at hchange
  have hYdef (t : State (Fin n)) : terminalY P ρ t = Y E σ v ρ t := by
    simp [P, terminalY, blockX, Y, X, proc]
  simp only [hYdef] at hchange
  have htarget : P.target = v := rfl
  simp only [htarget] at hchange
  change P.expectation ρ (fun t => min (t.weight P.target) ρ) (before σ v) (initial α) =
    (proc E σ v true).expectation ρ
      (fun s => Real.exp (-Y E σ v ρ s) * min ρ (α * Real.exp (Y E σ v ρ s)))
      (before σ v) (initial α) at hchange
  have hvFull : v ∈ fullOrder σ := mem_fullOrder_S2 σ v
  have hfull := order_eq_listBefore_append_listAfter (pairwise_fullOrder_S2 σ) hvFull
  change fullOrder σ = before σ v ++ v :: after at hfull
  have hbefore : P.target ∉ before σ v := by
    rw [htarget]
    simp
  have hafter : P.target ∉ after := by
    rw [htarget]
    simp [after, listAfter]
  have hsinitial : P.target ∉ (initial α : State (Fin n)).chosen := by
    simp [initial]
  have hsplit := expectation_before_target P ρ (initial α) (before σ v) after
    hbefore hafter hsinitial
  rw [htarget, ← hfull] at hsplit
  have hsum := sum_outcome_expectation P ρ (initial α) (fullOrder σ) v
  calc
    (∑ I with v ∈ I, law E σ α ρ v I) =
        P.expectation ρ (vertexEvent v) (fullOrder σ) (initial α) := by
      unfold law
      simpa [P] using hsum
    _ = P.expectation ρ (fun t => min (t.weight P.target) ρ) (before σ v) (initial α) := hsplit
    _ = _ := hchange

end PaperB.L20
