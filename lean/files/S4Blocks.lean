import L20Defs
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Max

/-! Hypergraph and decorated-product calculations for `S4_moment`. -/

open Finset
open scoped BigOperators
open PaperB.LemmaT

noncomputable section
namespace PaperB.L20.S4

variable {n r d : ℕ} {E : Finset (Finset (Fin n))} {σ : Equiv.Perm (Fin n)}

@[simp] lemma mem_blocks {S : Finset (Fin n)} {v : Fin n} :
    S ∈ blocks E σ v ↔
      ∃ e ∈ E, v ∈ e ∧ (∀ u ∈ e, σ u ≤ σ v) ∧ e.erase v = S := by
  simp only [blocks, mem_image, mem_filter]
  constructor
  · rintro ⟨e, ⟨he, hve, hlast⟩, rfl⟩
    exact ⟨e, he, hve, hlast, rfl⟩
  · rintro ⟨e, he, hve, hlast, rfl⟩
    exact ⟨e, ⟨he, hve, hlast⟩, rfl⟩

lemma card_block (hE : Ordered E r d σ) {S : Finset (Fin n)} {v : Fin n}
    (hS : S ∈ blocks E σ v) : S.card = r := by
  rcases mem_blocks.mp hS with ⟨e, he, hve, _, rfl⟩
  rw [card_erase_of_mem hve, hE.uniform e he]
  simp

lemma block_not_mem {S : Finset (Fin n)} {v : Fin n}
    (hS : S ∈ blocks E σ v) : v ∉ S := by
  rcases mem_blocks.mp hS with ⟨e, _, _, _, rfl⟩
  simp

lemma block_mem_ne {S : Finset (Fin n)} {u v : Fin n}
    (hS : S ∈ blocks E σ v) (hu : u ∈ S) : u ≠ v := by
  rcases mem_blocks.mp hS with ⟨e, _, _, _, rfl⟩
  exact (mem_erase.mp hu).1

lemma block_mem_le {S : Finset (Fin n)} {u v : Fin n}
    (hS : S ∈ blocks E σ v) (hu : u ∈ S) : σ u ≤ σ v := by
  rcases mem_blocks.mp hS with ⟨e, _, _, hlast, rfl⟩
  exact hlast u (mem_of_mem_erase hu)

lemma block_mem_lt {S : Finset (Fin n)} {u v : Fin n}
    (hS : S ∈ blocks E σ v) (hu : u ∈ S) : σ u < σ v := by
  exact lt_of_le_of_ne (block_mem_le hS hu) (σ.injective.ne (block_mem_ne hS hu))

lemma disjoint_blocks (hE : Ordered E r d σ) {S T : Finset (Fin n)} {v : Fin n}
    (hS : S ∈ blocks E σ v) (hT : T ∈ blocks E σ v) (hST : S ≠ T) : Disjoint S T := by
  classical
  rcases mem_blocks.mp hS with ⟨e, he, hve, _, rfl⟩
  rcases mem_blocks.mp hT with ⟨f, hf, hvf, _, rfl⟩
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

lemma card_blocks_le (hE : Ordered E r d σ) (v : Fin n) : (blocks E σ v).card ≤ d := by
  classical
  let LastEdges := E.filter fun e => v ∈ e ∧ ∀ u ∈ e, σ u ≤ σ v
  have himage : (LastEdges.image fun e => e.erase v).card = LastEdges.card := by
    apply Finset.card_image_iff.mpr
    intro e he f hf heq
    exact Finset.erase_injOn' v (mem_filter.mp he).2.1 (mem_filter.mp hf).2.1 heq
  have hset : {e : Finset (Fin n) | e ∈ E ∧ v ∈ e ∧ ∀ u ∈ e, σ u ≤ σ v} =
      (LastEdges : Set (Finset (Fin n))) := by
    ext e
    simp [LastEdges]
  change (LastEdges.image fun e => e.erase v).card ≤ d
  rw [himage]
  simpa only [hset, Set.ncard_coe_finset] using hE.degenerate v

lemma card_biUnion_blocks (hE : Ordered E r d σ) {𝒮 : Finset (Finset (Fin n))} {v : Fin n}
    (h𝒮 : 𝒮 ⊆ blocks E σ v) : (𝒮.biUnion (fun S => S)).card = r * 𝒮.card := by
  classical
  calc
    (𝒮.biUnion (fun S => S)).card = ∑ S ∈ 𝒮, S.card := by
      apply Finset.card_biUnion
      intro S hS T hT hST
      exact disjoint_blocks hE (h𝒮 hS) (h𝒮 hT) hST
    _ = ∑ _S ∈ 𝒮, r := by
      apply sum_congr rfl
      intro S hS
      exact card_block hE (h𝒮 hS)
    _ = r * 𝒮.card := by simp [Nat.mul_comm]

lemma exists_block_max (hE : Ordered E r d σ) (hr : 1 ≤ r)
    {S : Finset (Fin n)} {v : Fin n} (hS : S ∈ blocks E σ v) :
    ∃ z ∈ S, ∀ u ∈ S, σ u ≤ σ z := by
  have hpos : 0 < S.card := by rw [card_block hE hS]; omega
  exact Finset.exists_max_image S (fun u => σ u) (Finset.card_pos.mp hpos)

lemma block_max_unique {S : Finset (Fin n)} {x y : Fin n}
    (hx : x ∈ S) (hxmax : ∀ u ∈ S, σ u ≤ σ x)
    (hy : y ∈ S) (hymax : ∀ u ∈ S, σ u ≤ σ y) : x = y := by
  apply σ.injective
  exact le_antisymm (hymax x hx) (hxmax y hy)

/-- The charge on one block is exactly its decorated product, with its maximum marked. -/
lemma X_eq_trackedProduct {ρ : ℝ} {S : Finset (Fin n)} {s : State (Fin n)} {z : Fin n}
    (hs : WeightBounded ρ s) (hz : z ∈ S) (hzmax : ∀ u ∈ S, σ u ≤ σ z) :
    X σ ρ s S = trackedProduct S {z} [] s := by
  classical
  by_cases hpre : S.erase z ⊆ s.chosen
  · have hfilter : S.filter (fun z' =>
        (∀ y ∈ S, σ y ≤ σ z') ∧ S.erase z' ⊆ s.chosen) = {z} := by
      ext x
      simp only [mem_filter, mem_singleton]
      constructor
      · rintro ⟨hxS, hxmax, _⟩
        exact block_max_unique hxS hxmax hz hzmax
      · intro hx
        subst x
        exact ⟨hz, hzmax, hpre⟩
    rw [X, hfilter, sum_singleton, min_eq_left (hs z).2]
    symm
    rw [trackedProduct, ← Finset.mul_prod_erase S
      (fun u => trackedFactor {z} [] s u) hz]
    have hzfac : trackedFactor {z} [] s z = s.weight z := by simp [trackedFactor]
    rw [hzfac]
    have hprod : (∏ u ∈ S.erase z, trackedFactor {z} [] s u) = 1 := by
      apply Finset.prod_eq_one
      intro u hu
      have huz : u ≠ z := (mem_erase.mp hu).1
      have hchu : u ∈ s.chosen := hpre hu
      simp [trackedFactor, huz, hchu]
    rw [hprod, mul_one]
  · obtain ⟨x, hxerase, hxchosen⟩ := not_subset.mp hpre
    have hfilter : S.filter (fun z' =>
        (∀ y ∈ S, σ y ≤ σ z') ∧ S.erase z' ⊆ s.chosen) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      rcases mem_filter.mp hy with ⟨hyS, hymax, hypre⟩
      have hyz : y = z := block_max_unique hyS hymax hz hzmax
      subst y
      exact hpre hypre
    rw [X, hfilter, sum_empty]
    symm
    rw [trackedProduct]
    apply Finset.prod_eq_zero (mem_of_mem_erase hxerase)
    have hxz : x ≠ z := (mem_erase.mp hxerase).1
    simp [trackedFactor, hxz, hxchosen]


/-- The marked vertices attached to a family of blocks: all their maxima. -/
def blockMaxima (σ : Equiv.Perm (Fin n)) (𝒮 : Finset (Finset (Fin n))) : Finset (Fin n) :=
  𝒮.biUnion fun S => S.filter fun z => ∀ y ∈ S, σ y ≤ σ z

lemma mem_blockMaxima {𝒮 : Finset (Finset (Fin n))} {u : Fin n} :
    u ∈ blockMaxima σ 𝒮 ↔ ∃ S ∈ 𝒮, u ∈ S ∧ ∀ y ∈ S, σ y ≤ σ u := by
  simp [blockMaxima]

lemma blockMaxima_subset {𝒮 : Finset (Finset (Fin n))} :
    blockMaxima σ 𝒮 ⊆ 𝒮.biUnion (fun S => S) := by
  intro u hu
  rcases mem_blockMaxima.mp hu with ⟨S, hS, huS, _⟩
  exact mem_biUnion.mpr ⟨S, hS, huS⟩

lemma trackedFactor_blockMaxima (hE : Ordered E r d σ)
    {𝒮 : Finset (Finset (Fin n))} {v : Fin n} (h𝒮 : 𝒮 ⊆ blocks E σ v)
    {S : Finset (Fin n)} (hS : S ∈ 𝒮) {s : State (Fin n)} {u : Fin n} (hu : u ∈ S) :
    trackedFactor (blockMaxima σ 𝒮) [] s u =
      trackedFactor (S.filter fun z => ∀ y ∈ S, σ y ≤ σ z) [] s u := by
  classical
  have hmem : u ∈ blockMaxima σ 𝒮 ↔
      u ∈ S.filter (fun z => ∀ y ∈ S, σ y ≤ σ z) := by
    constructor
    · intro huG
      rcases mem_blockMaxima.mp huG with ⟨T, hT, huT, huTmax⟩
      by_cases hTS : T = S
      · subst T
        exact mem_filter.mpr ⟨huT, huTmax⟩
      · exact ((disjoint_left.mp (disjoint_blocks hE (h𝒮 hT) (h𝒮 hS) hTS)) huT hu).elim
    · intro huL
      exact mem_blockMaxima.mpr ⟨S, hS, (mem_filter.mp huL).1, (mem_filter.mp huL).2⟩
  simp [trackedFactor, hmem]

/-- Products of block charges form one decorated product over their disjoint union. -/
lemma prod_X_eq_trackedProduct (hE : Ordered E r d σ) (hr : 1 ≤ r)
    {𝒮 : Finset (Finset (Fin n))} {v : Fin n} (h𝒮 : 𝒮 ⊆ blocks E σ v)
    {ρ : ℝ} {s : State (Fin n)} (hs : WeightBounded ρ s) :
    (∏ S ∈ 𝒮, X σ ρ s S) =
      trackedProduct (𝒮.biUnion (fun S => S)) (blockMaxima σ 𝒮) [] s := by
  classical
  rw [trackedProduct, Finset.prod_biUnion (fun S hS T hT hST =>
    disjoint_blocks hE (h𝒮 hS) (h𝒮 hT) hST)]
  apply Finset.prod_congr rfl
  intro S hS
  obtain ⟨z, hz, hzmax⟩ := exists_block_max hE hr (h𝒮 hS)
  have hmaxset : S.filter (fun z' => ∀ y ∈ S, σ y ≤ σ z') = {z} := by
    ext x
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hx, hxmax⟩
      exact block_max_unique hx hxmax hz hzmax
    · intro hx
      subst x
      exact ⟨hz, hzmax⟩
  calc
    X σ ρ s S = trackedProduct S {z} [] s := X_eq_trackedProduct hs hz hzmax
    _ = ∏ u ∈ S, trackedFactor (S.filter fun z' => ∀ y ∈ S, σ y ≤ σ z') [] s u := by
      rw [trackedProduct, hmaxset]
    _ = ∏ u ∈ S, trackedFactor (blockMaxima σ 𝒮) [] s u := by
      apply Finset.prod_congr rfl
      intro u hu
      exact (trackedFactor_blockMaxima hE h𝒮 hS hu).symm

end PaperB.L20.S4
