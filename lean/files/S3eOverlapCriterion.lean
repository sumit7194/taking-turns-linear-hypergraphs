import N2CappedCharge

open Finset

noncomputable section
namespace PaperB.LemmaT

universe u
variable {V : Type u} [DecidableEq V]

/-- With two disjoint prerequisite sets and no old prerequisite, a two-edge
charge has exactly the full size jump. -/
lemma charge_card_eq_full_of_disjoint (W R₁ R₂ : Finset V) (x : V) (N r : ℕ)
    (hr : 2 ≤ r) (hW : W.card = N) (hR₁ : R₁.card = r - 1) (hR₂ : R₂.card = r - 1)
    (hxW : x ∉ W) (hxR₁ : x ∉ R₁) (hxR₂ : x ∉ R₂)
    (hWdisj : Disjoint W (R₁ ∪ R₂)) (hdisj : Disjoint R₁ R₂) :
    (insert x (W ∪ (R₁ ∪ R₂))).card = N + (2 * r - 1) := by
  classical
  have hx : x ∉ W ∪ (R₁ ∪ R₂) := by simp [hxW, hxR₁, hxR₂]
  rw [card_insert_of_notMem hx, card_union_eq_card_add_card.mpr hWdisj,
    card_union_eq_card_add_card.mpr hdisj, hW, hR₁, hR₂]
  omega

/-- Thus a sub-maximal charge necessarily has an old prerequisite.  This is
the bridge from the `k < 2r-1` formulation to the injectively countable
overlap-charge formulation. -/
lemma exists_old_of_charge_card_lt (W R₁ R₂ : Finset V) (x : V) (N r : ℕ)
    (hr : 2 ≤ r) (hW : W.card = N) (hR₁ : R₁.card = r - 1) (hR₂ : R₂.card = r - 1)
    (hxW : x ∉ W) (hxR₁ : x ∉ R₁) (hxR₂ : x ∉ R₂)
    (hdisj : Disjoint R₁ R₂)
    (hlt : (insert x (W ∪ (R₁ ∪ R₂))).card < N + (2 * r - 1)) :
    ∃ y ∈ W, y ∈ R₁ ∪ R₂ := by
  classical
  by_contra h
  push Not at h
  have hWdisj : Disjoint W (R₁ ∪ R₂) := by
    apply Finset.disjoint_left.mpr
    intro y hyW hyR
    exact h y hyW hyR
  have heq := charge_card_eq_full_of_disjoint W R₁ R₂ x N r hr hW hR₁ hR₂
    hxW hxR₁ hxR₂ hWdisj hdisj
  omega

end PaperB.LemmaT
