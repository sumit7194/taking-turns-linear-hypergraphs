import S3eCounting

open Finset

noncomputable section
namespace PaperB.L20

variable {n : ℕ}

/-- A finite family of pair charges with an old prerequisite has at most
`2 * |W|^3` members.  The family may use any representation; `hext` says that
the displayed charge data determine a member. -/
lemma card_pair_overlap_le {E : Finset (Finset (Fin n))} {σ : Equiv.Perm (Fin n)}
    (hlinear : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → (e ∩ f).card ≤ 1)
    {W : Finset (Fin n)} {ι : Type*} [Fintype ι]
    (x w₁ w₂ : ι → Fin n) (S₁ S₂ : ι → Finset (Fin n))
    (hw₁ : ∀ i, w₁ i ∈ W) (hw₂ : ∀ i, w₂ i ∈ W)
    (hS₁ : ∀ i, S₁ i ∈ blocks E σ (w₁ i))
    (hS₂ : ∀ i, S₂ i ∈ blocks E σ (w₂ i))
    (hx₁ : ∀ i, x i ∈ S₁ i) (hx₂ : ∀ i, x i ∈ S₂ i)
    (hmax₁ : ∀ i, ∀ z ∈ S₁ i, σ z ≤ σ (x i))
    (hmax₂ : ∀ i, ∀ z ∈ S₂ i, σ z ≤ σ (x i))
    (hold : ∀ i, ∃ y ∈ W, y ∈ (S₁ i).erase (x i) ∪ (S₂ i).erase (x i))
    (hext : ∀ i j, x i = x j → w₁ i = w₁ j → w₂ i = w₂ j →
      S₁ i = S₁ j → S₂ i = S₂ j → i = j) :
    Fintype.card ι ≤ 2 * W.card ^ 3 := by
  classical
  have hold' (i : ι) : ∃ z : Bool × Fin n, z.2 ∈ W ∧
      ((z.1 = false ∧ z.2 ∈ S₁ i) ∨ (z.1 = true ∧ z.2 ∈ S₂ i)) := by
    obtain ⟨y, hyW, hy⟩ := hold i
    rw [mem_union] at hy
    rcases hy with hy | hy
    · exact ⟨(false, y), hyW, Or.inl ⟨rfl, mem_of_mem_erase hy⟩⟩
    · exact ⟨(true, y), hyW, Or.inr ⟨rfl, mem_of_mem_erase hy⟩⟩
  let wit (i : ι) : Bool × Fin n := Classical.choose (hold' i)
  have hwitW (i : ι) : (wit i).2 ∈ W := (Classical.choose_spec (hold' i)).1
  have hwit (i : ι) :
      ((wit i).1 = false ∧ (wit i).2 ∈ S₁ i) ∨
        ((wit i).1 = true ∧ (wit i).2 ∈ S₂ i) :=
    (Classical.choose_spec (hold' i)).2
  let code : ι → Bool × (↥W × ↥W × ↥W) := fun i =>
    ((wit i).1, (⟨w₁ i, hw₁ i⟩, ⟨w₂ i, hw₂ i⟩, ⟨(wit i).2, hwitW i⟩))
  have hcode : Function.Injective code := by
    intro i j hij
    dsimp only [code] at hij
    have hside : (wit i).1 = (wit j).1 :=
      congrArg (fun z : Bool × (↥W × ↥W × ↥W) => z.1) hij
    have hrest := congrArg (fun z : Bool × (↥W × ↥W × ↥W) => z.2) hij
    have hw : w₁ i = w₁ j := congrArg (fun z : ↥W × ↥W × ↥W => z.1.1) hrest
    have hw₂ : w₂ i = w₂ j := congrArg (fun z : ↥W × ↥W × ↥W => z.2.1.1) hrest
    have hy : (wit i).2 = (wit j).2 :=
      congrArg (fun z : ↥W × ↥W × ↥W => z.2.2.1) hrest
    rcases hwit i with hi | hi
    · rcases hwit j with hj | hj
      · have hyj : (wit i).2 ∈ S₁ j := by rw [hy]; exact hj.2
        obtain ⟨hxx, hSS₁, hSS₂⟩ := overlap_recovery hlinear hw hw₂
          (hS₁ i) (hS₁ j) (hS₂ i) (hS₂ j) hi.2 hyj
          (hx₁ i) (hx₁ j) (hx₂ i) (hx₂ j)
          (hmax₁ i) (hmax₁ j) (hmax₂ i) (hmax₂ j)
        exact hext i j hxx hw hw₂ hSS₁ hSS₂
      · rw [hi.1, hj.1] at hside
        contradiction
    · rcases hwit j with hj | hj
      · rw [hi.1, hj.1] at hside
        contradiction
      · have hyj : (wit i).2 ∈ S₂ j := by rw [hy]; exact hj.2
        obtain ⟨hxx, hSS₂, hSS₁⟩ := overlap_recovery hlinear hw₂ hw
          (hS₂ i) (hS₂ j) (hS₁ i) (hS₁ j) hi.2 hyj
          (hx₂ i) (hx₂ j) (hx₁ i) (hx₁ j)
          (hmax₂ i) (hmax₂ j) (hmax₁ i) (hmax₁ j)
        exact hext i j hxx hw hw₂ hSS₁ hSS₂
  calc
    Fintype.card ι ≤ Fintype.card (Bool × (↥W × ↥W × ↥W)) :=
      Fintype.card_le_of_injective code hcode
    _ = 2 * W.card ^ 3 := by
      simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_coe]
      ring

end PaperB.L20
