import S3eCounting

open Finset

noncomputable section
namespace PaperB.L20

variable {n : ℕ}

/-- A finite family of target charges with an old prerequisite has at most
`2 * |W|^2` members. -/
lemma card_target_overlap_le {E : Finset (Finset (Fin n))} {σ : Equiv.Perm (Fin n)}
    (hlinear : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → (e ∩ f).card ≤ 1)
    {W : Finset (Fin n)} {v : Fin n} {ι : Type*} [Fintype ι]
    (x w : ι → Fin n) (S T : ι → Finset (Fin n))
    (hw : ∀ i, w i ∈ W)
    (hS : ∀ i, S i ∈ blocks E σ (w i)) (hT : ∀ i, T i ∈ blocks E σ v)
    (hxS : ∀ i, x i ∈ S i) (hxT : ∀ i, x i ∈ T i)
    (hmaxS : ∀ i, ∀ z ∈ S i, σ z ≤ σ (x i))
    (hmaxT : ∀ i, ∀ z ∈ T i, σ z ≤ σ (x i))
    (hold : ∀ i, ∃ y ∈ W, y ∈ (S i).erase (x i) ∪ (T i).erase (x i))
    (hext : ∀ i j, x i = x j → w i = w j → S i = S j → T i = T j → i = j) :
    Fintype.card ι ≤ 2 * W.card ^ 2 := by
  classical
  have hold' (i : ι) : ∃ z : Bool × Fin n, z.2 ∈ W ∧
      ((z.1 = false ∧ z.2 ∈ S i) ∨ (z.1 = true ∧ z.2 ∈ T i)) := by
    obtain ⟨y, hyW, hy⟩ := hold i
    rw [mem_union] at hy
    rcases hy with hy | hy
    · exact ⟨(false, y), hyW, Or.inl ⟨rfl, mem_of_mem_erase hy⟩⟩
    · exact ⟨(true, y), hyW, Or.inr ⟨rfl, mem_of_mem_erase hy⟩⟩
  let wit (i : ι) : Bool × Fin n := Classical.choose (hold' i)
  have hwitW (i : ι) : (wit i).2 ∈ W := (Classical.choose_spec (hold' i)).1
  have hwit (i : ι) :
      ((wit i).1 = false ∧ (wit i).2 ∈ S i) ∨
        ((wit i).1 = true ∧ (wit i).2 ∈ T i) :=
    (Classical.choose_spec (hold' i)).2
  let code : ι → Bool × (↥W × ↥W) := fun i =>
    ((wit i).1, (⟨w i, hw i⟩, ⟨(wit i).2, hwitW i⟩))
  have hcode : Function.Injective code := by
    intro i j hij
    dsimp only [code] at hij
    have hside : (wit i).1 = (wit j).1 :=
      congrArg (fun z : Bool × (↥W × ↥W) => z.1) hij
    have hrest := congrArg (fun z : Bool × (↥W × ↥W) => z.2) hij
    have hww : w i = w j := congrArg (fun z : ↥W × ↥W => z.1.1) hrest
    have hy : (wit i).2 = (wit j).2 :=
      congrArg (fun z : ↥W × ↥W => z.2.1) hrest
    rcases hwit i with hi | hi
    · rcases hwit j with hj | hj
      · have hyj : (wit i).2 ∈ S j := by rw [hy]; exact hj.2
        obtain ⟨hxx, hSS, hTT⟩ := overlap_recovery hlinear hww rfl
          (hS i) (hS j) (hT i) (hT j) hi.2 hyj
          (hxS i) (hxS j) (hxT i) (hxT j)
          (hmaxS i) (hmaxS j) (hmaxT i) (hmaxT j)
        exact hext i j hxx hww hSS hTT
      · rw [hi.1, hj.1] at hside
        contradiction
    · rcases hwit j with hj | hj
      · rw [hi.1, hj.1] at hside
        contradiction
      · have hyj : (wit i).2 ∈ T j := by rw [hy]; exact hj.2
        obtain ⟨hxx, hTT, hSS⟩ := overlap_recovery hlinear rfl hww
          (hT i) (hT j) (hS i) (hS j) hi.2 hyj
          (hxT i) (hxT j) (hxS i) (hxS j)
          (hmaxT i) (hmaxT j) (hmaxS i) (hmaxS j)
        exact hext i j hxx hww hSS hTT
  calc
    Fintype.card ι ≤ Fintype.card (Bool × (↥W × ↥W)) :=
      Fintype.card_le_of_injective code hcode
    _ = 2 * W.card ^ 2 := by
      simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_coe]
      ring

end PaperB.L20
