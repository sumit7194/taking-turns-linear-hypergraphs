import L20Defs
import Mathlib.Data.Fin.Tuple.Basic

/-!
Finite word calculations for `S4_moment`.  No Stirling numbers are used.
-/

open Finset
open scoped BigOperators

noncomputable section
namespace PaperB.L20.S4

variable {B : Type*} [DecidableEq B]

/-- The finite range of a word. -/
def wordRange {m : ℕ} (p : Fin m → B) : Finset B := univ.image p

/-- A chosen occurrence of each value in the range. -/
noncomputable def representative {m : ℕ} (p : Fin m → B)
    (b : {b // b ∈ wordRange p}) : Fin m :=
  Classical.choose (Finset.mem_image.mp b.property)

lemma representative_spec {m : ℕ} (p : Fin m → B)
    (b : {b // b ∈ wordRange p}) : p (representative p b) = b := by
  exact (Classical.choose_spec (Finset.mem_image.mp b.property)).2

lemma representative_injective {m : ℕ} (p : Fin m → B) :
    Function.Injective (representative p) := by
  intro a b hab
  apply Subtype.ext
  rw [← representative_spec p a, ← representative_spec p b, hab]

/-- The chosen occurrences, one for each distinct value of the word. -/
noncomputable def representatives {m : ℕ} (p : Fin m → B) : Finset (Fin m) :=
  univ.image (representative p)

lemma representative_mem_representatives {m : ℕ} (p : Fin m → B)
    (b : {b // b ∈ wordRange p}) : representative p b ∈ representatives p := by
  exact Finset.mem_image.mpr ⟨b, mem_univ _, rfl⟩

lemma card_representatives {m : ℕ} (p : Fin m → B) :
    (representatives p).card = (wordRange p).card := by
  rw [representatives, Finset.card_image_of_injective _ (representative_injective p)]
  simp

lemma prod_representatives {m : ℕ} (p : Fin m → B) (X : B → ℝ) :
    (∏ i ∈ representatives p, X (p i)) = ∏ b ∈ wordRange p, X b := by
  classical
  rw [representatives, Finset.prod_image (representative_injective p).injOn]
  simp_rw [representative_spec]
  simp only [Finset.prod_coe_sort]

/-- Repeated positions cost at most `ρ`; the remaining product is over the range. -/
lemma word_product_le {m : ℕ} (p : Fin m → B) (X : B → ℝ)
    (hX : ∀ b, 0 ≤ X b) (ρ : ℝ) (hρ : 0 ≤ ρ) (hXρ : ∀ b, X b ≤ ρ) :
    (∏ i, X (p i)) ≤ ρ ^ (m - (wordRange p).card) * ∏ b ∈ wordRange p, X b := by
  classical
  have hfactor : ∀ i, X (p i) ≤
      if i ∈ representatives p then X (p i) else ρ := by
    intro i
    split_ifs with hi
    · exact le_rfl
    · exact hXρ _
  calc
    (∏ i, X (p i)) ≤ ∏ i, if i ∈ representatives p then X (p i) else ρ := by
      exact Finset.prod_le_prod₀ (fun i _ => hX _) (fun i _ => hfactor i)
    _ = (∏ i ∈ representatives p, X (p i)) *
        ρ ^ (m - (representatives p).card) := by
      rw [Finset.prod_ite]
      have hfilter : (univ.filter fun x : Fin m => x ∈ representatives p) =
          representatives p := by ext x; simp
      have hfilterCompl : (univ.filter fun x : Fin m => x ∉ representatives p) =
          (representatives p)ᶜ := by ext x; simp
      rw [hfilter, hfilterCompl]
      simp only [Finset.prod_const, Finset.card_compl, Fintype.card_fin]
    _ = ρ ^ (m - (wordRange p).card) * ∏ b ∈ wordRange p, X b := by
      rw [prod_representatives, card_representatives, mul_comm]

/-- The coefficient attached to a word of length `m`. -/
def wordWeight (α ρ : ℝ) (r m : ℕ) (p : Fin m → B) : ℝ :=
  ρ ^ (m - (wordRange p).card) * α ^ (r * (wordRange p).card)

lemma wordRange_snoc {m : ℕ} (p : Fin m → B) (b : B) :
    wordRange (Fin.snoc p b) = insert b (wordRange p) := by
  classical
  ext x
  simp [wordRange, Fin.exists_fin_succ', or_comm, eq_comm]

lemma card_wordRange_le {m : ℕ} (p : Fin m → B) : (wordRange p).card ≤ m := by
  calc
    (wordRange p).card ≤ (univ : Finset (Fin m)).card := Finset.card_image_le
    _ = m := by simp

lemma wordWeight_snoc_of_mem (α ρ : ℝ) (r m : ℕ) (p : Fin m → B) (b : B)
    (hb : b ∈ wordRange p) :
    wordWeight α ρ r (m + 1) (Fin.snoc p b) = ρ * wordWeight α ρ r m p := by
  have hR : wordRange (Fin.snoc p b) = wordRange p := by
    rw [wordRange_snoc, Finset.insert_eq_self.mpr hb]
  have hs := card_wordRange_le p
  simp only [wordWeight, hR]
  rw [show m + 1 - (wordRange p).card = (m - (wordRange p).card) + 1 by omega, pow_succ]
  ring

lemma wordWeight_snoc_of_not_mem (α ρ : ℝ) (r m : ℕ) (p : Fin m → B) (b : B)
    (hb : b ∉ wordRange p) :
    wordWeight α ρ r (m + 1) (Fin.snoc p b) = α ^ r * wordWeight α ρ r m p := by
  have hR : wordRange (Fin.snoc p b) = insert b (wordRange p) := wordRange_snoc p b
  have hc : (wordRange (Fin.snoc p b)).card = (wordRange p).card + 1 := by
    rw [hR, Finset.card_insert_of_notMem hb]
  have hs := card_wordRange_le p
  simp only [wordWeight, hc]
  rw [show m + 1 - ((wordRange p).card + 1) = m - (wordRange p).card by omega,
    show r * ((wordRange p).card + 1) = r * (wordRange p).card + r by ring, pow_add]
  ring

/-- One extension step for the word sum. -/
lemma sum_snoc_wordWeight_le (α ρ : ℝ) (r m d : ℕ) [Fintype B]
    (hα : 0 ≤ α) (hρ : 0 ≤ ρ) (hd : Fintype.card B ≤ d) (p : Fin m → B) :
    (∑ b, wordWeight α ρ r (m + 1) (Fin.snoc p b)) ≤
      ((d : ℝ) * α ^ r + m * ρ) * wordWeight α ρ r m p := by
  classical
  let R := wordRange p
  have hw : 0 ≤ wordWeight α ρ r m p := by
    exact mul_nonneg (pow_nonneg hρ _) (pow_nonneg hα _)
  have hsplit : (∑ b, wordWeight α ρ r (m + 1) (Fin.snoc p b)) =
      (∑ b ∈ R, ρ * wordWeight α ρ r m p) +
        ∑ b ∈ univ.filter (fun b => b ∉ R), α ^ r * wordWeight α ρ r m p := by
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun b => b ∈ R)
      (fun b => wordWeight α ρ r (m + 1) (Fin.snoc p b))]
    have hf : univ.filter (fun b => b ∈ R) = R := by ext b; simp
    rw [hf]
    apply congrArg₂ (· + ·)
    · apply Finset.sum_congr rfl
      intro b hb
      exact wordWeight_snoc_of_mem α ρ r m p b hb
    · apply Finset.sum_congr rfl
      intro b hb
      exact wordWeight_snoc_of_not_mem α ρ r m p b (Finset.mem_filter.mp hb).2
  rw [hsplit]
  have hold : (∑ b ∈ R, ρ * wordWeight α ρ r m p) ≤
      (m : ℝ) * ρ * wordWeight α ρ r m p := by
    simp only [Finset.sum_const, nsmul_eq_mul]
    have hc : (R.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast card_wordRange_le p
    have hρw : 0 ≤ ρ * wordWeight α ρ r m p := mul_nonneg hρ hw
    nlinarith
  have hnew : (∑ b ∈ univ.filter (fun b => b ∉ R), α ^ r * wordWeight α ρ r m p) ≤
      (d : ℝ) * α ^ r * wordWeight α ρ r m p := by
    calc
      (∑ b ∈ univ.filter (fun b => b ∉ R), α ^ r * wordWeight α ρ r m p) ≤
          ∑ _b : B, α ^ r * wordWeight α ρ r m p := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        intro b hb hnb
        exact mul_nonneg (pow_nonneg hα _) hw
      _ = (Fintype.card B : ℝ) * α ^ r * wordWeight α ρ r m p := by
        simp [nsmul_eq_mul, mul_assoc]
      _ ≤ (d : ℝ) * α ^ r * wordWeight α ρ r m p := by
        have hc : (Fintype.card B : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        have hnon : 0 ≤ α ^ r * wordWeight α ρ r m p := mul_nonneg (pow_nonneg hα _) hw
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (pow_nonneg hα _)) hw
  nlinarith

/-- The exact finite word-sum bound used by S4. -/
theorem sum_wordWeight_le (α ρ : ℝ) (r d : ℕ) [Fintype B]
    (hα : 0 ≤ α) (hρ : 0 ≤ ρ) (hd : Fintype.card B ≤ d) (m : ℕ) :
    (∑ p : Fin m → B, wordWeight α ρ r m p) ≤
      ∏ j ∈ range m, ((d : ℝ) * α ^ r + j * ρ) := by
  induction m with
  | zero => simp [wordWeight, wordRange]
  | succ m ih =>
      rw [Finset.prod_range_succ]
      calc
        (∑ p : Fin (m + 1) → B, wordWeight α ρ r (m + 1) p) =
            ∑ q : Fin m → B, ∑ b : B, wordWeight α ρ r (m + 1) (Fin.snoc q b) := by
          let e := (Fin.snocEquiv (fun _ : Fin (m + 1) => B)).symm
          calc
            (∑ p : Fin (m + 1) → B, wordWeight α ρ r (m + 1) p) =
                ∑ z : B × (Fin m → B), wordWeight α ρ r (m + 1) (Fin.snoc z.2 z.1) := by
              exact Fintype.sum_equiv e _ _ (fun p => by simp [e])
            _ = ∑ b : B, ∑ q : Fin m → B,
                wordWeight α ρ r (m + 1) (Fin.snoc q b) := by
              rw [Fintype.sum_prod_type]
            _ = ∑ q : Fin m → B, ∑ b : B,
                wordWeight α ρ r (m + 1) (Fin.snoc q b) := Finset.sum_comm
        _ ≤ ∑ q : Fin m → B,
            ((d : ℝ) * α ^ r + m * ρ) * wordWeight α ρ r m q := by
          exact Finset.sum_le_sum fun q _ => sum_snoc_wordWeight_le α ρ r m d hα hρ hd q
        _ = ((d : ℝ) * α ^ r + m * ρ) *
            ∑ q : Fin m → B, wordWeight α ρ r m q := by rw [Finset.mul_sum]
        _ ≤ ((d : ℝ) * α ^ r + m * ρ) *
            ∏ j ∈ range m, ((d : ℝ) * α ^ r + j * ρ) := by
          have hcoef : 0 ≤ (d : ℝ) * α ^ r + m * ρ := by positivity
          exact mul_le_mul_of_nonneg_left ih hcoef
        _ = (∏ j ∈ range m, ((d : ℝ) * α ^ r + j * ρ)) *
            ((d : ℝ) * α ^ r + m * ρ) := by ring

end PaperB.L20.S4
