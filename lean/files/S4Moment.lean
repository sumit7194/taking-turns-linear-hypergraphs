import S4Words
import S4F
import S4XY
import PathTools

/-! Proof of the exact statement of `S4_moment` from `Skeleton.lean`. -/

open Finset
open scoped BigOperators
open PaperB.LemmaT

noncomputable section
namespace PaperB.L20.S4

universe u

lemma expectation_scaled_sum_pow {V : Type u} [DecidableEq V]
    {B : Type*} [Fintype B] [DecidableEq B]
    (P : Process V) (ρ κ : ℝ) (Z : B → State V → ℝ) (m : ℕ)
    (order : List V) (s : State V) :
    P.expectation ρ (fun t => (κ * ∑ b, Z b t) ^ m) order s =
      κ ^ m * ∑ p : Fin m → B, P.expectation ρ (fun t => ∏ i, Z (p i) t) order s := by
  classical
  have hfun : (fun t => (κ * ∑ b, Z b t) ^ m) =
      (fun t => κ ^ m * ∑ p : Fin m → B, ∏ i, Z (p i) t) := by
    funext t
    rw [mul_pow, Fintype.sum_pow]
  rw [hfun, P.expectation_const_mul]
  congr 1
  simpa using expectation_sum P ρ univ (fun p : Fin m → B => fun t => ∏ i, Z (p i) t) order s

variable {n : ℕ}

lemma expectation_word_le (E : Finset (Finset (Fin n))) (r d : ℕ)
    (σ : Equiv.Perm (Fin n)) (hr : 2 ≤ r) (hE : Ordered E r d σ)
    (α ρ : ℝ) (hα : 0 < α) (hαρ : α ≤ ρ) (hρ : ρ ≤ 1 / 2)
    (v : Fin n) (m : ℕ) (M : ℝ) (hM : 1 ≤ M)
    (hF : ∀ N, 1 ≤ N → N ≤ r * m → F E σ v true α ρ N ≤ M)
    (p : Fin m → {S : Finset (Fin n) // S ∈ blocks E σ v}) :
    (proc E σ v true).expectation ρ (fun s => ∏ i, X σ ρ s (p i).val)
      (before σ v) (initial α) ≤ M * wordWeight α ρ r m p := by
  classical
  have hρ₁ : ρ < 1 := by linarith
  have hρ₀ : 0 ≤ ρ := hα.le.trans hαρ
  let R := wordRange p
  have hRcard : R.card ≤ m := card_wordRange_le p
  have hpoint : ∀ s : State (Fin n), WeightBounded ρ s →
      (∏ i, X σ ρ s (p i).val) ≤
        ρ ^ (m - R.card) * ∏ b ∈ R, X σ ρ s b.val := by
    intro s hs
    exact word_product_le p (fun b => X σ ρ s b.val)
      (fun b => X_nonneg σ hρ₀ s hs b.val) ρ hρ₀
      (fun b => X_le_rho σ hρ₀ s b.val)
  have hmono :
      (proc E σ v true).expectation ρ (fun s => ∏ i, X σ ρ s (p i).val)
        (before σ v) (initial α) ≤
      (proc E σ v true).expectation ρ
        (fun s => ρ ^ (m - R.card) * ∏ b ∈ R, X σ ρ s b.val)
        (before σ v) (initial α) := by
    exact (proc E σ v true).expectation_mono_inv ρ _ _
      (Inv := fun _ s => WeightBounded ρ s) hρ₀ hρ₁
      (fun _ _ hs => hs)
      (fun x xs s bit hs => (proc E σ v true).step_weightBounded ρ s x bit hs hρ₀ hρ₁)
      hpoint (before σ v) (initial α) (initial_weightBounded hα.le hαρ)
  rw [(proc E σ v true).expectation_const_mul] at hmono
  have hprod := expectation_prod_X_subtype_le E r d σ hr hE α ρ hα hαρ hρ v m M hM hF R hRcard
  calc
    (proc E σ v true).expectation ρ (fun s => ∏ i, X σ ρ s (p i).val)
        (before σ v) (initial α) ≤
        ρ ^ (m - R.card) * (M * α ^ (r * R.card)) :=
      hmono.trans (mul_le_mul_of_nonneg_left hprod (pow_nonneg hρ₀ _))
    _ = M * wordWeight α ρ r m p := by
      dsimp [R, wordWeight]
      ring

/-- The moment bound from a bound on `F`; this is the statement of `S4_moment`. -/
theorem S4_moment_proof (E : Finset (Finset (Fin n))) (r d : ℕ)
    (σ : Equiv.Perm (Fin n)) (hr : 2 ≤ r) (hE : Ordered E r d σ)
    (α ρ : ℝ) (hα : 0 < α) (hαρ : α ≤ ρ) (hρ : ρ ≤ 1 / 2)
    (v : Fin n) (m : ℕ) (M : ℝ) (hM : 1 ≤ M)
    (hF : ∀ N, 1 ≤ N → N ≤ r * m → F E σ v true α ρ N ≤ M) :
    (proc E σ v true).expectation ρ (fun s => Y E σ v ρ s ^ m) (before σ v) (initial α) ≤
      M * (-Real.log (1 - ρ) / ρ) ^ m * ∏ j ∈ range m, ((d : ℝ) * α ^ r + j * ρ) := by
  classical
  have hρ₁ : ρ < 1 := by linarith
  have hρ₀ : 0 ≤ ρ := hα.le.trans hαρ
  have hρpos : 0 < ρ := hα.trans_le hαρ
  let κ : ℝ := -Real.log (1 - ρ) / ρ
  have hκ₀ : 0 ≤ κ := by
    apply div_nonneg
    · exact neg_log_one_sub_nonneg hρ₀ (by linarith)
    · exact hρ₀
  have hmono :
      (proc E σ v true).expectation ρ (fun s => Y E σ v ρ s ^ m)
        (before σ v) (initial α) ≤
      (proc E σ v true).expectation ρ
        (fun s => (κ * ∑ S : {S : Finset (Fin n) // S ∈ blocks E σ v}, X σ ρ s S.val) ^ m)
        (before σ v) (initial α) := by
    apply (proc E σ v true).expectation_mono_inv ρ _ _
      (Inv := fun _ s => WeightBounded ρ s) hρ₀ hρ₁
      (fun _ _ hs => hs)
      (fun x xs s bit hs => (proc E σ v true).step_weightBounded ρ s x bit hs hρ₀ hρ₁)
      _ (before σ v) (initial α) (initial_weightBounded hα.le hαρ)
    intro s hs
    have hp := pow_le_pow_left₀ (Y_nonneg E σ v hρ₀ hρ₁ s hs)
      (Y_le_kappa_mul E σ v hρpos hρ₁ s hs) m
    simpa only [κ, Finset.sum_coe_sort] using hp
  rw [expectation_scaled_sum_pow] at hmono
  have hd : Fintype.card {S : Finset (Fin n) // S ∈ blocks E σ v} ≤ d := by
    simpa only [Fintype.card_coe] using card_blocks_le hE v
  have hwords :
      (∑ p : Fin m → {S : Finset (Fin n) // S ∈ blocks E σ v},
        (proc E σ v true).expectation ρ (fun s => ∏ i, X σ ρ s (p i).val)
          (before σ v) (initial α)) ≤
        M * ∏ j ∈ range m, ((d : ℝ) * α ^ r + j * ρ) := by
    calc
      (∑ p : Fin m → {S : Finset (Fin n) // S ∈ blocks E σ v},
          (proc E σ v true).expectation ρ (fun s => ∏ i, X σ ρ s (p i).val)
            (before σ v) (initial α)) ≤
          ∑ p : Fin m → {S : Finset (Fin n) // S ∈ blocks E σ v},
            M * wordWeight α ρ r m p := by
        exact Finset.sum_le_sum fun p _ =>
          expectation_word_le E r d σ hr hE α ρ hα hαρ hρ v m M hM hF p
      _ = M * ∑ p : Fin m → {S : Finset (Fin n) // S ∈ blocks E σ v},
            wordWeight α ρ r m p := by rw [Finset.mul_sum]
      _ ≤ M * ∏ j ∈ range m, ((d : ℝ) * α ^ r + j * ρ) := by
        exact mul_le_mul_of_nonneg_left
          (sum_wordWeight_le α ρ r d hα.le hρ₀ hd m) (zero_le_one.trans hM)
  calc
    (proc E σ v true).expectation ρ (fun s => Y E σ v ρ s ^ m)
        (before σ v) (initial α) ≤
        κ ^ m * ∑ p : Fin m → {S : Finset (Fin n) // S ∈ blocks E σ v},
          (proc E σ v true).expectation ρ (fun s => ∏ i, X σ ρ s (p i).val)
            (before σ v) (initial α) := hmono
    _ ≤ κ ^ m * (M * ∏ j ∈ range m, ((d : ℝ) * α ^ r + j * ρ)) :=
      mul_le_mul_of_nonneg_left hwords (pow_nonneg hκ₀ m)
    _ = M * (-Real.log (1 - ρ) / ρ) ^ m *
        ∏ j ∈ range m, ((d : ℝ) * α ^ r + j * ρ) := by
      dsimp [κ]
      ring

end PaperB.L20.S4
