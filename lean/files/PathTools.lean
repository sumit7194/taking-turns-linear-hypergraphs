import LemmaT

/-!
# Path tools with a free invariant

They replace `N2CappedPath`, `N2CappedBudget`, `N2CappedRecursionAssembly` and `N2CappedRecursion`.
There the hypotheses were asked for ALL states, which is impossible (see `Vacuous.lean`), and the
charges were bounded pointwise, where only their EXPECTATION is small.
Here `Inv` is any invariant of the reachable states, and the charges come out as expectations.
-/

open Finset
open scoped BigOperators

namespace PaperB.LemmaT
noncomputable section
universe u
variable {V : Type u} [DecidableEq V]

lemma Process.branch_sum (P : Process V) (ρ : ℝ) (s : State V) (x : V) :
    P.branchProb ρ s x false + P.branchProb ρ s x true = 1 := by
  unfold Process.branchProb choiceProb
  cases P.forcedOut s x <;> simp

/-- Main path inequality. `l` counts the internal penalty used so far, `K` is its maximum,
`U` bounds the increase at a step. -/
theorem Process.path_le (P : Process V) (ρ b : ℝ) (Z : List V → State V → ℝ)
    (pen : List V → State V → ℕ) (K : ℕ) (U : List V → State V → ℝ)
    (Inv : List V → ℕ → State V → Prop)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hb₀ : 0 ≤ b) (hb₁ : b ≤ 1)
    (hw : ∀ xs l s, Inv xs l s → WeightBounded ρ s)
    (hZ : ∀ s l, Inv [] l s → 0 ≤ Z [] s)
    (hK : ∀ s l, Inv [] l s → l ≤ K)
    (hclosed : ∀ x xs l s bit, Inv (x :: xs) l s →
      Inv xs (l + pen (x :: xs) s) (P.step ρ s x bit))
    (hstep : ∀ x xs l s, Inv (x :: xs) l s →
      P.branchProb ρ s x false * (Z xs (P.step ρ s x false) * b ^ (l + pen (x :: xs) s)) +
        P.branchProb ρ s x true * (Z xs (P.step ρ s x true) * b ^ (l + pen (x :: xs) s)) ≤
        Z (x :: xs) s * b ^ l + U (x :: xs) s) :
    ∀ (order : List V) (l : ℕ) (s : State V), Inv order l s →
      b ^ K * P.expectation ρ (Z []) order s ≤ Z order s * b ^ l +
        ∑ i ∈ range order.length, P.expectation ρ (U (order.drop i)) (order.take i) s := by
  intro order
  induction order with
  | nil =>
      intro l s hs
      have hp : b ^ K ≤ b ^ l := pow_le_pow_of_le_one hb₀ hb₁ (hK s l hs)
      simpa [Process.expectation, mul_comm] using mul_le_mul_of_nonneg_left hp (hZ s l hs)
  | cons x xs ih =>
      intro l s hs
      have ihf := ih _ _ (hclosed x xs l s false hs)
      have iht := ih _ _ (hclosed x xs l s true hs)
      have hpf : 0 ≤ P.branchProb ρ s x false :=
        P.branchProb_nonneg ρ s x false (hw _ _ _ hs) hρ₀ hρ₁
      have hpt : 0 ≤ P.branchProb ρ s x true :=
        P.branchProb_nonneg ρ s x true (hw _ _ _ hs) hρ₀ hρ₁
      have h1 := mul_le_mul_of_nonneg_left ihf hpf
      have h2 := mul_le_mul_of_nonneg_left iht hpt
      have h3 := hstep x xs l s hs
      rw [List.length_cons, Finset.sum_range_succ']
      simp only [List.drop_succ_cons, List.take_succ_cons, List.drop_zero, List.take_zero,
        Process.expectation, Finset.sum_add_distrib, ← Finset.mul_sum]
      nlinarith [h1, h2, h3]

/-- Monotonicity of the expectation on the states allowed by an invariant. -/
theorem Process.expectation_mono_inv (P : Process V) (ρ : ℝ) (f g : State V → ℝ)
    (Inv : List V → State V → Prop) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hw : ∀ xs s, Inv xs s → WeightBounded ρ s)
    (hclosed : ∀ x xs s bit, Inv (x :: xs) s → Inv xs (P.step ρ s x bit))
    (hfg : ∀ s, Inv [] s → f s ≤ g s) :
    ∀ (order : List V) (s : State V), Inv order s →
      P.expectation ρ f order s ≤ P.expectation ρ g order s := by
  intro order
  induction order with
  | nil => intro s hs; exact hfg s hs
  | cons x xs ih =>
      intro s hs
      exact add_le_add
        (mul_le_mul_of_nonneg_left (ih _ (hclosed x xs s false hs))
          (P.branchProb_nonneg ρ s x false (hw _ _ hs) hρ₀ hρ₁))
        (mul_le_mul_of_nonneg_left (ih _ (hclosed x xs s true hs))
          (P.branchProb_nonneg ρ s x true (hw _ _ hs) hρ₀ hρ₁))

lemma Process.expectation_add (P : Process V) (ρ : ℝ) (f g : State V → ℝ) :
    ∀ (order : List V) (s : State V), P.expectation ρ (fun s => f s + g s) order s =
      P.expectation ρ f order s + P.expectation ρ g order s := by
  intro order
  induction order with
  | nil => intro s; rfl
  | cons x xs ih => intro s; simp only [Process.expectation, ih]; ring

lemma Process.expectation_const_mul (P : Process V) (ρ c : ℝ) (f : State V → ℝ) :
    ∀ (order : List V) (s : State V),
      P.expectation ρ (fun s => c * f s) order s = c * P.expectation ρ f order s := by
  intro order
  induction order with
  | nil => intro s; rfl
  | cons x xs ih => intro s; simp only [Process.expectation, ih]; ring

lemma Process.expectation_const (P : Process V) (ρ c : ℝ) :
    ∀ (order : List V) (s : State V), P.expectation ρ (fun _ => c) order s = c := by
  intro order
  induction order with
  | nil => intro s; rfl
  | cons x xs ih =>
      intro s
      simp only [Process.expectation, ih]
      rw [← add_mul, P.branch_sum, one_mul]

/-- Splitting the order. -/
lemma Process.expectation_append (P : Process V) (ρ : ℝ) (f : State V → ℝ) (ys : List V) :
    ∀ (xs : List V) (s : State V), P.expectation ρ f (xs ++ ys) s =
      P.expectation ρ (fun t => P.expectation ρ f ys t) xs s := by
  intro xs
  induction xs with
  | nil => intro s; rfl
  | cons x xs ih => intro s; simp only [List.cons_append, Process.expectation, ih]

end
end PaperB.LemmaT
#print axioms PaperB.LemmaT.Process.path_le
