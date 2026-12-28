import LemmaT
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-! Finite Boolean paths and the exact original/modified change of measure. -/

open Finset
open scoped BigOperators

namespace PaperB.L20.S2

open PaperB.LemmaT

noncomputable section

universe u
variable {V : Type u} [DecidableEq V]

local instance : ∀ (p : Prop), Decidable p := Classical.propDecidable

/-- Boolean lists of a fixed length, without duplicates. -/
def consEmbedding (b : Bool) : List Bool ↪ List Bool where
  toFun := List.cons b
  inj' := by intro a c h; simpa using h

@[simp] theorem consEmbedding_apply (b : Bool) (bits : List Bool) :
    consEmbedding b bits = b :: bits := rfl

def bitLists : ℕ → Finset (List Bool)
  | 0 => {[]}
  | n + 1 =>
      (bitLists n).map (consEmbedding false) ∪ (bitLists n).map (consEmbedding true)

@[simp] theorem mem_bitLists (n : ℕ) (bits : List Bool) :
    bits ∈ bitLists n ↔ bits.length = n := by
  induction n generalizing bits with
  | zero => cases bits <;> simp [bitLists]
  | succ n ih =>
      cases bits with
      | nil => simp [bitLists]
      | cons b bs => cases b <;> simp [bitLists, ih]

theorem disjoint_bitLists_maps (n : ℕ) :
    Disjoint ((bitLists n).map (consEmbedding false))
      ((bitLists n).map (consEmbedding true)) := by
  refine Finset.disjoint_left.mpr ?_
  intro bits hfalse htrue
  simp only [Finset.mem_map] at hfalse htrue
  obtain ⟨a, ha, rfl⟩ := hfalse
  obtain ⟨b, hb, h⟩ := htrue
  change true :: b = false :: a at h
  simp at h

theorem sum_bitLists_succ (n : ℕ) (f : List Bool → ℝ) :
    (∑ bits ∈ bitLists (n + 1), f bits) =
      (∑ bits ∈ bitLists n, f (false :: bits)) +
        ∑ bits ∈ bitLists n, f (true :: bits) := by
  rw [bitLists, Finset.sum_union (disjoint_bitLists_maps n)]
  simp

/-- The final state reached by an explicitly specified Boolean path. -/
def _root_.PaperB.LemmaT.Process.run (P : Process V) (ρ : ℝ) (s : State V) :
    List V → List Bool → State V
  | x :: xs, b :: bs => P.run ρ (P.step ρ s x b) xs bs
  | _, _ => s

/-- The probability of one explicitly specified Boolean path. -/
def _root_.PaperB.LemmaT.Process.pathMass (P : Process V) (ρ : ℝ) (s : State V) :
    List V → List Bool → ℝ
  | [], [] => 1
  | x :: xs, b :: bs =>
      P.branchProb ρ s x b * P.pathMass ρ (P.step ρ s x b) xs bs
  | _, _ => 0

/-- The recursive expectation agrees with the explicit sum over Boolean paths. -/
theorem _root_.PaperB.LemmaT.Process.expectation_eq_sum_pathMass (P : Process V) (ρ : ℝ)
    (f : State V → ℝ) (order : List V) (s : State V) :
    P.expectation ρ f order s =
      ∑ bits ∈ bitLists order.length,
        P.pathMass ρ s order bits * f (P.run ρ s order bits) := by
  induction order generalizing s with
  | nil => simp [Process.expectation, Process.pathMass, Process.run, bitLists]
  | cons x xs ih =>
      simp [Process.expectation, Process.pathMass, Process.run,
        sum_bitLists_succ, ih, Finset.mul_sum, mul_assoc]

/-- The two versions of one process have the same deterministic transitions. -/
def original (P : Process V) : Process V := { P with modified := false }
def modified (P : Process V) : Process V := { P with modified := true }

@[simp] lemma original_step (P : Process V) (ρ : ℝ) (s : State V) (x : V) (b : Bool) :
    (original P).step ρ s x b = P.step ρ s x b := rfl

@[simp] lemma modified_step (P : Process V) (ρ : ℝ) (s : State V) (x : V) (b : Bool) :
    (modified P).step ρ s x b = P.step ρ s x b := rfl

@[simp] lemma original_q (P : Process V) (ρ : ℝ) (s : State V) (x : V) :
    (original P).q ρ s x = P.q ρ s x := rfl

@[simp] lemma modified_q (P : Process V) (ρ : ℝ) (s : State V) (x : V) :
    (modified P).q ρ s x = P.q ρ s x := rfl

@[simp] lemma original_run (P : Process V) (ρ : ℝ) (s : State V)
    (order : List V) (bits : List Bool) :
    (original P).run ρ s order bits = P.run ρ s order bits := by
  induction order generalizing s bits with
  | nil => cases bits <;> rfl
  | cons x xs ih => cases bits <;> simp [Process.run, ih]

@[simp] lemma modified_run (P : Process V) (ρ : ℝ) (s : State V)
    (order : List V) (bits : List Bool) :
    (modified P).run ρ s order bits = P.run ρ s order bits := by
  induction order generalizing s bits with
  | nil => cases bits <;> rfl
  | cons x xs ih => cases bits <;> simp [Process.run, ih]

@[simp] lemma original_forcedOut (P : Process V) (s : State V) (x : V) :
    (original P).forcedOut s x = false := by
  simp [original, Process.forcedOut]

/-- The rank guard in `forcedOut` is redundant with the one in activation. -/
@[simp] lemma modified_forcedOut_eq_activates (P : Process V) (s : State V) (x : V) :
    (modified P).forcedOut s x = P.activates s x P.target := by
  by_cases h : P.rank x < P.rank P.target <;>
    simp [Process.forcedOut, Process.activates, modified, h]

/-- A good history never selects an activator of the target. -/
def goodPath (P : Process V) (ρ : ℝ) (s : State V) :
    List V → List Bool → Prop
  | x :: xs, b :: bs =>
      ((modified P).forcedOut s x = true → b = false) ∧
        goodPath P ρ (P.step ρ s x b) xs bs
  | _, _ => True

/-- The product of `1-q` at steps activating the target. -/
def pathProduct (P : Process V) (ρ : ℝ) (s : State V) :
    List V → List Bool → ℝ
  | x :: xs, b :: bs =>
      (if (modified P).forcedOut s x = true then 1 - P.q ρ s x else 1) *
        pathProduct P ρ (P.step ρ s x b) xs bs
  | _, _ => 1

/-- The activation cost along an explicit Boolean path. -/
def pathY (P : Process V) (ρ : ℝ) (s : State V) : List V → List Bool → ℝ
  | x :: xs, b :: bs =>
      (if (modified P).forcedOut s x = true then -Real.log (1 - P.q ρ s x) else 0) +
        pathY P ρ (P.step ρ s x b) xs bs
  | _, _ => 0

lemma original_branch_eq_factor_mul_modified
    (P : Process V) (ρ : ℝ) (s : State V) (x : V) (b : Bool)
    (hgood : (modified P).forcedOut s x = true → b = false) :
    (original P).branchProb ρ s x b =
      (if (modified P).forcedOut s x = true then 1 - P.q ρ s x else 1) *
        (modified P).branchProb ρ s x b := by
  by_cases hf : (modified P).forcedOut s x = true
  · have hb : b = false := hgood hf
    subst b
    simp [Process.branchProb, original_forcedOut, hf, choiceProb]
  · cases b <;> simp [Process.branchProb, original_forcedOut, hf, choiceProb]

/-- Exact pathwise Radon--Nikodym factor for the two path masses. -/
theorem original_pathMass_eq_product_mul_modified
    (P : Process V) (ρ : ℝ) (s : State V) (order : List V) (bits : List Bool)
    (hgood : goodPath P ρ s order bits) :
    (original P).pathMass ρ s order bits =
      pathProduct P ρ s order bits * (modified P).pathMass ρ s order bits := by
  induction order generalizing s bits with
  | nil => cases bits <;> simp [Process.pathMass, pathProduct]
  | cons x xs ih =>
      cases bits with
      | nil => simp [Process.pathMass, pathProduct]
      | cons b bs =>
          have htail : goodPath P ρ (P.step ρ s x b) xs bs := hgood.2
          rw [Process.pathMass, Process.pathMass, original_step, modified_step,
            original_branch_eq_factor_mul_modified P ρ s x b hgood.1, ih _ _ htail]
          simp only [pathProduct]
          ring

lemma modified_pathMass_eq_zero_of_not_good
    (P : Process V) (ρ : ℝ) (s : State V) (order : List V) (bits : List Bool)
    (hgood : ¬ goodPath P ρ s order bits) :
    (modified P).pathMass ρ s order bits = 0 := by
  induction order generalizing s bits with
  | nil => cases bits <;> simp [goodPath] at hgood
  | cons x xs ih =>
      cases bits with
      | nil => simp [goodPath] at hgood
      | cons b bs =>
          by_cases hf : (modified P).forcedOut s x = true
          · by_cases hb : b = false
            · have htail : ¬ goodPath P ρ (P.step ρ s x b) xs bs := by
                intro ht
                exact hgood ⟨fun _ => hb, ht⟩
              rw [Process.pathMass, modified_step, ih _ _ htail, mul_zero]
            · have hbtrue : b = true := by cases b <;> simp_all
              subst b
              simp [Process.pathMass, Process.branchProb, hf, choiceProb]
          · have htail : ¬ goodPath P ρ (P.step ρ s x b) xs bs := by
              intro ht
              apply hgood
              exact ⟨fun h => (hf h).elim, ht⟩
            rw [Process.pathMass, modified_step, ih _ _ htail, mul_zero]

lemma pathProduct_eq_exp_neg
    (P : Process V) (ρ : ℝ) (s : State V) (order : List V) (bits : List Bool)
    (hq : ∀ (s : State V) x, (modified P).forcedOut s x = true →
      0 < 1 - P.q ρ s x) :
    pathProduct P ρ s order bits = Real.exp (-pathY P ρ s order bits) := by
  induction order generalizing s bits with
  | nil => cases bits <;> simp [pathProduct, pathY]
  | cons x xs ih =>
      cases bits with
      | nil => simp [pathProduct, pathY]
      | cons b bs =>
          by_cases hf : (modified P).forcedOut s x = true
          · have hpos : 0 < 1 - P.q ρ s x := hq s x hf
            simp only [pathProduct, pathY, hf, if_true]
            rw [ih _ _]
            have hlog : Real.exp (Real.log (1 - P.q ρ s x)) = 1 - P.q ρ s x :=
              Real.exp_log hpos
            calc
              (1 - P.q ρ s x) * Real.exp (-pathY P ρ (P.step ρ s x b) xs bs) =
                  Real.exp (Real.log (1 - P.q ρ s x)) *
                    Real.exp (-pathY P ρ (P.step ρ s x b) xs bs) := by rw [hlog]
              _ = Real.exp (Real.log (1 - P.q ρ s x) +
                    -pathY P ρ (P.step ρ s x b) xs bs) := by rw [Real.exp_add]
              _ = Real.exp (-(-Real.log (1 - P.q ρ s x) +
                    pathY P ρ (P.step ρ s x b) xs bs)) := by congr 1 <;> ring
          · simp [pathProduct, pathY, hf, ih]

lemma original_pathMass_eq_exp_neg_mul_modified
    (P : Process V) (ρ : ℝ) (s : State V) (order : List V) (bits : List Bool)
    (hgood : goodPath P ρ s order bits)
    (hq : ∀ (s : State V) x, (modified P).forcedOut s x = true →
      0 < 1 - P.q ρ s x) :
    (original P).pathMass ρ s order bits =
      Real.exp (-pathY P ρ s order bits) * (modified P).pathMass ρ s order bits := by
  rw [original_pathMass_eq_product_mul_modified P ρ s order bits hgood,
    pathProduct_eq_exp_neg P ρ s order bits hq]

lemma pathY_nonneg
    (P : Process V) (ρ : ℝ) (s : State V) (order : List V) (bits : List Bool)
    (hq : ∀ (s : State V) x, (modified P).forcedOut s x = true →
      0 ≤ P.q ρ s x ∧ P.q ρ s x < 1) :
    0 ≤ pathY P ρ s order bits := by
  induction order generalizing s bits with
  | nil => cases bits <;> simp [pathY]
  | cons x xs ih =>
      cases bits with
      | nil => simp [pathY]
      | cons b bs =>
          have htail := ih (P.step ρ s x b) bs
          by_cases hf : (modified P).forcedOut s x = true
          · have hqi := hq s x hf
            simp only [pathY, hf, if_true]
            have hlog : Real.log (1 - P.q ρ s x) ≤ 0 :=
              Real.log_nonpos (sub_nonneg.mpr hqi.2.le) (by linarith [hqi.1])
            linarith
          · simpa [pathY, hf] using htail


lemma pathY_nonneg_of_bounded
    (P : Process V) (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    ∀ (order : List V) (bits : List Bool) (s : State V), WeightBounded ρ s →
      0 ≤ pathY P ρ s order bits := by
  intro order
  induction order with
  | nil => intro bits s hs; cases bits <;> simp [pathY]
  | cons x xs ih =>
      intro bits s hs
      cases bits with
      | nil => simp [pathY]
      | cons b bs =>
          have hs' := P.step_weightBounded ρ s x b hs hρ₀ hρ₁
          have htail := ih bs (P.step ρ s x b) hs'
          by_cases hf : (modified P).forcedOut s x = true
          · have hq₀ : 0 ≤ P.q ρ s x := P.q_nonneg ρ s x (hs x).1 hρ₀
            have hq₁ : P.q ρ s x < 1 := P.q_lt_one ρ s x hρ₁
            simp only [pathY, hf, if_true]
            have hlog : Real.log (1 - P.q ρ s x) ≤ 0 :=
              Real.log_nonpos (sub_nonneg.mpr hq₁.le) (by linarith)
            linarith
          · simpa [pathY, hf] using htail

lemma min_min_mul_of_one_le (ρ a b : ℝ) (hρ : 0 ≤ ρ) (ha : 0 ≤ a) (hb : 1 ≤ b) :
    min ρ (min ρ a * b) = min ρ (a * b) := by
  by_cases h : ρ ≤ a
  · rw [min_eq_left h, min_eq_left (le_mul_of_one_le_right hρ hb),
      min_eq_left (h.trans (le_mul_of_one_le_right ha hb))]
  · have haρ : a ≤ ρ := le_of_not_ge h
    rw [min_eq_right haρ]

/-- On reachable states, terminal capping makes the target weight exactly
`min ρ (initial weight * exp pathY)` on good paths, and zero on bad paths. -/
theorem run_weight_target_capped
    (P : Process V) (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    ∀ (order : List V) (bits : List Bool) (s : State V), WeightBounded ρ s →
      (P.run ρ s order bits).weight P.target =
        if goodPath P ρ s order bits then
          min ρ (s.weight P.target * Real.exp (pathY P ρ s order bits)) else 0 := by
  classical
  intro order
  induction order with
  | nil =>
      intro bits s hs
      cases bits <;> simp [Process.run, goodPath, pathY, min_eq_right (hs P.target).2]
  | cons x xs ih =>
      intro bits s hs
      cases bits with
      | nil => simp [Process.run, goodPath, pathY, min_eq_right (hs P.target).2]
      | cons b bs =>
          have hs' := P.step_weightBounded ρ s x b hs hρ₀ hρ₁
          simp only [Process.run]
          rw [ih bs (P.step ρ s x b) hs']
          by_cases ha : P.activates s x P.target = true
          · have hq₁ : P.q ρ s x < 1 := P.q_lt_one ρ s x hρ₁
            have hpos : 0 < 1 - P.q ρ s x := sub_pos.mpr hq₁
            cases b with
            | false =>
                have hstep : (P.step ρ s x false).weight P.target =
                    min ρ (s.weight P.target / (1 - P.q ρ s x)) := by
                  simp [Process.step, ha]
                by_cases ht : goodPath P ρ (P.step ρ s x false) xs bs
                · have htailY := pathY_nonneg_of_bounded P ρ hρ₀ hρ₁ xs bs
                      (P.step ρ s x false) hs'
                  have hB : 1 ≤ Real.exp (pathY P ρ (P.step ρ s x false) xs bs) :=
                    Real.one_le_exp htailY
                  have hexp : Real.exp (-Real.log (1 - P.q ρ s x)) =
                      (1 - P.q ρ s x)⁻¹ := by
                    rw [Real.exp_neg, Real.exp_log hpos]
                  simp only [goodPath, modified_forcedOut_eq_activates, ha,
                    true_implies, pathY, ht, hstep, true_and, and_true, ite_true]
                  rw [Real.exp_add, hexp]
                  have harith : s.weight P.target *
                      ((1 - P.q ρ s x)⁻¹ * Real.exp (pathY P ρ (P.step ρ s x false) xs bs)) =
                      (s.weight P.target / (1 - P.q ρ s x)) *
                        Real.exp (pathY P ρ (P.step ρ s x false) xs bs) := by
                    field_simp
                    <;> ring
                  rw [harith, min_min_mul_of_one_le ρ
                    (s.weight P.target / (1 - P.q ρ s x))
                    (Real.exp (pathY P ρ (P.step ρ s x false) xs bs)) hρ₀
                    (div_nonneg (hs P.target).1 hpos.le) hB]
                · simp [goodPath, modified_forcedOut_eq_activates, ha, pathY, ht, hstep]
            | true =>
                have hstep : (P.step ρ s x true).weight P.target = 0 := by
                  simp [Process.step, ha]
                by_cases ht : goodPath P ρ (P.step ρ s x true) xs bs <;>
                  simp [goodPath, modified_forcedOut_eq_activates, ha, pathY, ht,
                    hstep, hρ₀]
          · have ha' : P.activates s x P.target = false := by
              cases h : P.activates s x P.target <;> simp_all
            have hstep : (P.step ρ s x b).weight P.target = s.weight P.target := by
              simp [Process.step, ha']
            by_cases ht : goodPath P ρ (P.step ρ s x b) xs bs <;>
              simp [goodPath, modified_forcedOut_eq_activates, ha, pathY, ht, hstep]

/-- The exact pathwise identity for selection of the target at the next step. -/
theorem original_pathSelection_eq_modified
    (P : Process V) (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (order : List V) (bits : List Bool) (s : State V) (hs : WeightBounded ρ s) :
    (original P).pathMass ρ s order bits * min ((P.run ρ s order bits).weight P.target) ρ =
      (modified P).pathMass ρ s order bits *
        (Real.exp (-pathY P ρ s order bits) *
          min ρ (s.weight P.target * Real.exp (pathY P ρ s order bits))) := by
  have hq : ∀ (st : State V) x, (modified P).forcedOut st x = true →
      0 < 1 - P.q ρ st x := by
    intro st x hf
    exact sub_pos.mpr (P.q_lt_one ρ st x hρ₁)
  by_cases hg : goodPath P ρ s order bits
  · have hmass := original_pathMass_eq_exp_neg_mul_modified P ρ s order bits hg hq
    rw [run_weight_target_capped P ρ hρ₀ hρ₁ order bits s hs, if_pos hg]
    calc
      (original P).pathMass ρ s order bits *
          min (min ρ (s.weight P.target * Real.exp (pathY P ρ s order bits))) ρ =
          (original P).pathMass ρ s order bits *
            min ρ (s.weight P.target * Real.exp (pathY P ρ s order bits)) := by
              rw [min_eq_left (min_le_left _ _)]
      _ = (Real.exp (-pathY P ρ s order bits) * (modified P).pathMass ρ s order bits) *
            min ρ (s.weight P.target * Real.exp (pathY P ρ s order bits)) := by rw [hmass]
      _ = _ := by ring
  · rw [modified_pathMass_eq_zero_of_not_good P ρ s order bits hg,
      run_weight_target_capped P ρ hρ₀ hρ₁ order bits s hs, if_neg hg]
    simp [min_eq_left hρ₀]

end
end PaperB.L20.S2
