import L20Defs
import S3aInvariant

/-!
# Proof of S3a

This file proves the path bound with the full untreated suffix
`past.drop i ++ future` in every external charge.  Dropping `future` there
would change the decorated products and would not support the later split at
`before σ v`.
-/

open Finset
open scoped BigOperators
open PaperB.LemmaT

noncomputable section
namespace PaperB.L20

variable {n : ℕ}

lemma S3a_mem_fullOrder (σ : Equiv.Perm (Fin n)) (w : Fin n) :
    w ∈ fullOrder σ := by
  simp only [fullOrder, List.mem_map, List.mem_finRange, true_and]
  exact ⟨σ w, σ.symm_apply_apply w⟩

lemma S3a_mem_before (σ : Equiv.Perm (Fin n)) (v w : Fin n) :
    w ∈ before σ v ↔ (σ w : ℕ) < (σ v : ℕ) := by
  simp [before, S3a_mem_fullOrder]

lemma S3a_before_nodup (σ : Equiv.Perm (Fin n)) (v : Fin n) :
    (before σ v).Nodup := by
  apply List.Nodup.filter
  exact (List.nodup_finRange n).map σ.symm.injective

lemma S3a_before_pairwise (σ : Equiv.Perm (Fin n)) (v : Fin n) :
    (before σ v).Pairwise (fun x y => (σ x : ℕ) < (σ y : ℕ)) := by
  simpa [before, fullOrder] using
    (permOrder_filter_pairwise σ (fun u => decide ((σ u : ℕ) < (σ v : ℕ))))

/-- Corrected exact S3a statement, including `++ future` in every charge. -/
lemma S3a_path_proof (E : Finset (Finset (Fin n))) (σ : Equiv.Perm (Fin n))
    (v : Fin n) (md : Bool) (α ρ : ℝ) (hα : 0 < α) (hαρ : α ≤ ρ) (hρ : ρ < 1)
    (N : ℕ) (W K : Finset (Fin n)) (past future : List (Fin n))
    (hpast : past ++ future = before σ v) (hN : W.card = N)
    (hKW : K ⊆ W) (hW : ∀ w ∈ W, (σ w : ℕ) < (σ v : ℕ)) :
    (1 - ρ) ^ (N ^ 2) *
        (proc E σ v md).expectation ρ (trackedProduct W K future) past (initial α) ≤
      α ^ N + ∑ i ∈ range past.length,
        (proc E σ v md).expectation ρ
          (fun s => stepU (proc E σ v md) ρ W K N (past.drop i ++ future) 0 s)
          (past.take i) (initial α) := by
  classical
  have hρ₀ : 0 ≤ ρ := hα.le.trans hαρ
  have hnodup : (past ++ future).Nodup := by
    rw [hpast]
    exact S3a_before_nodup σ v
  have hsorted : past.Pairwise (fun x y => (proc E σ v md).rank x < (proc E σ v md).rank y) := by
    have hb : (past ++ future).Pairwise (fun x y => (σ x : ℕ) < (σ y : ℕ)) := by
      rw [hpast]
      exact S3a_before_pairwise σ v
    exact (List.pairwise_append.mp hb).1
  have hWmem : ∀ w ∈ W, w ∈ past ++ future := by
    intro w hw
    rw [hpast, S3a_mem_before]
    exact hW w hw
  have hinv : S3aInv (proc E σ v md) ρ W future past 0 (initial α) :=
    S3aInv_initial (proc E σ v md) ρ α W past future hρ₀ hα.le hαρ
      hnodup hsorted hWmem
  have hpath := path_le_S3a (proc E σ v md) ρ W K N hN hρ₀ hρ future
    past 0 (initial α) hinv
  have hZpast : trackedProduct W K (past ++ future) (initial α) = α ^ N := by
    rw [trackedProduct]
    calc
      (∏ u ∈ W, trackedFactor K (past ++ future) (initial α) u) = ∏ _u ∈ W, α := by
        apply Finset.prod_congr rfl
        intro u hu
        simp [trackedFactor, hWmem u hu, initial]
      _ = α ^ W.card := by simp
      _ = α ^ N := by rw [hN]
  simpa [hZpast] using hpath

#print axioms S3a_path_proof

end PaperB.L20
