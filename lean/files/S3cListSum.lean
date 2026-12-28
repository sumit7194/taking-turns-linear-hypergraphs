import S3aInvariant

open Finset
open scoped BigOperators

namespace PaperB.LemmaT
noncomputable section
universe u

lemma S3c_sum_range_getElem {V : Type u} (l : List V) (f : V → ℝ) :
    (∑ i ∈ range l.length, (l[i]?).elim 0 f) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      rw [List.length_cons, Finset.sum_range_succ']
      simp [List.getElem?_cons_succ, List.getElem?_cons_zero, ih, add_comm]

lemma S3c_sum_range_getElem_of_nodup {V : Type u} [DecidableEq V]
    (l : List V) (f : V → ℝ) (hl : l.Nodup) :
    (∑ i ∈ range l.length, (l[i]?).elim 0 f) = ∑ x ∈ l.toFinset, f x := by
  rw [S3c_sum_range_getElem]
  exact (List.sum_toFinset f hl).symm

end
end PaperB.LemmaT
