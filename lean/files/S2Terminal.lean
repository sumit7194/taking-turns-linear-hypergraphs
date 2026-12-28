import S2Path
import Mathlib.Data.List.Basic
import Mathlib.Data.Finset.Max

/-! Terminal block charges agree with pathwise activation costs. -/

open Finset
open scoped BigOperators

namespace PaperB.L20.S2

open PaperB.LemmaT

noncomputable section

universe u
variable {V : Type u} [DecidableEq V]

local instance : ∀ (p : Prop), Decidable p := Classical.propDecidable

/-- The `X`-sum, parameterized only by the numerical order. -/
def blockX (rank : V → ℕ) (ρ : ℝ) (s : State V) (S : Finset V) : ℝ :=
  ∑ z ∈ S.filter (fun z => (∀ y ∈ S, rank y ≤ rank z) ∧ S.erase z ⊆ s.chosen),
    min (s.weight z) ρ

/-- The terminal `Y`, parameterized by a block family and numerical order. -/
def terminalY (P : Process V) (ρ : ℝ) (s : State V) : ℝ :=
  ∑ S ∈ P.blocks P.target, -Real.log (1 - blockX P.rank ρ s S)

/-- Activation through one specified block. -/
def blockActive (P : Process V) (s : State V) (x : V) (S : Finset V) : Prop :=
  x ∈ S ∧ (∀ y ∈ S, P.rank y ≤ P.rank x) ∧ S.erase x ⊆ s.chosen

/-- State just before `x` on a full path. Ill-formed inputs are irrelevant. -/
def beforeState (P : Process V) (ρ : ℝ) (s : State V) (order : List V)
    (bits : List Bool) (x : V) : State V :=
  P.run ρ s (order.take (order.idxOf x)) (bits.take (order.idxOf x))

lemma run_append (P : Process V) (ρ : ℝ) (s : State V)
    (xs ys : List V) (bs cs : List Bool) (hlen : bs.length = xs.length) :
    P.run ρ s (xs ++ ys) (bs ++ cs) = P.run ρ (P.run ρ s xs bs) ys cs := by
  induction xs generalizing s bs with
  | nil =>
      cases bs with
      | nil => rfl
      | cons b bs => simp at hlen
  | cons x xs ih =>
      cases bs with
      | nil => simp at hlen
      | cons b bs =>
          simp only [List.cons_append, Process.run]
          exact ih (P.step ρ s x b) bs (by simpa using hlen)

lemma mem_chosen_run (P : Process V) (ρ : ℝ) (s : State V)
    (order : List V) (bits : List Bool) {y : V} (hy : y ∈ s.chosen) :
    y ∈ (P.run ρ s order bits).chosen := by
  induction order generalizing s bits with
  | nil => cases bits <;> simpa [Process.run] using hy
  | cons x xs ih =>
      cases bits with
      | nil => simpa [Process.run] using hy
      | cons b bs => exact ih (P.step ρ s x b) bs (mem_chosen_step P ρ s x y b hy)

lemma mem_run_chosen_of_not_mem (P : Process V) (ρ : ℝ) (s : State V)
    (order : List V) (bits : List Bool) (hlen : bits.length = order.length)
    {y : V} (hy : y ∉ order) (hmem : y ∈ (P.run ρ s order bits).chosen) :
    y ∈ s.chosen := by
  induction order generalizing s bits with
  | nil => cases bits <;> simpa [Process.run] using hmem
  | cons x xs ih =>
      cases bits with
      | nil => simp at hlen
      | cons b bs =>
          have hyx : y ≠ x := by intro h; subst y; exact hy (by simp)
          have hyxs : y ∉ xs := by intro h; exact hy (by simp [h])
          have hmem' : y ∈ (P.run ρ (P.step ρ s x b) xs bs).chosen := by
            simpa [Process.run] using hmem
          have hstep := ih (P.step ρ s x b) bs (by simpa using hlen) hyxs hmem'
          cases b <;> simp [Process.step, hyx] at hstep <;> exact hstep

@[simp] lemma step_weight_self (P : Process V) (ρ : ℝ) (s : State V) (x : V) (b : Bool) :
    (P.step ρ s x b).weight x = s.weight x := by
  have h : P.activates s x x = false := by simp [Process.activates]
  simp [Process.step, h]

lemma run_weight_of_not_lt (P : Process V) (ρ : ℝ) (s : State V)
    (order : List V) (bits : List Bool) (hlen : bits.length = order.length)
    (w : V) (hw : ∀ x ∈ order, ¬ P.rank x < P.rank w) :
    (P.run ρ s order bits).weight w = s.weight w := by
  induction order generalizing s bits with
  | nil => cases bits <;> simp [Process.run]
  | cons x xs ih =>
      cases bits with
      | nil => simp at hlen
      | cons b bs =>
          have hact : P.activates s x w = false := by
            simp [Process.activates, hw x (by simp)]
          simp only [Process.run]
          rw [ih (P.step ρ s x b) bs (by simpa using hlen)]
          · simp [Process.step, hact]
          · intro y hy
            exact hw y (by simp [hy])

lemma rank_lt_of_ne_of_le {rank : V → ℕ} (hrank : Function.Injective rank)
    {x y : V} (hxy : x ≠ y) (hle : rank x ≤ rank y) : rank x < rank y := by
  exact lt_of_le_of_ne hle (fun h => hxy (hrank h))

lemma mem_take_idxOf_of_rank_lt {rank : V → ℕ} {order : List V}
    (hsort : order.Pairwise (fun a b => rank a < rank b)) {x y : V}
    (hx : x ∈ order) (hy : y ∈ order) (hyx : rank y < rank x) :
    y ∈ order.take (order.idxOf x) := by
  have hi := List.idxOf_lt_length_of_mem hx
  have hj := List.idxOf_lt_length_of_mem hy
  have hji : order.idxOf y < order.idxOf x := by
    by_contra! h
    rcases eq_or_lt_of_le h with heq | hlt
    · have hxy : x = y := (List.idxOf_inj hx).mp heq
      subst y
      exact (lt_irrefl _ hyx).elim
    · have hrel := hsort.rel_getElem_of_lt hi hj hlt
      rw [List.getElem_idxOf hi, List.getElem_idxOf hj] at hrel
      exact (not_lt_of_ge hyx.le hrel).elim
  exact (List.mem_take_iff_idxOf_lt hy).mpr hji

lemma mem_drop_succ_idxOf {order : List V} {x y : V}
    (hx : x ∈ order) (hy : y ∈ order.drop (order.idxOf x)) (hyx : y ≠ x) :
    y ∈ order.drop (order.idxOf x + 1) := by
  have hi := List.idxOf_lt_length_of_mem hx
  rw [List.drop_eq_getElem_cons hi, List.getElem_idxOf hi] at hy
  simpa [hyx] using hy

lemma mem_take_succ_idxOf {order : List V} {x : V} (hx : x ∈ order) :
    x ∈ order.take (order.idxOf x + 1) := by
  have hi := List.idxOf_lt_length_of_mem hx
  rw [List.take_succ_eq_append_getElem hi, List.getElem_idxOf hi]
  simp

lemma rank_lt_of_mem_drop_succ_idxOf {rank : V → ℕ} {order : List V}
    (hsort : order.Pairwise (fun a b => rank a < rank b)) {x y : V}
    (hx : x ∈ order) (hy : y ∈ order.drop (order.idxOf x + 1)) : rank x < rank y := by
  exact hsort.rel_of_mem_take_of_mem_drop (mem_take_succ_idxOf hx) hy

lemma decompose_at_idxOf (order : List V) {x : V} (hx : x ∈ order) :
    order.take (order.idxOf x) ++ x :: order.drop (order.idxOf x + 1) = order := by
  have hi := List.idxOf_lt_length_of_mem hx
  calc
    order.take (order.idxOf x) ++ x :: order.drop (order.idxOf x + 1) =
        order.take (order.idxOf x) ++ order.drop (order.idxOf x) := by
      rw [List.drop_eq_getElem_cons hi, List.getElem_idxOf hi]
    _ = order := List.take_append_drop _ _

lemma decompose_bits_at_idxOf (order : List V) (bits : List Bool) {x : V}
    (hxlen : order.idxOf x < bits.length) :
    bits.take (order.idxOf x) ++ bits[order.idxOf x]'hxlen ::
      bits.drop (order.idxOf x + 1) = bits := by
  calc
    bits.take (order.idxOf x) ++ bits[order.idxOf x]'hxlen ::
        bits.drop (order.idxOf x + 1) =
      bits.take (order.idxOf x) ++ bits.drop (order.idxOf x) := by
        rw [List.drop_eq_getElem_cons hxlen]
    _ = bits := List.take_append_drop _ _

lemma run_eq_before_step_post (P : Process V) (ρ : ℝ) (s : State V)
    (order : List V) (bits : List Bool) {x : V} (hx : x ∈ order)
    (hlen : bits.length = order.length) (hxlen : order.idxOf x < bits.length) :
    P.run ρ s order bits =
      P.run ρ (P.step ρ (beforeState P ρ s order bits x) x (bits[order.idxOf x]'hxlen))
        (order.drop (order.idxOf x + 1)) (bits.drop (order.idxOf x + 1)) := by
  let i := order.idxOf x
  have hi : i < order.length := List.idxOf_lt_length_of_mem hx
  have hbit : i < bits.length := hxlen
  have htakel : (bits.take i).length = (order.take i).length := by
    simp [List.length_take]
    omega
  have hdecomp := decompose_at_idxOf order hx
  have hbits := decompose_bits_at_idxOf order bits hxlen
  change P.run ρ s order bits = P.run ρ
    (P.step ρ (P.run ρ s (order.take i) (bits.take i)) x (bits[i]'hbit)) _ _
  conv_lhs => rw [← hdecomp, ← hbits]
  rw [run_append P ρ s _ _ _ _ htakel]
  simp [Process.run, i]


lemma beforeState_cons_self (P : Process V) (ρ : ℝ) (s : State V)
    (x : V) (xs : List V) (b : Bool) (bs : List Bool) :
    beforeState P ρ s (x :: xs) (b :: bs) x = s := by
  simp [beforeState, Process.run]

lemma beforeState_cons_of_mem (P : Process V) (ρ : ℝ) (s : State V)
    (x : V) (xs : List V) (b : Bool) (bs : List Bool) (hnodup : (x :: xs).Nodup)
    {y : V} (hy : y ∈ xs) :
    beforeState P ρ s (x :: xs) (b :: bs) y =
      beforeState P ρ (P.step ρ s x b) xs bs y := by
  have hyx : y ≠ x := by
    intro h
    subst y
    exact (List.nodup_cons.mp hnodup).1 hy
  simp [beforeState, List.idxOf_cons, hyx, Ne.symm hyx, Process.run]

/-- `pathY` is the sum of the activation charges at the states before the
individual steps. -/
lemma pathY_eq_sum_steps (P : Process V) (ρ : ℝ) (s : State V)
    (order : List V) (bits : List Bool) (hlen : bits.length = order.length)
    (hnodup : order.Nodup) :
    pathY P ρ s order bits =
      ∑ x ∈ order.toFinset,
        if P.activates (beforeState P ρ s order bits x) x P.target = true then
          -Real.log (1 - P.q ρ (beforeState P ρ s order bits x) x) else 0 := by
  induction order generalizing s bits with
  | nil => cases bits <;> simp [pathY]
  | cons x xs ih =>
      cases bits with
      | nil => simp at hlen
      | cons b bs =>
          have hx : x ∉ xs.toFinset := by
            simpa using (List.nodup_cons.mp hnodup).1
          have htail := ih (P.step ρ s x b) bs (by simpa using hlen)
            (List.nodup_cons.mp hnodup).2
          simp only [pathY, modified_forcedOut_eq_activates, List.toFinset_cons,
            Finset.sum_insert hx, beforeState_cons_self]
          rw [htail]
          congr 1
          apply Finset.sum_congr rfl
          intro y hy
          rw [beforeState_cons_of_mem P ρ s x xs b bs hnodup (List.mem_toFinset.mp hy)]

/-- On a sorted nodup path, a block's terminal charge is its charge at its
unique maximum, if all its other vertices were selected there. -/
lemma blockX_terminal (P : Process V) (ρ : ℝ) (s : State V)
    (order : List V) (bits : List Bool) (hlen : bits.length = order.length)
    (hsort : order.Pairwise (fun a b => P.rank a < P.rank b)) (hnodup : order.Nodup)
    (hrank : Function.Injective P.rank) (S : Finset V) (z : V)
    (hzS : z ∈ S) (hzmax : ∀ y ∈ S, P.rank y ≤ P.rank z) (hzorder : z ∈ order)
    (hSorder : ∀ y ∈ S, y ∈ order) :
    blockX P.rank ρ (P.run ρ s order bits) S =
      if blockActive P (beforeState P ρ s order bits z) z S then
        P.q ρ (beforeState P ρ s order bits z) z else 0 := by
  classical
  have hxlen : order.idxOf z < bits.length := by
    simpa [hlen] using List.idxOf_lt_length_of_mem hzorder
  let b := bits[order.idxOf z]'hxlen
  let t := beforeState P ρ s order bits z
  let post := order.drop (order.idxOf z + 1)
  let bpost := bits.drop (order.idxOf z + 1)
  change blockX P.rank ρ (P.run ρ s order bits) S =
    if blockActive P t z S then P.q ρ t z else 0
  have hterm : P.run ρ s order bits = P.run ρ (P.step ρ t z b) post bpost := by
    simpa [t, b, post, bpost] using
      run_eq_before_step_post P ρ s order bits hzorder hlen hxlen
  have hpostlen : bpost.length = post.length := by simp [post, bpost, hlen]
  have hweight : (P.run ρ s order bits).weight z = t.weight z := by
    calc
      (P.run ρ s order bits).weight z = (P.run ρ (P.step ρ t z b) post bpost).weight z := by
        rw [hterm]
      _ = (P.step ρ t z b).weight z := by
        apply run_weight_of_not_lt P ρ _ post bpost hpostlen
        intro y hy hyrank
        have hlt : P.rank z < P.rank y := by
          exact rank_lt_of_mem_drop_succ_idxOf hsort hzorder hy
        exact (not_lt_of_ge hlt.le hyrank).elim
      _ = t.weight z := step_weight_self P ρ t z b
  have hchosen : S.erase z ⊆ (P.run ρ s order bits).chosen ↔ S.erase z ⊆ t.chosen := by
    constructor
    · intro h y hy
      have hyS : y ∈ S := mem_of_mem_erase hy
      have hyz : y ≠ z := (mem_erase.mp hy).1
      have hyorder : y ∈ order := hSorder y hyS
      have hyrank : P.rank y < P.rank z :=
        rank_lt_of_ne_of_le hrank hyz (hzmax y hyS)
      have hypre : y ∈ order.take (order.idxOf z) :=
        mem_take_idxOf_of_rank_lt hsort hzorder hyorder hyrank
      have hyPost : y ∉ post := by
        exact List.disjoint_left.mp
          (List.disjoint_take_drop hnodup (Nat.le_succ (order.idxOf z))) hypre
      have hmem : y ∈ (P.run ρ s order bits).chosen := h hy
      rw [hterm] at hmem
      have hprestep : y ∈ (P.step ρ t z b).chosen :=
        mem_run_chosen_of_not_mem P ρ (P.step ρ t z b) post bpost hpostlen hyPost hmem
      by_contra hyt
      exact (not_mem_chosen_step P ρ t z y b hyz hyt) hprestep
    · intro h y hy
      have hyt : y ∈ t.chosen := h hy
      rw [hterm]
      exact mem_chosen_run P ρ (P.step ρ t z b) post bpost
        (mem_chosen_step P ρ t z y b hyt)
  have hmax : ∀ x ∈ S, (∀ y ∈ S, P.rank y ≤ P.rank x) → x = z := by
    intro x hxS hxmax
    apply hrank
    exact le_antisymm (hzmax x hxS) (hxmax z hzS)
  by_cases ha : blockActive P t z S
  · have hpre : S.erase z ⊆ (P.run ρ s order bits).chosen := hchosen.mpr ha.2.2
    have hfilter : S.filter (fun x => (∀ y ∈ S, P.rank y ≤ P.rank x) ∧
        S.erase x ⊆ (P.run ρ s order bits).chosen) = {z} := by
      ext x
      simp only [mem_filter, mem_singleton]
      constructor
      · rintro ⟨hxS, hxmax, _⟩
        exact hmax x hxS hxmax
      · intro hx
        subst x
        exact ⟨hzS, hzmax, hpre⟩
    change (∑ x ∈ S.filter (fun x => (∀ y ∈ S, P.rank y ≤ P.rank x) ∧
      S.erase x ⊆ (P.run ρ s order bits).chosen), min ((P.run ρ s order bits).weight x) ρ) = _
    rw [hfilter, sum_singleton, hweight, if_pos ha]
    rfl
  · have hpre : ¬ S.erase z ⊆ (P.run ρ s order bits).chosen := by
      intro h
      exact ha ⟨hzS, hzmax, hchosen.mp h⟩
    have hfilter : S.filter (fun x => (∀ y ∈ S, P.rank y ≤ P.rank x) ∧
        S.erase x ⊆ (P.run ρ s order bits).chosen) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      rcases mem_filter.mp hx with ⟨hxS, hxmax, hxpre⟩
      have hxz := hmax x hxS hxmax
      subst x
      exact hpre hxpre
    simp [blockX, hfilter, ha]


/-- The log charge contributed by one block at one step. -/
def stepBlockCost (P : Process V) (ρ : ℝ) (s : State V) (x : V) (S : Finset V) : ℝ :=
  if blockActive P s x S then -Real.log (1 - P.q ρ s x) else 0

lemma log_blockX_terminal (P : Process V) (ρ : ℝ) (s : State V)
    (order : List V) (bits : List Bool) (hlen : bits.length = order.length)
    (hsort : order.Pairwise (fun a b => P.rank a < P.rank b)) (hnodup : order.Nodup)
    (hrank : Function.Injective P.rank) (S : Finset V) (z : V)
    (hzS : z ∈ S) (hzmax : ∀ y ∈ S, P.rank y ≤ P.rank z) (hzorder : z ∈ order)
    (hSorder : ∀ y ∈ S, y ∈ order) :
    -Real.log (1 - blockX P.rank ρ (P.run ρ s order bits) S) =
      ∑ x ∈ order.toFinset, stepBlockCost P ρ (beforeState P ρ s order bits x) x S := by
  classical
  have hX := blockX_terminal P ρ s order bits hlen hsort hnodup hrank S z
    hzS hzmax hzorder hSorder
  have hzfin : z ∈ order.toFinset := List.mem_toFinset.mpr hzorder
  have hsum : (∑ x ∈ order.toFinset,
      stepBlockCost P ρ (beforeState P ρ s order bits x) x S) =
      stepBlockCost P ρ (beforeState P ρ s order bits z) z S := by
    apply Finset.sum_eq_single z
    · intro x hx hxz
      have hnot : ¬ blockActive P (beforeState P ρ s order bits x) x S := by
        intro ha
        apply hxz
        apply hrank
        exact le_antisymm (hzmax x ha.1) (ha.2.1 z hzS)
      simp [stepBlockCost, hnot]
    · intro hz
      exact (hz hzfin).elim
  rw [hX, hsum]
  by_cases ha : blockActive P (beforeState P ρ s order bits z) z S <;>
    simp [stepBlockCost, ha]

lemma sum_stepBlockCost (P : Process V) (ρ : ℝ) (s : State V)
    (order : List V) (bits : List Bool) (x : V) (hx : x ∈ order)
    (horder : ∀ y ∈ order, P.rank y < P.rank P.target)
    (hdisj : ∀ S ∈ P.blocks P.target, ∀ T ∈ P.blocks P.target, S ≠ T → Disjoint S T) :
    (∑ S ∈ P.blocks P.target, stepBlockCost P ρ (beforeState P ρ s order bits x) x S) =
      if P.activates (beforeState P ρ s order bits x) x P.target = true then
        -Real.log (1 - P.q ρ (beforeState P ρ s order bits x) x) else 0 := by
  classical
  let t := beforeState P ρ s order bits x
  change (∑ S ∈ P.blocks P.target, stepBlockCost P ρ t x S) =
    if P.activates t x P.target = true then -Real.log (1 - P.q ρ t x) else 0
  by_cases hex : ∃ S ∈ P.blocks P.target, blockActive P t x S
  · obtain ⟨S, hS, haS⟩ := hex
    have hact : P.activates t x P.target = true := by
      simp only [Process.activates, decide_eq_true_eq]
      exact ⟨horder x hx, ⟨S, hS, haS.1, haS.2.1, haS.2.2⟩⟩
    have hsum : (∑ T ∈ P.blocks P.target, stepBlockCost P ρ t x T) =
        stepBlockCost P ρ t x S := by
      apply Finset.sum_eq_single S
      · intro T hT hTS
        have hnot : ¬ blockActive P t x T := by
          intro haT
          have hd := hdisj T hT S hS hTS
          exact (Finset.disjoint_left.mp hd haT.1 haS.1).elim
        simp [stepBlockCost, hnot]
      · intro h
        exact (h hS).elim
    rw [hsum]
    simp [hact, stepBlockCost, haS]
  · have hact : P.activates t x P.target = false := by
      cases h : P.activates t x P.target with
      | false => rfl
      | true =>
          have hp : P.rank x < P.rank P.target ∧
              ∃ S ∈ P.blocks P.target, x ∈ S ∧ (∀ y ∈ S, P.rank y ≤ P.rank x) ∧
                S.erase x ⊆ t.chosen := by
            simpa only [Process.activates, decide_eq_true_eq] using h
          exact (hex hp.2).elim
    have hzero : (∑ S ∈ P.blocks P.target, stepBlockCost P ρ t x S) = 0 := by
      apply Finset.sum_eq_zero
      intro S hS
      have hnot : ¬ blockActive P t x S := by
        intro ha
        exact hex ⟨S, hS, ha⟩
      simp [stepBlockCost, hnot]
    simp [hact, hzero]


/-- The terminal block-sum `Y` is exactly the pathwise activation cost. -/
theorem terminalY_eq_pathY (P : Process V) (ρ : ℝ) (s : State V)
    (order : List V) (bits : List Bool) (hlen : bits.length = order.length)
    (hsort : order.Pairwise (fun a b => P.rank a < P.rank b)) (hnodup : order.Nodup)
    (hrank : Function.Injective P.rank)
    (horder : ∀ x ∈ order, P.rank x < P.rank P.target)
    (hSorder : ∀ S ∈ P.blocks P.target, ∀ y ∈ S, y ∈ order)
    (hmax : ∀ S ∈ P.blocks P.target, ∃ z ∈ S, ∀ y ∈ S, P.rank y ≤ P.rank z)
    (hdisj : ∀ S ∈ P.blocks P.target, ∀ T ∈ P.blocks P.target, S ≠ T → Disjoint S T) :
    terminalY P ρ (P.run ρ s order bits) = pathY P ρ s order bits := by
  classical
  rw [pathY_eq_sum_steps P ρ s order bits hlen hnodup]
  unfold terminalY
  calc
    (∑ S ∈ P.blocks P.target, -Real.log (1 - blockX P.rank ρ (P.run ρ s order bits) S)) =
        ∑ S ∈ P.blocks P.target, ∑ x ∈ order.toFinset,
          stepBlockCost P ρ (beforeState P ρ s order bits x) x S := by
      apply Finset.sum_congr rfl
      intro S hS
      obtain ⟨z, hzS, hzmax⟩ := hmax S hS
      exact log_blockX_terminal P ρ s order bits hlen hsort hnodup hrank S z
        hzS hzmax (hSorder S hS z hzS) (hSorder S hS)
    _ = ∑ x ∈ order.toFinset, ∑ S ∈ P.blocks P.target,
          stepBlockCost P ρ (beforeState P ρ s order bits x) x S := Finset.sum_comm
    _ = ∑ x ∈ order.toFinset,
        if P.activates (beforeState P ρ s order bits x) x P.target = true then
          -Real.log (1 - P.q ρ (beforeState P ρ s order bits x) x) else 0 := by
      apply Finset.sum_congr rfl
      intro x hx
      exact sum_stepBlockCost P ρ s order bits x (List.mem_toFinset.mp hx) horder hdisj


/-- Expectation form of the exact change of measure, with the terminal
block-sum as the Radon--Nikodym exponent. -/
theorem original_expectation_eq_modified_terminal
    (P : Process V) (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (s : State V)
    (hs : WeightBounded ρ s) (order : List V)
    (hsort : order.Pairwise (fun a b => P.rank a < P.rank b)) (hnodup : order.Nodup)
    (hrank : Function.Injective P.rank)
    (horder : ∀ x ∈ order, P.rank x < P.rank P.target)
    (hSorder : ∀ S ∈ P.blocks P.target, ∀ y ∈ S, y ∈ order)
    (hmax : ∀ S ∈ P.blocks P.target, ∃ z ∈ S, ∀ y ∈ S, P.rank y ≤ P.rank z)
    (hdisj : ∀ S ∈ P.blocks P.target, ∀ T ∈ P.blocks P.target, S ≠ T → Disjoint S T) :
    (original P).expectation ρ (fun t => min (t.weight P.target) ρ) order s =
      (modified P).expectation ρ
        (fun t => Real.exp (-terminalY P ρ t) *
          min ρ (s.weight P.target * Real.exp (terminalY P ρ t))) order s := by
  classical
  rw [Process.expectation_eq_sum_pathMass, Process.expectation_eq_sum_pathMass]
  apply Finset.sum_congr rfl
  intro bits hb
  have hlen : bits.length = order.length := (mem_bitLists order.length bits).mp hb
  have hpath := original_pathSelection_eq_modified P ρ hρ₀ hρ₁ order bits s hs
  have hY := terminalY_eq_pathY P ρ s order bits hlen hsort hnodup hrank horder
    hSorder hmax hdisj
  rw [← hY] at hpath
  simpa only [original_run, modified_run] using hpath

end
end PaperB.L20.S2
