import L20Defs

/-!
# S1_law

Proof of `S1_law` from the fixed `Skeleton.lean` definitions:
`law` is a probability distribution supported on independent sets, and the
modifier `md = false` process does not depend on the target.
-/

open Finset
open scoped BigOperators
open PaperB.LemmaT

noncomputable section
namespace PaperB.L20

variable {n : ℕ}

/-! ## Elementary expectation helpers -/

lemma S1_expectation_nonneg (P : Process (Fin n)) (ρ : ℝ) (f : State (Fin n) → ℝ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∀ (order : List (Fin n)) (s : State (Fin n)),
      WeightBounded ρ s → (∀ t, WeightBounded ρ t → 0 ≤ f t) →
      0 ≤ P.expectation ρ f order s := by
  intro order
  induction order with
  | nil => intro s hs hf; exact hf s hs
  | cons x xs ih =>
      intro s hs hf
      have hbf := P.branchProb_nonneg ρ s x false hs hρ0 hρ1
      have hbt := P.branchProb_nonneg ρ s x true hs hρ0 hρ1
      simp only [Process.expectation]
      exact add_nonneg
        (mul_nonneg hbf (ih _ (P.step_weightBounded ρ s x false hs hρ0 hρ1) hf))
        (mul_nonneg hbt (ih _ (P.step_weightBounded ρ s x true hs hρ0 hρ1) hf))

lemma S1_expectation_mono (P : Process (Fin n)) (ρ : ℝ) (f g : State (Fin n) → ℝ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∀ (order : List (Fin n)) (s : State (Fin n)),
      WeightBounded ρ s → (∀ t, WeightBounded ρ t → f t ≤ g t) →
      P.expectation ρ f order s ≤ P.expectation ρ g order s := by
  intro order
  induction order with
  | nil => intro s hs hfg; exact hfg s hs
  | cons x xs ih =>
      intro s hs hfg
      have hbf := P.branchProb_nonneg ρ s x false hs hρ0 hρ1
      have hbt := P.branchProb_nonneg ρ s x true hs hρ0 hρ1
      simp only [Process.expectation]
      exact add_le_add
        (mul_le_mul_of_nonneg_left
          (ih _ (P.step_weightBounded ρ s x false hs hρ0 hρ1) hfg) hbf)
        (mul_le_mul_of_nonneg_left
          (ih _ (P.step_weightBounded ρ s x true hs hρ0 hρ1) hfg) hbt)

lemma S1_expectation_sum (P : Process (Fin n)) (ρ : ℝ) {ι : Type*}
    (t : Finset ι) (f : ι → State (Fin n) → ℝ) :
    ∀ (order : List (Fin n)) (s : State (Fin n)),
      P.expectation ρ (fun s => ∑ i ∈ t, f i s) order s =
        ∑ i ∈ t, P.expectation ρ (f i) order s := by
  intro order
  induction order with
  | nil => intro s; rfl
  | cons x xs ih =>
      intro s
      simp only [Process.expectation, ih]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]

lemma S1_expectation_const (P : Process (Fin n)) (ρ : ℝ) (c : ℝ) :
    ∀ (order : List (Fin n)) (s : State (Fin n)),
      P.expectation ρ (fun _ => c) order s = c := by
  intro order
  induction order with
  | nil => intro s; rfl
  | cons x xs ih =>
      intro s
      simp only [Process.expectation, ih]
      rw [← add_mul, P.branchProb_false_add_true, one_mul]

lemma S1_step_weight_eq_zero (P : Process (Fin n)) (ρ : ℝ) (s : State (Fin n))
    (x w : Fin n) (b : Bool) (hρ0 : 0 ≤ ρ) (hw : s.weight w = 0) :
    (P.step ρ s x b).weight w = 0 := by
  by_cases hact : P.activates s x w = true
  · cases b with
    | false =>
        have hstep : (P.step ρ s x false).weight w =
            min ρ (s.weight w / (1 - P.q ρ s x)) := by
          simp [Process.step, hact]
        rw [hstep, hw, zero_div, min_eq_right hρ0]
    | true => simp [Process.step, hact]
  · have hact' : P.activates s x w = false := by
      cases h : P.activates s x w <;> simp_all
    simp [Process.step, hact', hw]

lemma S1_branchProb_true_eq_zero_of_weight_zero (P : Process (Fin n)) (ρ : ℝ)
    (s : State (Fin n)) (x : Fin n) (hρ0 : 0 ≤ ρ) (hx0 : s.weight x = 0) :
    P.branchProb ρ s x true = 0 := by
  have hq : P.q ρ s x = 0 := by
    simp [Process.q, hx0, min_eq_left hρ0]
  cases hf : P.forcedOut s x <;> simp [Process.branchProb, choiceProb, hf, hq]

/-! ## Order facts -/

lemma S1_fullOrder_nodup (σ : Equiv.Perm (Fin n)) : (fullOrder σ).Nodup := by
  unfold fullOrder
  exact (List.nodup_finRange n).map σ.symm.injective

lemma S1_fullOrder_pairwise (σ : Equiv.Perm (Fin n)) :
    (fullOrder σ).Pairwise (fun a b => σ a < σ b) := by
  unfold fullOrder
  refine List.Pairwise.map (f := σ.symm) ?_ (List.pairwise_lt_finRange n)
  intro a b h
  simpa using h

lemma S1_fullOrder_mem (σ : Equiv.Perm (Fin n)) (w : Fin n) : w ∈ fullOrder σ := by
  unfold fullOrder
  rw [List.mem_map]
  exact ⟨σ w, List.mem_finRange (σ w), by simp⟩

/-! ## The reachable-state invariant for independence -/

structure S1Inv (E : Finset (Finset (Fin n))) (σ : Equiv.Perm (Fin n))
    (ys : List (Fin n)) (s : State (Fin n)) : Prop where
  chosen_mem_pre : ∀ z ∈ s.chosen, z ∉ ys
  zero_of_ready : ∀ e ∈ E, ∀ w ∈ e, (∀ u ∈ e, σ u ≤ σ w) → w ∈ ys →
      e.erase w ⊆ s.chosen → s.weight w = 0
  no_edge : ∀ e ∈ E, ¬ e ⊆ s.chosen

lemma S1_inv_initial (E : Finset (Finset (Fin n))) (σ : Equiv.Perm (Fin n)) (α : ℝ)
    (r : ℕ) (hr : 2 ≤ r) (huniform : ∀ e ∈ E, e.card = r + 1) :
    S1Inv E σ (fullOrder σ) (initial α) := by
  refine ⟨?_, ?_, ?_⟩
  · intro z hz; simp [initial] at hz
  · intro e he w hw hmax hwys hsub
    have hsub' : e.erase w = ∅ :=
      Finset.subset_empty.mp (by simpa [initial] using hsub)
    have hwcard : (e.erase w).card = r := by
      rw [Finset.card_erase_of_mem hw, huniform e he]
      omega
    rw [hsub'] at hwcard
    simp at hwcard
    omega
  · intro e he hsub
    have hsub' : e = ∅ := Finset.subset_empty.mp (by simpa [initial] using hsub)
    have hcard := huniform e he
    rw [hsub'] at hcard
    simp at hcard

lemma S1_chosen_lt_head (σ : Equiv.Perm (Fin n)) {pre : List (Fin n)} {x : Fin n}
    {xs : List (Fin n)} (hpre : pre ++ x :: xs = fullOrder σ)
    {s : State (Fin n)} (hA : ∀ z ∈ s.chosen, z ∉ x :: xs)
    {z : Fin n} (hz : z ∈ s.chosen) : σ z < σ x := by
  have hpair : (pre ++ x :: xs).Pairwise (fun a b => σ a < σ b) := by
    rw [hpre]; exact S1_fullOrder_pairwise σ
  have hzpre : z ∈ pre := by
    have hzall : z ∈ pre ++ x :: xs := by
      rw [hpre]; exact S1_fullOrder_mem σ z
    rcases List.mem_append.mp hzall with h | h
    · exact h
    · exact (hA z hz h).elim
  exact List.Pairwise.rel_of_mem_append (R := fun a b => σ a < σ b)
    (l₁ := pre) (l₂ := x :: xs) (x := z) (y := x) hpair hzpre List.mem_cons_self

lemma S1_activates_of_cond {V : Type*} [DecidableEq V] (P : Process V)
    (s : State V) (x w : V)
    (h : P.rank x < P.rank w ∧ ∃ S ∈ P.blocks w, x ∈ S ∧
      (∀ y ∈ S, P.rank y ≤ P.rank x) ∧ S.erase x ⊆ s.chosen) :
    P.activates s x w = true := by
  unfold Process.activates
  exact decide_eq_true h

lemma S1_activates_of_ready (E : Finset (Finset (Fin n))) (σ : Equiv.Perm (Fin n))
    (v : Fin n) (s : State (Fin n)) (x w : Fin n) (e : Finset (Fin n))
    (he : e ∈ E) (hxe : x ∈ e) (hwe : w ∈ e) (hxw : x ≠ w)
    (hmax : ∀ u ∈ e, σ u ≤ σ w)
    (hchosen_lt : ∀ z ∈ s.chosen, σ z < σ x)
    (hready : e.erase w ⊆ insert x s.chosen) :
    (proc E σ v false).activates s x w = true := by
  apply S1_activates_of_cond (proc E σ v false) s x w
  have hlt : σ x < σ w := by
    refine lt_of_le_of_ne (hmax x hxe) ?_
    intro h
    exact hxw (σ.injective h)
  refine ⟨?_, ?_⟩
  · show (σ x : ℕ) < (σ w : ℕ)
    exact Fin.lt_def.mp hlt
  · refine ⟨e.erase w, ?_, ?_, ?_, ?_⟩
    · show e.erase w ∈ blocks E σ w
      unfold blocks
      rw [Finset.mem_image]
      exact ⟨e, Finset.mem_filter.mpr ⟨he, hwe, hmax⟩, rfl⟩
    · exact Finset.mem_erase.mpr ⟨hxw, hxe⟩
    · intro y hy
      rw [Finset.mem_erase] at hy
      obtain ⟨hyw, hye⟩ := hy
      by_cases hyx : y = x
      · subst y
        show (σ x : ℕ) ≤ (σ x : ℕ)
        exact le_rfl
      · have hychosen : y ∈ s.chosen := by
          have hyins := hready (Finset.mem_erase.mpr ⟨hyw, hye⟩)
          rw [Finset.mem_insert] at hyins
          rcases hyins with h | h
          · exact (hyx h).elim
          · exact h
        have hylt : σ y < σ x := hchosen_lt y hychosen
        exact le_of_lt (Fin.lt_def.mp hylt)
    · intro y hy
      rw [Finset.mem_erase] at hy
      obtain ⟨hyx, hyw⟩ := hy
      have hyins := hready hyw
      rw [Finset.mem_insert] at hyins
      rcases hyins with h | h
      · exact (hyx h).elim
      · exact h

/-! ## One-step preservation of the invariant -/

lemma S1_inv_step_false (E : Finset (Finset (Fin n))) (σ : Equiv.Perm (Fin n))
    (v : Fin n) (ρ : ℝ) (hρ0 : 0 ≤ ρ)
    {x : Fin n} {xs : List (Fin n)} {s : State (Fin n)}
    (h : S1Inv E σ (x :: xs) s) :
    S1Inv E σ xs ((proc E σ v false).step ρ s x false) := by
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    have hzold : z ∈ s.chosen := by simpa [Process.step] using hz
    intro hzxs
    exact h.chosen_mem_pre z hzold (List.mem_cons_of_mem x hzxs)
  · intro e he w hw hmax hwxs hsub
    have hsub' : e.erase w ⊆ s.chosen := by simpa [Process.step] using hsub
    have hwys : w ∈ x :: xs := List.mem_cons_of_mem x hwxs
    have hw0 := h.zero_of_ready e he w hw hmax hwys hsub'
    exact S1_step_weight_eq_zero (proc E σ v false) ρ s x w false hρ0 hw0
  · intro e he hsub
    have hsub' : e ⊆ s.chosen := by simpa [Process.step] using hsub
    exact h.no_edge e he hsub'

lemma S1_inv_step_true (E : Finset (Finset (Fin n))) (σ : Equiv.Perm (Fin n))
    (v : Fin n) (ρ : ℝ) (hρ0 : 0 ≤ ρ)
    {pre : List (Fin n)} {x : Fin n} {xs : List (Fin n)} {s : State (Fin n)}
    (hpre : pre ++ x :: xs = fullOrder σ)
    (h : S1Inv E σ (x :: xs) s)
    (hno : ∀ e ∈ E, ¬ e ⊆ ((proc E σ v false).step ρ s x true).chosen) :
    S1Inv E σ xs ((proc E σ v false).step ρ s x true) := by
  have hnd_xs : (x :: xs).Nodup :=
    List.Nodup.sublist (List.sublist_append_right pre (x :: xs))
      (by rw [hpre]; exact S1_fullOrder_nodup σ)
  have hxnotxs : x ∉ xs := (List.nodup_cons.mp hnd_xs).1
  have hchosen_lt : ∀ z ∈ s.chosen, σ z < σ x := by
    intro z hz
    exact S1_chosen_lt_head σ hpre h.chosen_mem_pre hz
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    have hz' : z = x ∨ z ∈ s.chosen := by simpa [Process.step] using hz
    rcases hz' with rfl | hzold
    · exact hxnotxs
    · intro hzxs
      exact h.chosen_mem_pre z hzold (List.mem_cons_of_mem x hzxs)
  · intro e he w hw hmax hwxs hsub
    have hsub_ins : e.erase w ⊆ insert x s.chosen := by
      simpa [Process.step] using hsub
    by_cases hxwe : x ∈ e
    · have hxw : x ≠ w := by
        intro hxw
        subst hxw
        exact hxnotxs hwxs
      have hact : (proc E σ v false).activates s x w = true :=
        S1_activates_of_ready E σ v s x w e he hxwe hw hxw hmax hchosen_lt hsub_ins
      simp [Process.step, hact]
    · have hsub_old : e.erase w ⊆ s.chosen := by
        intro z hz
        have hzins := hsub_ins hz
        rw [Finset.mem_insert] at hzins
        rcases hzins with hzx | hzs
        · subst hzx
          exact (hxwe (Finset.mem_of_mem_erase hz)).elim
        · exact hzs
      have hw0 := h.zero_of_ready e he w hw hmax
        (List.mem_cons_of_mem x hwxs) hsub_old
      exact S1_step_weight_eq_zero (proc E σ v false) ρ s x w true hρ0 hw0
  · exact hno

lemma S1_branchProb_true_eq_zero_of_bad (E : Finset (Finset (Fin n)))
    (σ : Equiv.Perm (Fin n)) (v : Fin n) (ρ : ℝ) (hρ0 : 0 ≤ ρ)
    {pre : List (Fin n)} {x : Fin n} {xs : List (Fin n)} {s : State (Fin n)}
    (hpre : pre ++ x :: xs = fullOrder σ)
    (h : S1Inv E σ (x :: xs) s)
    (hbad : ∃ e ∈ E, e ⊆ ((proc E σ v false).step ρ s x true).chosen) :
    (proc E σ v false).branchProb ρ s x true = 0 := by
  obtain ⟨e, he, hsub⟩ := hbad
  have hsub_ins : e ⊆ insert x s.chosen := by simpa [Process.step] using hsub
  have hxe : x ∈ e := by
    by_contra hxnot
    exact h.no_edge e he fun z hz => by
      have hzins := hsub_ins hz
      rw [Finset.mem_insert] at hzins
      rcases hzins with hzx | hzs
      · exact (hxnot (hzx ▸ hz)).elim
      · exact hzs
  have hsub_erase : e.erase x ⊆ s.chosen := by
    intro z hz
    rw [Finset.mem_erase] at hz
    obtain ⟨hzx, hze⟩ := hz
    have hzins := hsub_ins hze
    rw [Finset.mem_insert] at hzins
    rcases hzins with h | h
    · exact (hzx h).elim
    · exact h
  have hmax : ∀ u ∈ e, σ u ≤ σ x := by
    intro u hu
    by_cases hux : u = x
    · subst hux; exact le_rfl
    · have hu' : u ∈ e.erase x := Finset.mem_erase.mpr ⟨hux, hu⟩
      exact le_of_lt (S1_chosen_lt_head σ hpre h.chosen_mem_pre (hsub_erase hu'))
  have hwx0 := h.zero_of_ready e he x hxe hmax (List.mem_cons_self ..) hsub_erase
  exact S1_branchProb_true_eq_zero_of_weight_zero (proc E σ v false) ρ s x hρ0 hwx0

/-! ## The bad-event expectation vanishes -/

lemma S1_bad_expectation_zero (E : Finset (Finset (Fin n))) (σ : Equiv.Perm (Fin n))
    (v : Fin n) (r : ℕ) (hr : 2 ≤ r) (huniform : ∀ e ∈ E, e.card = r + 1)
    (α ρ : ℝ) (hα : 0 < α) (hαρ : α ≤ ρ) (hρ : ρ < 1) :
    (proc E σ v false).expectation ρ
      (fun t => if ∃ e ∈ E, e ⊆ t.chosen then (1:ℝ) else 0)
      (fullOrder σ) (initial α) = 0 := by
  have hρ0 : 0 ≤ ρ := le_trans hα.le hαρ
  let P := proc E σ v false
  let g : State (Fin n) → ℝ := fun t => if ∃ e ∈ E, e ⊆ t.chosen then (1:ℝ) else 0
  have hmain : ∀ (pre ys : List (Fin n)), pre ++ ys = fullOrder σ →
      ∀ s : State (Fin n), S1Inv E σ ys s →
        P.expectation ρ g ys s = 0 := by
    intro pre ys
    induction ys generalizing pre with
    | nil =>
        intro hpre s hs
        simp only [Process.expectation]
        have hno : ¬ ∃ e ∈ E, e ⊆ s.chosen := by
          rintro ⟨e, he, hsub⟩
          exact hs.no_edge e he hsub
        simp [g, hno]
    | cons x xs ih =>
        intro hpre s hs
        simp only [Process.expectation]
        have hpre' : (pre ++ [x]) ++ xs = fullOrder σ := by
          simpa [List.append_assoc] using hpre
        have hinv_f : S1Inv E σ xs (P.step ρ s x false) :=
          S1_inv_step_false E σ v ρ hρ0 hs
        have hfalse_zero : P.expectation ρ g xs (P.step ρ s x false) = 0 :=
          ih (pre ++ [x]) hpre' (P.step ρ s x false) hinv_f
        rw [hfalse_zero]
        by_cases hno : ∀ e ∈ E, ¬ e ⊆ (P.step ρ s x true).chosen
        · have hinv_t : S1Inv E σ xs (P.step ρ s x true) :=
            S1_inv_step_true E σ v ρ hρ0 hpre hs hno
          have htrue_zero : P.expectation ρ g xs (P.step ρ s x true) = 0 :=
            ih (pre ++ [x]) hpre' (P.step ρ s x true) hinv_t
          rw [htrue_zero]
          ring
        · have hbad : ∃ e ∈ E, e ⊆ (P.step ρ s x true).chosen := by
            by_contra h
            exact hno fun e he hsub => h ⟨e, he, hsub⟩
          have hprob0 : P.branchProb ρ s x true = 0 :=
            S1_branchProb_true_eq_zero_of_bad E σ v ρ hρ0 hpre hs hbad
          rw [hprob0]
          ring
  have hinit : S1Inv E σ (fullOrder σ) (initial α) :=
    S1_inv_initial E σ α r hr huniform
  simpa [P, g] using hmain [] (fullOrder σ) (by simp) (initial α) hinit

/-! ## Distribution laws for `law` -/

lemma S1_law_nonneg (E : Finset (Finset (Fin n))) (σ : Equiv.Perm (Fin n))
    (α ρ : ℝ) (hα : 0 < α) (hαρ : α ≤ ρ) (hρ : ρ < 1)
    (v : Fin n) (I : Finset (Fin n)) :
    0 ≤ law E σ α ρ v I := by
  unfold law
  have hρ0 : 0 ≤ ρ := le_trans hα.le hαρ
  exact S1_expectation_nonneg (proc E σ v false) ρ
    (fun s => if s.chosen = I then (1:ℝ) else 0) hρ0 hρ
    (fullOrder σ) (initial α) (initial_weightBounded hα.le hαρ)
    (fun t _ => by split_ifs <;> norm_num)

lemma S1_law_sum_one (E : Finset (Finset (Fin n))) (σ : Equiv.Perm (Fin n))
    (α ρ : ℝ) (hα : 0 < α) (hαρ : α ≤ ρ) (hρ : ρ < 1) (v : Fin n) :
    (∑ I : Finset (Fin n), law E σ α ρ v I) = 1 := by
  unfold law
  set P := proc E σ v false with hP
  rw [← S1_expectation_sum P ρ (Finset.univ : Finset (Finset (Fin n)))
        (fun I s => if s.chosen = I then (1:ℝ) else 0) (fullOrder σ) (initial α)]
  have hcollapse : (fun s : State (Fin n) =>
      ∑ I : Finset (Fin n), (if s.chosen = I then (1:ℝ) else 0)) = fun _ => 1 := by
    funext s
    rw [Finset.sum_ite_eq]
    simp
  rw [hcollapse]
  exact S1_expectation_const P ρ 1 (fullOrder σ) (initial α)

/-! ## Target independence for the unmodified process -/

lemma S1_proc_false_forcedOut (E : Finset (Finset (Fin n))) (σ : Equiv.Perm (Fin n))
    (v : Fin n) (s : State (Fin n)) (x : Fin n) :
    (proc E σ v false).forcedOut s x = false := by
  simp [Process.forcedOut, proc]

lemma S1_proc_false_step (E : Finset (Finset (Fin n))) (σ : Equiv.Perm (Fin n))
    (v v' : Fin n) (ρ : ℝ) (s : State (Fin n)) (x : Fin n) (b : Bool) :
    (proc E σ v false).step ρ s x b = (proc E σ v' false).step ρ s x b := by
  unfold Process.step Process.q
  rfl

lemma S1_proc_false_branchProb (E : Finset (Finset (Fin n))) (σ : Equiv.Perm (Fin n))
    (v v' : Fin n) (ρ : ℝ) (s : State (Fin n)) (x : Fin n) (b : Bool) :
    (proc E σ v false).branchProb ρ s x b =
      (proc E σ v' false).branchProb ρ s x b := by
  simp [Process.branchProb, choiceProb, S1_proc_false_forcedOut E σ v s x,
    S1_proc_false_forcedOut E σ v' s x, Process.q]

lemma S1_expectation_target_independent (E : Finset (Finset (Fin n)))
    (σ : Equiv.Perm (Fin n)) (v v' : Fin n) (ρ : ℝ)
    (f : State (Fin n) → ℝ) :
    ∀ (order : List (Fin n)) (s : State (Fin n)),
      (proc E σ v false).expectation ρ f order s =
        (proc E σ v' false).expectation ρ f order s := by
  intro order
  induction order with
  | nil => intro s; rfl
  | cons x xs ih =>
      intro s
      simp only [Process.expectation]
      rw [S1_proc_false_branchProb E σ v v' ρ s x false,
        S1_proc_false_branchProb E σ v v' ρ s x true,
        S1_proc_false_step E σ v v' ρ s x false,
        S1_proc_false_step E σ v v' ρ s x true]
      simp only [ih]

theorem S1_law_proof (E : Finset (Finset (Fin n))) (r d : ℕ) (σ : Equiv.Perm (Fin n))
    (hr : 2 ≤ r) (hE : Ordered E r d σ) (α ρ : ℝ) (hα : 0 < α) (hαρ : α ≤ ρ)
    (hρ : ρ < 1) (v : Fin n) :
    (∀ I, 0 ≤ law E σ α ρ v I) ∧ (∑ I, law E σ α ρ v I = 1) ∧
    (∀ I, law E σ α ρ v I ≠ 0 → ∀ e ∈ E, ¬ e ⊆ I) ∧
    (∀ (v' : Fin n) (I), law E σ α ρ v' I = law E σ α ρ v I) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact S1_law_nonneg E σ α ρ hα hαρ hρ v
  · exact S1_law_sum_one E σ α ρ hα hαρ hρ v
  · intro I hne e he hsub
    have hbadzero := S1_bad_expectation_zero E σ v r hr hE.uniform α ρ hα hαρ hρ
    have hle : law E σ α ρ v I ≤
        (proc E σ v false).expectation ρ
          (fun t => if ∃ e ∈ E, e ⊆ t.chosen then (1:ℝ) else 0)
          (fullOrder σ) (initial α) := by
      unfold law
      apply S1_expectation_mono (proc E σ v false) ρ _ _
        (le_trans hα.le hαρ) hρ
      · exact initial_weightBounded hα.le hαρ
      · intro t _
        by_cases htI : t.chosen = I
        · have hbad : ∃ e ∈ E, e ⊆ t.chosen := ⟨e, he, by rw [htI]; exact hsub⟩
          rw [if_pos htI, if_pos hbad]
        · have hif : (if t.chosen = I then (1:ℝ) else 0) = 0 := by simp [htI]
          rw [hif]
          split_ifs <;> norm_num
    rw [hbadzero] at hle
    have hnn := S1_law_nonneg E σ α ρ hα hαρ hρ v I
    exact hne (le_antisymm hle hnn)
  · intro v' I
    unfold law
    exact S1_expectation_target_independent E σ v' v ρ
      (fun s => if s.chosen = I then (1:ℝ) else 0) (fullOrder σ) (initial α)

end PaperB.L20
