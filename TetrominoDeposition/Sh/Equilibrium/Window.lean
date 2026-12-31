/-
Le Chen. T:sh-order, Q2 (E2 of P:sh-equilibrium). The window bound along the anchor evolution.
Port of Speed/WindowPath at move reward one. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Equilibrium.Launch
public import TetrominoDeposition.Sh.PathTarget
public import TetrominoDeposition.Speed.WindowPath

@[expose] public section
noncomputable section

set_option autoImplicit false

open Function Set Filter
open scoped Topology

namespace TetrominoDeposition.Sh.Equilibrium

open Graphical Cell Speed

variable {n : Counts}

lemma reads_one : Reads (step 1) := by
  intro g j hj h k eq
  exact reads_real g j hj _ _ fun c hc => by rw [eq c hc]

/-- The anchors from time zero. -/
abbrev flowOf (n : Counts) (h : Profile ℝ) : Time → Profile ℝ := run 1 n full 0 h

lemma step_full (h : Profile ℝ) :
    step 1 (cell true) 0 h = max (h 0 + 1) (max (h (-1) + 1) (h 1 + 1)) := by
  obtain ⟨hf, hr, hw⟩ := cell_data true
  obtain ⟨⟨c, hc, he⟩, hm⟩ := real_row (show (0:ℤ) ∈ footprint (cell true) by simp [hf])
    (fun c => h c + if c = 0 then 0 else 1)
  have val (d : ℤ) (hd : d ∈ readers (cell true)) :
      h d + (if d = 0 then (0:ℝ) else 1) + (weight (cell true) 0 d : ℝ) = h d + 1 := by
    rw [hw d hd]; split_ifs <;> simp
  have bound (d : ℤ) (hd : d ∈ readers (cell true)) : h d + 1 ≤ step 1 (cell true) 0 h := by
    have := hm (mem_image_of_mem _ hd)
    simp only [val d hd] at this
    exact this
  rw [hr] at hc bound
  simp only [ite_true, Finset.mem_insert, Finset.mem_singleton] at bound
  refine le_antisymm ?_ (max_le (bound 0 (by simp)) (max_le (bound (-1) (by simp))
    (bound 1 (by simp))))
  change realStep (cell true) 0 (fun c => h c + if c = 0 then 0 else 1) ≤ _
  rw [← he]
  have hc' : c ∈ readers (cell true) := by rw [hr]; exact hc
  dsimp only
  rw [val c hc']
  simp only [ite_true, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
    mem_singleton_iff] at hc
  rcases hc with rfl | rfl | rfl <;> simp

lemma flow_still (hn : good n) (h : Profile ℝ) {x : ℤ} {r t : Time} (hrt : r ≤ t)
    (hq : ∀ v ∈ Ioc r t, ¬ring n x v) : flowOf n h r x = flowOf n h t x :=
  flow_quiet reads_one hn 0 h hrt fun v hv hc => hq v hv ((cover_marks_iff full x v).1 hc)

lemma flow_left_value (hn : good n) (h : Profile ℝ) {x : ℤ} {r u : Time} (hru : r < u)
    (hq : ∀ v ∈ Ioo r u, ¬ring n x v) :
    leftLim (fun t => flowOf n h t x) u = flowOf n h r x := by
  have hne := nhdsLT_neBot_of_exists_lt ⟨r, hru⟩
  refine leftLim_eq_of_tendsto (tendsto_nhds_of_eventually_eq ?_)
  filter_upwards [Ioo_mem_nhdsLT hru] with t ht
  exact (flow_still hn h ht.1.le fun v hv => hq v ⟨hv.1, hv.2.trans_lt ht.2⟩).symm

lemma flow_tendsto_left (hn : good n) (h : Profile ℝ) (x : ℤ) {u : Time} (hu : 0 < u) :
    Tendsto (fun t => flowOf n h t x) (𝓝[<] u)
      (𝓝 (leftLim (fun t => flowOf n h t x) u)) := by
  have hne := nhdsLT_neBot_of_exists_lt ⟨0, hu⟩
  obtain ⟨y, hy⟩ := (flow_cadlag reads_one hn (marks full) 0 h x).tendsto_nhdsLT u
  change Tendsto (fun t => flowOf n h t x) (𝓝[<] u) (𝓝 y) at hy
  rw [leftLim_eq_of_tendsto hy]
  exact hy

/-- At a ring the whole profile is one launch applied to the left limits. -/
lemma flow_jump (hn : good n) (h : Profile ℝ) {a : ℤ} {u : Time} (hr : ring n a u) :
    flowOf n h u = rise a (fun c => leftLim (fun t => flowOf n h t c) u) := by
  funext x
  by_cases hx : x = a
  · subst hx
    have hsol := (flow_solution reads_one hn (marks full) 0 h).2.2.2 u hr.1 x
      (marks full (x, leftLim (n x) u)) ⟨hr, rfl⟩ 0 (by simp [marks, (cell_data _).1])
    rw [add_zero] at hsol
    refine hsol.trans ((step_full _).trans ?_)
    simp only [rise, update_self, add_zero, sub_eq_add_neg]
    rfl
  · have hnr : ¬ring n x u := fun h' => hx (ring_unique hn.1 h' hr)
    simp only [rise, update_of_ne hx]
    have hne := nhdsLT_neBot_of_exists_lt ⟨0, hr.1⟩
    symm
    refine leftLim_eq_of_tendsto (tendsto_nhds_of_eventually_eq ?_)
    filter_upwards [quiet_left hn.1 (marks full) x u, self_mem_nhdsWithin] with r hq hru
    refine flow_still hn h (le_of_lt hru) fun v hv => ?_
    rcases lt_or_eq_of_le hv.2 with hvu | rfl
    · exact fun hrv => hq v ⟨hv.1, hvu⟩ ((cover_marks_iff full x v).2 hrv)
    · exact hnr

/-- The window bound along the flow. M bounds the two outside bonds on [s,t]. -/
theorem window_path (hn : good n) (h h' : Profile ℝ) (L : ℕ) {s t : Time}
    (hst : s ≤ t) (M : ℝ)
    (hM : ∀ r ∈ Icc s t, bondDiff (flowOf n h r) (flowOf n h' r) (-(L:ℤ)-1) ≤ M ∧
      bondDiff (flowOf n h r) (flowOf n h' r) L ≤ M) :
    windowSum L (flowOf n h t) (flowOf n h' t) ≤
      windowSum L (flowOf n h s) (flowOf n h' s) +
        M * ((ringTimes hn.1 (-(L:ℤ)) s t).card + (ringTimes hn.1 L s t).card) := by
  classical
  set F := flowOf n h
  set F' := flowOf n h'
  let W := Finset.Icc (-(L:ℤ)) L
  let T := W.biUnion fun a => ringTimes hn.1 a s t
  let c : Time → ℝ := fun u =>
    (if ring n (-(L:ℤ)) u then M else 0) + (if ring n L u then M else 0)
  have hT : ∀ {u}, u ∈ T ↔ ∃ a ∈ W, s < u ∧ u ≤ t ∧ ring n a u := by
    intro u; simp [T, mem_ringTimes]
  -- a ring at a window site inside (r, r'] ⊆ (s, t] is a point of T
  have hfree : ∀ {x r r'}, x ∈ W → s ≤ r → r' ≤ t → (∀ u ∈ T, ¬(r < u ∧ u ≤ r')) →
      ∀ v ∈ Ioc r r', ¬ring n x v := fun hx hsr hrt hn' v hv hrv =>
    hn' v (hT.2 ⟨_, hx, lt_of_le_of_lt hsr hv.1, hv.2.trans hrt, hrv⟩) hv
  have hW : ∀ {i : ℤ}, i ∈ Finset.Ico (-(L:ℤ)) L → i ∈ W ∧ i+1 ∈ W := by
    intro i hi; simp only [Finset.mem_Ico] at hi; simp only [W, Finset.mem_Icc]; omega
  have key := jump_sum (fun r => windowSum L (F r) (F' r)) c s T t hst
    (fun u hu => by obtain ⟨_, _, h1, h2, _⟩ := hT.1 hu; exact ⟨h1, h2⟩)
    (fun r r' hsr hrr hrt hn' => by
      unfold windowSum
      refine Finset.sum_congr rfl fun i hi => ?_
      obtain ⟨h0, h1⟩ := hW hi
      have e1 : ∀ x ∈ W, F r x = F r' x := fun x hx =>
        flow_still hn h hrr (hfree hx hsr hrt hn')
      have e2 : ∀ x ∈ W, F' r x = F' r' x := fun x hx =>
        flow_still hn h' hrr (hfree hx hsr hrt hn')
      unfold bondDiff
      rw [e1 i h0, e1 (i+1) h1, e2 i h0, e2 (i+1) h1])
    (fun u hu r hsr hru hn' => by
      obtain ⟨a, haW, hsu, hut, hra⟩ := hT.1 hu
      have hu0 : 0 < u := hra.1
      let f : Profile ℝ := fun x => leftLim (fun t => F t x) u
      let g : Profile ℝ := fun x => leftLim (fun t => F' t x) u
      have hFu : F u = rise a f := flow_jump hn h hra
      have hF'u : F' u = rise a g := flow_jump hn h' hra
      have hl := window_launch f g a L
      -- window values of the left limits are the values at r
      have hopen : ∀ x ∈ W, ∀ v ∈ Ioo r u, ¬ring n x v := fun x hx v hv hrv =>
        hn' v (hT.2 ⟨x, hx, lt_of_le_of_lt hsr hv.1, (hv.2.trans_le hut).le, hrv⟩) hv
      have hwin : windowSum L f g = windowSum L (F r) (F' r) := by
        unfold windowSum
        refine Finset.sum_congr rfl fun i hi => ?_
        obtain ⟨h0, h1⟩ := hW hi
        have l1 : ∀ x ∈ W, f x = F r x := fun x hx => flow_left_value hn h hru (hopen x hx)
        have l2 : ∀ x ∈ W, g x = F' r x := fun x hx => flow_left_value hn h' hru (hopen x hx)
        unfold bondDiff
        rw [l1 i h0, l1 (i+1) h1, l2 i h0, l2 (i+1) h1]
      -- an outside bond of the left limits is at most M
      have hbd : ∀ i : ℤ, (∀ r' ∈ Icc s t, bondDiff (F r') (F' r') i ≤ M) →
          bondDiff f g i ≤ M := by
        intro i hi
        have hne := nhdsLT_neBot_of_exists_lt ⟨r, hru⟩
        have ht : Tendsto (fun t => bondDiff (F t) (F' t) i) (𝓝[<] u) (𝓝 (bondDiff f g i)) := by
          unfold bondDiff
          exact (((flow_tendsto_left hn h (i+1) hu0).sub (flow_tendsto_left hn h' (i+1) hu0)).sub
            ((flow_tendsto_left hn h i hu0).sub (flow_tendsto_left hn h' i hu0))).abs
        refine le_of_tendsto ht ?_
        filter_upwards [Ioo_mem_nhdsLT hru] with t' ht'
        exact hi t' ⟨hsr.trans ht'.1.le, (ht'.2.trans_le hut).le⟩
      change windowSum L (F u) (F' u) ≤ windowSum L (F r) (F' r) + c u
      rw [hFu, hF'u, ← hwin]
      refine hl.trans ?_
      simp only [c, add_assoc]
      refine add_le_add le_rfl (add_le_add ?_ ?_)
      · split_ifs with h1 h2 h2
        · exact hbd _ fun r' hr' => (hM r' hr').1
        · exact absurd (h1 ▸ hra) h2
        · exact absurd (ring_unique hn.1 hra h2) h1
        · exact le_rfl
      · split_ifs with h1 h2 h2
        · exact hbd _ fun r' hr' => (hM r' hr').2
        · exact absurd (h1 ▸ hra) h2
        · exact absurd (ring_unique hn.1 hra h2) h1
        · exact le_rfl)
  refine key.trans (le_of_eq ?_)
  congr 1
  have hcount : ∀ a ∈ W, ∑ u ∈ T, (if ring n a u then M else 0) =
      M * (ringTimes hn.1 a s t).card := by
    intro a ha
    have hf : T.filter (fun u => ring n a u) = ringTimes hn.1 a s t := by
      ext u
      simp only [Finset.mem_filter, hT, mem_ringTimes]
      constructor
      · rintro ⟨⟨_, _, h1, h2, _⟩, h3⟩; exact ⟨h1, h2, h3⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨⟨a, ha, h1, h2, h3⟩, h3⟩
    rw [← Finset.sum_filter, hf, Finset.sum_const, nsmul_eq_mul, mul_comm]
  simp only [c, Finset.sum_add_distrib]
  rw [hcount _ (by simp [W]), hcount _ (by simp [W])]
  ring

end TetrominoDeposition.Sh.Equilibrium
