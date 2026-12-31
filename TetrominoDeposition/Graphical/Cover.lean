/-
Finite marked clock queries. Only the four anchors up to three columns
to the left can cover x. The most recent cover in any bounded window is
well-defined whenever the window contains a cover.
-/
module

public import TetrominoDeposition.Graphical.Marked

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Filter Set
open scoped NNReal Topology

namespace TetrominoDeposition.Graphical

variable {n : Counts} {b : Marks} {a x : ℤ} {g : Mark} {t u : Time} {w : Set Time}

lemma footprint_range : ∀ g : Mark, ∀ j ∈ footprint g, j ∈ Finset.Icc (0 : ℤ) 3 := by
  decide

lemma cover_finite (h : regular n) (b : Marks) (x : ℤ) (t : Time) :
    {v | v ≤ t ∧ cover n b x v}.Finite := by
  have hf : (⋃ j ∈ Icc (0 : ℤ) 3, {v | v ≤ t ∧ ring n (x-j) v}).Finite :=
    (finite_Icc _ _).biUnion fun j _ => (h (x-j)).2.2.2.1 t
  refine hf.subset ?_
  rintro v ⟨hvt, a, g, ha, hj⟩
  have hj' := Finset.mem_Icc.mp (footprint_range g _ hj)
  exact mem_biUnion (show x-a ∈ Icc (0 : ℤ) 3 from hj')
    ⟨hvt, by simpa using ha.1⟩

/-- There is a nonempty left interval with no covers strictly before t
when t is positive. No restriction is placed on a cover at t itself. -/
lemma quiet_left (h : regular n) (b : Marks) (x : ℤ) (t : Time) :
    ∀ᶠ r in 𝓝[<] t, ∀ u ∈ Ioo r t, ¬cover n b x u := by
  have aux : ∀ᶠ r in 𝓝[<] t, ∀ u ∈ {u | u ≤ t ∧ cover n b x u}, u < t → u < r := by
    refine (cover_finite h b x t).eventually_all.mpr fun u _ => ?_
    by_cases hu : u < t
    · exact ((lt_mem_nhds hu).filter_mono nhdsWithin_le_nhds).mono fun _ h' _ => h'
    · exact Eventually.of_forall fun _ hu' => (hu hu').elim
  filter_upwards [aux] with r hr
  exact fun u hu hc => hu.1.not_ge (hr u ⟨hu.2.le, hc⟩ hu.2).le

lemma quiet_right (h : regular n) (b : Marks) (x : ℤ) (t : Time) :
    ∀ᶠ r in 𝓝[>] t, ∀ u ∈ Ioc t r, ¬cover n b x u := by
  obtain ⟨t', ht'⟩ := exists_gt t
  have aux : ∀ᶠ r in 𝓝[>] t, ∀ u ∈ {u | u ≤ t' ∧ cover n b x u}, t < u → r < u := by
    refine (cover_finite h b x t').eventually_all.mpr fun u _ => ?_
    by_cases hu : t < u
    · exact ((gt_mem_nhds hu).filter_mono nhdsWithin_le_nhds).mono fun _ h' _ => h'
    · exact Eventually.of_forall fun _ hu' => (hu hu').elim
  filter_upwards [aux, (gt_mem_nhds ht').filter_mono nhdsWithin_le_nhds] with r hr hrt
  exact fun u hu hc => (hr u ⟨hu.2.trans hrt.le, hc⟩ hu.1).not_ge hu.2

structure Last (n : Counts) (b : Marks) (x : ℤ) (w : Set Time)
    (u : Time) (a : ℤ) (g : Mark) : Prop where
  mem : u ∈ w
  fire : fires n b a u g
  hit : x-a ∈ footprint g
  maximal : ∀ v ∈ w, cover n b x v → v ≤ u

lemma Last.covers (l : Last n b x w u a g) : cover n b x u :=
  ⟨a, g, l.fire, l.hit⟩

lemma Last.unique (h : regular n) (l : Last n b x w u a g) {u' a' g'}
    (l' : Last n b x w u' a' g') : u' = u ∧ a' = a ∧ g' = g := by
  have e := (l.maximal _ l'.mem l'.covers).antisymm (l'.maximal _ l.mem l.covers)
  subst u'
  exact ⟨rfl, same_launch h l.fire l'.fire⟩

lemma last_or_none (h : regular n) (b : Marks) (x : ℤ) (hw : ∀ v ∈ w, v ≤ t) :
    (∀ v ∈ w, ¬cover n b x v) ∨ ∃ u a g, Last n b x w u a g := by
  classical
  let S := {v | v ∈ w ∧ cover n b x v}
  have hf : S.Finite := (cover_finite h b x t).subset (fun v hv => ⟨hw _ hv.1, hv.2⟩)
  by_cases hs : hf.toFinset.Nonempty
  · right
    obtain ⟨u, hu, hmax⟩ := Finset.exists_max_image _ id hs
    obtain ⟨hu', a, g, ha, hj⟩ := hf.mem_toFinset.mp hu
    exact ⟨u, a, g, hu', ha, hj, fun v hv hc => hmax v (hf.mem_toFinset.mpr ⟨hv, hc⟩)⟩
  · exact .inl fun v hv hc => hs ⟨v, hf.mem_toFinset.mpr ⟨hv, hc⟩⟩

end TetrominoDeposition.Graphical
