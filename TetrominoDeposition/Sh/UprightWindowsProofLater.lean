/-
Le Chen. T:sh-order, I12e. All winning sites are quiet on one interval just below the
cut. Adapted from Exchange.WindowsMeeting. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightWindowsProofWin

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Classical

namespace TetrominoDeposition.Sh.Upright.Windows

open Shells
open Exchange (System sixOptions)

open Graphical (Time ring)
open Exchange.Windows (before_iff after_before instant_layer quiet_steps)

universe u

variable {s : System}

/-- Just after the inserted launch the winning sites are the best ends. -/
lemma win_back (paths : UprightPaths.{u}) (hs : Admissible s) (l : ℤ) (J : Bool) :
    ∃ r0 : Time, r0 < s.rest.toNNReal ∧
    ∀ v : Time, r0 < v → v < s.rest.toNNReal → ∀ w,
      (w ∈ sites s J (inserted s l) v ↔
        w - s.cut.2 ∈ back (arr s J) (cont s) l) := by
  obtain ⟨h1,h2,h3⟩ := clock_facts hs
  set r := s.rest.toNNReal
  have hR : (insert 0 (⋃ x ∈ back (arr s J) (cont s) l,
      {v : Time | v ≤ r ∧ ring s.counts (x+s.cut.2) v})).Finite :=
    ((back_finite hs l J).biUnion fun x _ => (hs.good.1 (x+s.cut.2)).2.2.2.1 r).insert 0
  obtain ⟨r0,hr0,hmax⟩ := exists_max_image _ id hR ⟨0,mem_insert _ _⟩
  refine ⟨r0,?_,fun v hv hv' w => ?_⟩
  · rcases hr0 with rfl | hr0
    · exact h1
    · obtain ⟨x,-,hx⟩ := mem_iUnion₂.mp hr0
      exact lt_of_le_of_ne hx.1 fun e => h3 _ (e ▸ hx.2)
  have key (g : History) (hg : Wins s l J g) : g.site (before (-(v:ℝ))) - s.cut.2 = far s g := by
    obtain ⟨ρ,ht⟩ := wins_top paths hs hg
    obtain ⟨k,k1,-,-⟩ := hg
    have l1 : before (-(s.hor.toNNReal:ℝ)) ≤ Shells.after (-(r:ℝ)) :=
      (before_iff.mpr (neg_le_neg (NNReal.coe_le_coe.mpr h2))).trans instant_layer.le
    have l2 : Shells.after (-(r:ℝ)) ≤ before (-(v:ℝ)) :=
      after_before.mpr (neg_lt_neg (NNReal.coe_lt_coe.mpr hv'))
    have l3 : before (-(v:ℝ)) ≤ before 0 := before_iff.mpr (neg_nonpos.mpr v.coe_nonneg)
    obtain ⟨c1,c2⟩ := (CuttingPlanarity.cutting _).1 g none k1.1 _ _ (.inr (.inl rfl)) (.inl rfl)
      ⟨by rw [k1.2.1]; exact l1,l2,k1.2.2 ▸ l3⟩
    have hst : (g.restrict (Shells.after (-(r:ℝ))) (before (-(v:ℝ)))).steps = [] := by
      refine quiet_steps c1 fun t e y1 y2 y3 => ?_
      have z1 : -(r:ℝ) < t := by
        rcases lt_or_ge (-(r:ℝ)) t with z | z
        · exact z
        · exact absurd (y1.trans (before_iff.mpr z)) instant_layer.not_ge
      have z2 : t < -(v:ℝ) := after_before.mp y2
      have z0 : t ≤ 0 := z2.le.trans (neg_nonpos.mpr v.coe_nonneg)
      have y4 := (insert_off hs.good h1 h3 z0 z1.ne').mp y3
      obtain ⟨u,rfl⟩ : ∃ u : Time, t = -(u:ℝ) :=
        ⟨(-t).toNNReal,by rw [Real.coe_toNNReal _ (neg_nonneg.mpr z0)]; ring⟩
      have y5 := ((launch_clock hs.good e).mp y4).1
      have hu1 : v < u := NNReal.coe_lt_coe.mp (neg_lt_neg_iff.mp z2)
      have hu2 : u < r := NNReal.coe_lt_coe.mp (neg_lt_neg_iff.mp z1)
      have hm : u ∈ (insert 0 (⋃ x ∈ back (arr s J) (cont s) l,
          {v : Time | v ≤ r ∧ ring s.counts (x+s.cut.2) v}) : Set Time) := by
        refine .inr (mem_iUnion₂.mpr ⟨far s g,⟨_,_,ht⟩,hu2.le,?_⟩)
        have : far s g + s.cut.2 = g.site (Shells.after (-(r:ℝ))) := by unfold far Anchor.post; ring
        rw [this]
        exact y5
      exact (hv.trans hu1).not_ge (hmax u hm)
    have := c2 (before (-(v:ℝ))) ⟨l2,le_rfl⟩
    have e2 := (empty_history hst).1
    rw [← this]
    exact congrArg (· - s.cut.2) e2
  rw [win_mem paths hs (hv'.le.trans h2)]
  unfold Anchor.pre
  constructor
  · rintro ⟨g,hg,rfl⟩
    obtain ⟨ρ,h⟩ := wins_top paths hs hg
    rw [key g hg]
    exact ⟨_,_,h⟩
  · rintro ⟨i,ρ,h⟩
    obtain ⟨g,hg,-,h5⟩ := top_wins paths hs h
    exact ⟨g,hg,by have := key g hg; omega⟩

end TetrominoDeposition.Sh.Upright.Windows
