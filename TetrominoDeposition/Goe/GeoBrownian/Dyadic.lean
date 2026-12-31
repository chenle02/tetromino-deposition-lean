/- Le Chen. Lift the finite-dimensional identity on dyadic durations
to the product law. Pinning the second component gives stationarity. -/
module

public import TetrominoDeposition.Goe.GeoBrownian.Mean
public import TetrominoDeposition.Goe.GeoBrownian.Pair
public import TetrominoDeposition.Goe.GeoBrownian.Lift

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory
namespace TetrominoDeposition.Goe.Geo.Tilt

variable {Ω S T : Type} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace T]
  {P : Measure Ω} {Q : Measure S} {μ : Measure T}
  [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure μ]
  {w : T → Weights} {φ : ℕ → ℕ}
  {k : ℝ → Ω → ℝ → ℝ → ℝ} {B : S → ℝ → ℝ} {h : ℝ}

lemma pair_law (hw : FairWeights μ w) (hl : GeoLimit μ w φ P k)
    (hs : QuadraticStrip P k ∧ QuadraticStrip P (transposed k))
    (hd : IsDyadic h) (hh : 0 < h) (hh' : h ≤ 1) (hb : LineBrownian Q 2 B)
    (strip : LatticeStrip) (hmax : RowMaximum) :
    IdentDistrib (fun q : Ω × S => (B q.2, fullOutput (k h q.1) (B q.2)))
      (fun q : Ω × S => (fun x => reverseInput (k h q.1) (B q.2) x -
          reverseInput (k h q.1) (B q.2) 0,
        fun y => B q.2 y - reverseInput (k h q.1) (B q.2) 0)) (P.prod Q) (P.prod Q) ∧
    IdentDistrib (fun (q : Ω × S) y => forward (k h q.1) (B q.2) y -
      forward (k h q.1) (B q.2) 0) B (P.prod Q) Q := by
  have g := action_good continuumCut hs hb hh (hl.measurable _ hh) (hl.continuous _ hh) 0
  have z (s : S) : motion B 0 s = B s := by funext x; simp [motion]
  have my : Measurable (fun q : Ω × S => fullOutput (k h q.1) (B q.2)) := by
    refine Measurable.of_eval fun x => ?_
    have e := (g false x).1
    simp only [z] at e
    exact e
  have mx : Measurable (fun q : Ω × S => reverseInput (k h q.1) (B q.2)) := by
    refine Measurable.of_eval fun x => ?_
    simpa only [z, action_neg, Pi.neg_def, neg_neg] using (g true x).1.neg
  exact lift_pair (K := k h) hb my mx fun _ hj => pair_at hw hl hs hd hh hh' hb strip hmax hj

theorem drift_dyadic (hmax : RowMaximum) (strip : LatticeStrip) (hs : LimitStrip) :
    LimitDriftDyadic := by
  intro T Ω _ _ μ _ w φ P _ k hw hl h hd hh hh' S _ Q _ B hb
  exact (pair_law hw hl (hs _ _ _ _ _ _ _ hw hl) hd hh hh' hb strip hmax).2

theorem pair_dyadic (hmax : RowMaximum) (strip : LatticeStrip) (hs : LimitStrip) :
    LimitPairDyadic := by
  intro T Ω _ _ μ _ w φ P _ k hw hl S _ Q _ B hb h hd hh hh'
  exact (pair_law hw hl (hs _ _ _ _ _ _ _ hw hl) hd hh hh' hb strip hmax).1

end TetrominoDeposition.Goe.Geo.Tilt
