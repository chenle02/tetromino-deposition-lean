/-
Le Chen. The cost at a fixed count against the cost of the clock word. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.CountRange.Tails
public import TetrominoDeposition.Ring.CountRange.Cost
public import TetrominoDeposition.Ring.CountRange.Count
public import TetrominoDeposition.Ring.ConditionalArray.Scores
public import TetrominoDeposition.Ring.PoissonEstimates.Target
public import TetrominoDeposition.Ring.UnitSpeed
public import TetrominoDeposition.Cell.OneCellLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Ring.CountRange

open Graphical Passages

attribute [local instance] Lift.wordSpace Lift.wordSingleton

universe u

variable {L : ℕ} [NeZero L]

lemma pre_meas (j : ℕ) : Measurable (fun z : ℕ → Letter L => pre z j) := by
  induction j with
  | zero =>
    simp only [pre, List.range_zero, List.map_nil]
    exact measurable_const
  | succ k ih =>
    have he : (fun z : ℕ → Letter L => pre z (k+1)) = fun z => pre z k ++ [z k] := by
      funext z
      simp [pre, List.range_succ]
    rw [he]
    exact (measurable_of_countable (fun p : List (Letter L) × Letter L => p.1 ++ [p.2])).comp
      (ih.prodMk (measurable_pi_apply k))

omit [NeZero L] in
lemma list_meas (F : List (Letter L) → ℝ) : Measurable F := measurable_from_top

/-- A statistic of the first j letters, read along the whole stream. -/
lemma along_meas (F : List (Letter L) → ℝ) :
    Measurable (fun z : ℕ → Letter L => fun j => F (pre z j)) :=
  measurable_pi_iff.mpr fun j => (list_meas F).comp (pre_meas j)

/-- The prefix read at an independent count. -/
lemma count_meas (F : List (Letter L) → ℝ) {S : Type*} [MeasurableSpace S]
    {Z : S → ℕ → Letter L} (hZ : Measurable Z) :
    Measurable (fun p : S × ℕ => F (pre (Z p.1) p.2)) :=
  measurable_from_prod_countable_left fun k => ((list_meas F).comp (pre_meas k)).comp hZ

/-- At a fixed count n the cost of the first n letters of an IID stream,
with any centring h, is at most 2·2^(1/q) times the cost of a clock word
whose law is that of the first Poisson(n) letters. -/
lemma cost_at_count {α : unitInterval} {S : Type u} [MeasurableSpace S] {Q : Measure S}
    [IsProbabilityMeasure Q] {Z : S → ℕ → Letter L}
    (hZ : IID Q (letterLaw L (Cell.cellLaw α)) Z)
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    {w : Ω → List (Letter L)} (n : ℕ)
    (hw : PoissonEstimates.prefixLaw α P w ((n : NNReal) / L))
    (h : ℝ) {q : ℝ} (hq : 1 ≤ q) {A : ENNReal}
    (hA : eLpNorm (fun ω => cost (w ω) h) (ENNReal.ofReal q) P ≤ A) :
    eLpNorm (fun ξ => cost (pre (Z ξ) n) h) (ENNReal.ofReal q) Q ≤ 2 * 2 ^ (1/q) * A := by
  set e := ENNReal.ofReal q
  obtain ⟨hZ', hN, hi⟩ := stream_pair hZ (n : NNReal)
  set Q' := Q.prod (poissonMeasure (n : NNReal))
  have hr : (L : NNReal) * ((n : NNReal) / L) = n := by
    have : (L : NNReal) ≠ 0 := by exact_mod_cast NeZero.ne L
    field_simp
  -- the count cost has the law of the clock word's cost
  have hlaw : eLpNorm (fun p : S × ℕ => cost (pre (Z p.1) p.2) h) e Q' ≤ A := by
    have hJ : HasLaw Prod.snd (poissonMeasure ((L : NNReal) * ((n : NNReal) / L))) Q' := by
      rw [hr]; exact hN
    have hid := hw (S × ℕ) Q' (fun p => Z p.1) hZ' Prod.snd measurable_snd hi hJ
    have := (hid.comp (list_meas (fun l => cost l h))).eLpNorm_eq e
    exact (le_of_eq this).trans hA
  -- tails of the excess (upper) and of the deficit (lower) along the stream
  have hie : IndepFun Prod.snd (fun p : S × ℕ => fun j => excess (pre (Z p.1) j) h) Q' :=
    hi.comp measurable_id (along_meas fun l => excess l h)
  have hid : IndepFun Prod.snd (fun p : S × ℕ => fun j => -deficit (pre (Z p.1) j) h) Q' :=
    hi.comp measurable_id (along_meas fun l => -deficit l h)
  have me : Measurable fun p : S × ℕ => excess (pre (Z p.1) n) h :=
    ((list_meas (fun l => excess l h)).comp (pre_meas n)).comp (hZ.1.comp measurable_fst)
  have md : Measurable fun p : S × ℕ => deficit (pre (Z p.1) n) h :=
    ((list_meas (fun l => deficit l h)).comp (pre_meas n)).comp (hZ.1.comp measurable_fst)
  have e1 : eLpNorm (fun p : S × ℕ => excess (pre (Z p.1) n) h) e Q' ≤
      2 ^ (1/q) * A := by
    refine (eLpNorm_le_of_tails (ae_of_all _ fun _ => excess_nonneg _ _) me.aestronglyMeasurable
      (ae_of_all _ fun _ => excess_nonneg _ _)
      (count_meas (fun l => excess l h) hZ.1).aestronglyMeasurable hq fun t _ =>
        (tails_le hN hie (ae_of_all _ fun p => excess_mono (Z p.1) h) t).1).trans ?_
    gcongr
    refine (eLpNorm_mono (count_meas (fun l => excess l h) hZ.1).aestronglyMeasurable
      fun p => ?_).trans hlaw
    rw [Real.norm_of_nonneg (excess_nonneg _ _), Real.norm_of_nonneg (cost_nonneg _ _)]
    exact le_add_of_nonneg_right (deficit_nonneg _ _)
  have e2 : eLpNorm (fun p : S × ℕ => deficit (pre (Z p.1) n) h) e Q' ≤
      2 ^ (1/q) * A := by
    refine (eLpNorm_le_of_tails (ae_of_all _ fun _ => deficit_nonneg _ _) md.aestronglyMeasurable
      (ae_of_all _ fun _ => deficit_nonneg _ _)
      (count_meas (fun l => deficit l h) hZ.1).aestronglyMeasurable hq fun t _ => ?_).trans ?_
    · have := (tails_le hN hid (ae_of_all _ fun p => (deficit_anti (Z p.1) h).neg) (-t)).2
      simpa only [neg_lt_neg_iff] using this
    · gcongr
      refine (eLpNorm_mono (count_meas (fun l => deficit l h) hZ.1).aestronglyMeasurable
        fun p => ?_).trans hlaw
      rw [Real.norm_of_nonneg (deficit_nonneg _ _), Real.norm_of_nonneg (cost_nonneg _ _)]
      exact le_add_of_nonneg_left (excess_nonneg _ _)
  -- back to Q, then add the two parts
  have hfst : MeasurePreserving (Prod.fst : S × ℕ → S) Q' Q := measurePreserving_fst
  have back : ∀ F : List (Letter L) → ℝ,
      eLpNorm (fun ξ => F (pre (Z ξ) n)) e Q =
        eLpNorm (fun p : S × ℕ => F (pre (Z p.1) n)) e Q' := fun F =>
    (eLpNorm_comp_measurePreserving
      (((list_meas F).comp (pre_meas n)).comp hZ.1).aestronglyMeasurable hfst).symm
  calc eLpNorm (fun ξ => cost (pre (Z ξ) n) h) e Q
      = eLpNorm ((fun ξ => excess (pre (Z ξ) n) h) + fun ξ => deficit (pre (Z ξ) n) h) e Q := rfl
    _ ≤ eLpNorm (fun ξ => excess (pre (Z ξ) n) h) e Q +
          eLpNorm (fun ξ => deficit (pre (Z ξ) n) h) e Q :=
        eLpNorm_add_le (by simpa [e] using hq)
    _ ≤ 2 ^ (1/q) * A + 2 ^ (1/q) * A := by
        rw [back (fun l => excess l h), back (fun l => deficit l h)]
        exact add_le_add e1 e2
    _ = 2 * 2 ^ (1/q) * A := by ring

end TetrominoDeposition.Ring.CountRange
