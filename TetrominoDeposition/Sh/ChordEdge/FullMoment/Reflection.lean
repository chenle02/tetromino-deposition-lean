/-
Le Chen. P:sh-chord B5. Reflect the entire marked jar to handle the opposite extreme. Book,
Chapter 20.
-/
module

public import TetrominoDeposition.Sh.ChordEdge.FullMoment.Uniform
public import TetrominoDeposition.Sh.Mirror.Scores
public import TetrominoDeposition.Sh.Mirror.Clock

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.ChordEdge.FullMoment

open Graphical Cell

lemma reflect_support {g g' : ℝ → ℝ} (hg : ∀ u, g' u = g (-u))
    (hs : IsChordSlope g (-1) ∧ ∃ p > -1, IsChordSlope g p) : supports g' := by
  obtain ⟨h,p,hp,hp'⟩ := hs
  have he {a : ℝ} (ha : IsChordSlope g a) : IsChordSlope g' (-a) := by
    intro u
    rw [hg,hg,neg_zero,neg_mul,← mul_neg]
    exact ha (-u)
  exact ⟨by simpa using he h,-p,by linarith,he hp'⟩

/-- D. A fixed realization of the reflected law can be compared to any input realization. The two
constants precede both support tests. -/
theorem extreme.{w} : ChordExtreme.{w} := by
  intro μ _ hμ
  let ν := μ.map Mirror.mark
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_of_countable Mirror.mark).aemeasurable).mpr inferInstance
  have he : chordClock ν = chordClock μ := (Mirror.clockReflection.{w}.2 μ).1
  have hν : 0 < chordClock ν := hμ.trans_eq he.symm
  obtain ⟨C,hC,hu⟩ := uniform_right.{w} μ hμ
  obtain ⟨D,hD,hv⟩ := uniform_right.{w} ν hν
  obtain ⟨S,_,Q,_,U,V,hm⟩ := inputs_exist.{w} ν
  refine ⟨max C D,lt_of_lt_of_le hC (le_max_left _ _),?_⟩
  intro Ω _ P _ N B hc
  dsimp only
  intro hs s h1 y
  have hp : 0 ≤ s^(1/16:ℝ) := Real.rpow_nonneg (zero_le_one.trans h1) _
  rcases hs with hr | hl
  · have h := hu Ω P N B hc hr s h1 y
    exact ⟨h.1,h.2.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hp))⟩
  have hf := Mirror.scoresFromReflection.{w} Mirror.clockReflection μ Ω P N B hc S Q U V hm
  have hg (u : ℝ) : chordSpeed ν Q U V u = chordSpeed μ P N B (-u) := by
    rw [chordSpeed,chordSpeed,he,(hf u).1]
  have hz : IdentDistrib (chordScore ν U V s 0 (-y)) (chordScore μ N B s 0 y) Q P := by
    have ht : chordTime ν s = chordTime μ s := by rw [chordTime,chordTime,he]
    unfold chordScore
    rw [ht]
    simpa only [neg_neg,neg_zero] using (hf 0).2 (chordTime μ s) (-y)
  have hg0 : chordSpeed μ P N B 0 = chordSpeed ν Q U V 0 := by rw [hg,neg_zero]
  exact transfer hg0 hz.symm (hv S Q U V hm (reflect_support hg hl) s h1 (-y))
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hp)

end TetrominoDeposition.Sh.ChordEdge.FullMoment
