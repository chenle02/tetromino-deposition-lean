/-
Le Chen. The fourth moment and the two tails about the mean. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.MeanTailMoment
public import TetrominoDeposition.Cell.MeanTailLarge
public import TetrominoDeposition.Cell.MeanTailMedian
public import TetrominoDeposition.Cell.StripIterationClosure
public import TetrominoDeposition.Cell.RangeOrder
public import TetrominoDeposition.Cell.ScaleRatiosClosure
public import TetrominoDeposition.Cell.ConcentrationClosure
public import TetrominoDeposition.Cell.MeanHinge

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

universe v

theorem meanTail : MeanTail.{v} := by
  intro α hα a c ha hc
  refine ⟨10,by norm_num,?_⟩
  have high : ∀ᶠ H : ℕ in atTop, 2040000 ≤ (H:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [high,stripIteration.{v} α hα a c ha hc] with H hH med
  intro A q
  have hp : 0 < (H:ℝ) := by linarith
  have hd : 0 < 1/(H:ℝ)^4 := by positivity
  let D := gainBound α a
  filter_upwards [med,eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop hd).eventually_ge_atTop (8*D^2*(q+1)*A^2)] with X hX ht hcut
  intro T hT Ω _ P _ N M hm g h₁ h₂ K ζ hk hz hz' h hu u hw S F m
  subst X
  have ho := range_order hH hk hz hz'
  have hv := cell_convex hm
  have he := cell_even hm
  have hi : Integrable F P := Competition.score_int hm T 0 u
  have hb := envelope_controlled ho.valid hv he hw ht
  obtain ⟨_,hs,hr,_⟩ := scaleRatios h ho.valid g hv he a u ha hw T 1 ht le_rfl
  rw [one_mul] at hr
  have hs' : 0 < S := zero_lt_one.trans_le hs
  have hε : h.ε ≤ 1/2 := by linarith only [ho.valid.room,ho.valid.hδ]
  have hq : 16 ≤ q := ho.moment
  refine ⟨hi,?_⟩
  suffices hh : ∃ b : ℝ, ∀ x : ℝ, 0 < x →
      x*(P.real {ω | x < |F ω-b|})^(1/q)/envelope h g a u T x ≤ A⁻¹ by
    obtain ⟨b,hb'⟩ := hh
    exact MeanTail.at_mean hb ho.valid.hε.le hε hs' hr.symm ho.big hq hi hb'
  by_cases hsize : S ≤ (T:ℝ)^((1:ℝ)/2+h.δ)
  · obtain ⟨b,hmed⟩ := MeanTail.choose (h:=h) (d:=(T:ℝ)*g u) (q:=q)
      ho.valid hv he hw ht (by linarith) hi (hu.2 T ht u hw 0)
    exact ⟨b,hX T rfl Ω P N M hm h₁ h₂ K ζ hk hz hz' hu u hw hsize b hmed⟩
  · have hq' : 0 < q := by linarith
    have hconc := (scoreConcentration α hα a ha.le Ω P N M hm u hw.le 0 T).2
    refine ⟨m,fun _ hx => MeanTail.large hb hε hs' hr.symm ho.big hq' ?_ hx⟩
    exact fun _ hy => MeanTail.from_concentration (gainBound_ge α ha.le) ho.big hq'
      ht hcut (le_of_not_ge hsize) hconc hy

end TetrominoDeposition.Cell
