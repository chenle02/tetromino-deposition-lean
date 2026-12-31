/-
Le Chen. P:sh-chord. Mean centring and the large-scale comparison case. Book, Chapters 14
and 20.
-/
module

public import TetrominoDeposition.Sh.Centring.Comparison
public import TetrominoDeposition.Sh.Chord.MedianIteration.IterationTarget
public import TetrominoDeposition.Sh.Track.Width
public import TetrominoDeposition.Cell.RangeOrder
public import TetrominoDeposition.Cell.RestrictedSquare
public import TetrominoDeposition.Cell.MeanTailMoment
public import TetrominoDeposition.Cell.MeanTailLarge

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Link.Centring

open Graphical Cell Cell.Chord

universe w

/-- If the height exceeds the threshold of the iteration, a single
physical-time comparison supplies the full tail estimate. -/
lemma large_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} {m A S q t δ J C c x : ℝ} (hC : 0 < C) (hc : 0 < c) (ha : 1 ≤ A)
    (hq : 0 < q) (ht : 1 ≤ t) (hj : 4 ≤ J) (hJ : 2*(C+q) ≤ c*J)
    (hcut : J*A^2 ≤ t^δ) (hs : t^((1:ℝ)/2+δ) ≤ S)
    (h : ∀ r : ℝ, 0 ≤ r → P.real {ω | r ≤ |X ω-m|} ≤
      C * Real.exp (-(c*min (r^2/(1+t)) r))) (hx : 0 < x) :
    P.real {ω | x < |X ω-m|} ≤ (S/A^2/x)^q := by
  have hp := zero_lt_one.trans_le ht
  have ha' := zero_lt_one.trans_le ha
  have hd : 0 < J := by linarith only [hj]
  have hl : J*Real.sqrt t ≤ S/A^2 := by
    apply (le_div_iff₀ (by positivity : 0 < A^2)).mpr
    rw [Real.rpow_add hp, ← Real.sqrt_eq_rpow] at hs
    exact (show _ ≤ Real.sqrt t * t^δ by
      linarith only [mul_le_mul_of_nonneg_left hcut (Real.sqrt_nonneg t)]).trans hs
  have hr : 1 ≤ Real.sqrt t := by simpa using Real.sqrt_le_sqrt ht
  refine (Envelope.comparisonPower hC hc hq hp.le le_rfl ht hr (Real.sq_sqrt hp.le).ge
    hj hJ (sub_nonneg.mpr (le_refl m)) ?_ h hx).trans ?_
  · rw [sub_self,mul_zero]
    positivity
  · exact Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right hl hx.le) hq.le

/-- A4c is used only at the smaller scales. The constants and both cutoffs
are chosen before the marked model, K and ζ. -/
theorem mean (iteration : MarkStripIteration.{w}) : MarkMeanTail.{w} := by
  intro μ _ hμ m₀ a κ c ha hc hκ
  obtain ⟨_,C,d,_,hC,hd,test⟩ := comparison.{w} hμ (U:=|m₀|+a) (by positivity)
  refine ⟨10,by norm_num,?_⟩
  have high : ∀ᶠ H : ℕ in atTop, 2040000 ≤ (H:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [high,iteration μ hμ m₀ a κ c ha hc hκ] with H hH med
  intro A q
  have hp : 0 < (H:ℝ) := by linarith only [hH]
  have hδ : 0 < 1/(H:ℝ)^4 := by positivity
  let R := max 4 (2*(C+q)/d)
  have hr₀ : 4 ≤ R := le_max_left _ _
  have hr₁ : 2*(C+q) ≤ d*R := by
    rw [mul_comm d]
    exact (div_le_iff₀ hd).mp (le_max_right _ _)
  filter_upwards [med,eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop hδ).eventually_ge_atTop (R*A^2)] with X hX ht hcut
  intro T hT Ω _ P _ N J hm g hmargin K ζ hk hz hz' h hu u hw S F m
  subst X
  have ho := range_order hH hk hz hz'
  have hv : ConvexOn ℝ univ g := Track.convex (speed_convex hm .output) m₀
  have hf := test Ω P N J hm (m₀+u)
    ((abs_add_le _ _).trans (add_le_add_right hw.le _)) 0 T
  have hi : Integrable F P := hf.1
  have hb := Slope.envelope_controlled ho.valid hv hw ht
  obtain ⟨hs,hr⟩ := Slope.scale_solution ho.valid hv hw ht (le_refl 1)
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
  · let z := (T:ℝ)*g u
    obtain ⟨b,hb'⟩ := (envelopeForJar.{w}.1 h ho.valid g hv a u T q ha hw ht
      (by linarith only [hq]) Ω P (fun ω => F ω-z) (hi.aemeasurable.sub aemeasurable_const)
      (hu.2 T ht u hw 0)).1
    have hmed : isMedian P F (b+z) := by
      simpa only [Pi.sub_apply,sub_neg_eq_add,sub_add_cancel] using shift_median hb' (-z)
    exact ⟨_,hX T rfl Ω P N J hm hmargin K ζ hk hz hz' hu u hw hsize _ hmed⟩
  · have hq' : 0 < q := by linarith only [hq]
    refine ⟨m,fun _ hx => MeanTail.large hb hε hs' hr.symm ho.big hq' ?_ hx⟩
    exact fun _ hy => large_tail hC hd ho.big hq' ht hr₀ hr₁ hcut
      (le_of_not_ge hsize) hf.2.2.2 hy

end TetrominoDeposition.Sh.Link.Centring
