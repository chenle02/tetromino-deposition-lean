/- Le Chen. J of the short route. A bounded upper level set suffices to
attain the middle-site maximum. The event works for all endpoint pairs. -/
module

public import TetrominoDeposition.Goe.GeoLimitTarget
import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace TetrominoDeposition.Goe.Geo

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {k : ℝ → Ω → ℝ → ℝ → ℝ} {a b : ℝ}

namespace Join

/-- Choose a single quadratic coefficient. On a probability-one event the
intercept exists for every output, with no measurability requirement on it. -/
lemma intercepts (strip : QuadraticStrip P k) (ha : 0 < a) :
    ∃ d : ℝ, 0 < d ∧ ∀ᵐ ω ∂P, ∀ y : ℝ, ∃ A : ℝ, ∀ z : ℝ,
      k a ω z y + d * (y - z)^2 ≤ A := by
  obtain ⟨c,C,n,hc,_,bound⟩ := strip
  let r := a ^ (2/3 : ℝ)
  have hr : 0 < r := by unfold r; positivity
  refine ⟨c/a, div_pos hc ha, ?_⟩
  have cell (q : ℚ) : ∀ᵐ ω ∂P, ∃ A : ℝ, ∀ y ∈ Icc (q:ℝ) (q+r), ∀ z : ℝ,
      k a ω z y + c/a * (y-z)^2 ≤ A := by
    apply ae_iff.mpr
    have lim : Tendsto (fun t : ℝ => ENNReal.ofReal (C * Real.exp (-t))) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C)
    apply nonpos_iff_eq_zero.mp
    refine ge_of_tendsto lim ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    refine le_trans (measure_mono ?_) (bound a q t ha ht)
    intro ω bad good
    apply bad
    refine ⟨C * a ^ (1/3 : ℝ) * t ^ n, fun y hy z => ?_⟩
    rw [div_mul_eq_mul_div, mul_div_assoc]
    linarith only [(good y hy z).2]
  filter_upwards [ae_all_iff.mpr cell] with ω cells y
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (sub_lt_self y hr)
  obtain ⟨A,hA⟩ := cells q
  exact ⟨A,hA y ⟨hq'.le, by linarith⟩⟩

/-- A uniform upper bound on one summand and quadratic decay of the other
confine the upper level set at zero to a closed ball. -/
lemma peak {f : ℝ → ℝ} (cont : Continuous f) {y d A : ℝ} (hd : 0 < d)
    (cap : ∀ z, f z + d * (y-z)^2 ≤ A) :
    IsGreatest (range f) (⨆ z, f z) := by
  have bounded : Bornology.IsBounded {z | f 0 ≤ f z} := by
    refine (Metric.isBounded_iff_subset_closedBall y).mpr ⟨(A - f 0)/d + 1, ?_⟩
    intro z hz
    change f 0 ≤ f z at hz
    rw [Metric.mem_closedBall, Real.dist_eq, abs_sub_comm]
    have hs : (y-z)^2 ≤ (A - f 0)/d := by
      apply (le_div_iff₀ hd).mpr
      linarith only [cap z,hz]
    nlinarith only [hs, sq_nonneg (|y-z| - 1), sq_abs (y-z), sq_nonneg (y-z)]
  obtain ⟨z,best⟩ := cont.exists_forall_ge_of_isBounded 0 bounded
  have top : IsGreatest (range f) (f z) := by
    refine ⟨mem_range_self z, ?_⟩
    rintro _ ⟨w,rfl⟩
    exact best w
  rwa [iSup,top.csSup_eq]

theorem middle [IsProbabilityMeasure P]
    (cont : ∀ t : ℝ, 0 < t → ∀ ω, Continuous (Function.uncurry (k t ω)))
    (s : QuadraticStrip P k ∧ QuadraticStrip P (transposed k)) (ha : 0 < a) (hb : 0 < b) :
    ∀ᵐ q ∂P.prod P, ∀ x y : ℝ, IsGreatest (range fun z => k a q.1 x z + k b q.2 z y)
      (⨆ z, k a q.1 x z + k b q.2 z y) := by
  obtain ⟨d,hd,h₁⟩ := intercepts s.2 ha
  obtain ⟨e,he,h₂⟩ := intercepts s.1 hb
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h₁,
    Measure.quasiMeasurePreserving_snd.ae h₂] with q left right x y
  obtain ⟨A,hA⟩ := left x
  obtain ⟨B,hB⟩ := right y
  refine peak (y := y) (A := A+B) ?_ he ?_
  · exact ((cont a ha q.1).comp (continuous_const.prodMk continuous_id)).add
      ((cont b hb q.2).comp (continuous_id.prodMk continuous_const))
  · intro z
    have u : k a q.1 x z + d * (x-z)^2 ≤ A := hA z
    have v : k b q.2 z y + e * (y-z)^2 ≤ B := hB z
    linarith only [u,v,mul_nonneg hd.le (sq_nonneg (x-z))]

end Join

/-- All ten inputs refer to the same choice of subsequence and limit. -/
theorem geoEvolutionFromParts : GeoEvolutionFromParts := by
  intro existsLimit shift strips compose agree back drift mean pair flat T _ μ _ w hw
  obtain ⟨φ,S,m,P,p,k,L⟩ := existsLimit T μ w hw
  have s := strips T S μ w φ P k hw L
  refine ⟨φ,S,m,P,p,k,L.mono,?_,flat T S μ w φ P k hw L⟩
  exact {
    measurable := L.measurable
    continuous := L.continuous
    translation := shift T S μ w φ P k hw L
    composition := fun a b da db ha hb hab =>
      ⟨Join.middle L.continuous s ha hb, compose T S μ w φ P k hw L a b da db ha hb hab⟩
    strip := s.1
    agreement := agree T S μ w φ P k hw L
    stripReverse := s.2
    agreementReverse := back T S μ w φ P k hw L
    zeroDrift := drift T S μ w φ P k hw L
    mean := mean T S μ w φ P k hw L
    pair := pair T S μ w φ P k hw L }

end TetrominoDeposition.Goe.Geo
