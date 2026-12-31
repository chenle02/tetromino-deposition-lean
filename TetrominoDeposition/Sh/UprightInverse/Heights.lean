/-
Le Chen. I9c, Chapter 20. Adapted from Sh/Duration/GradientLower, Column and Heights.
There is no neighbouring-column correction for the bar.
-/
module

public import TetrominoDeposition.Sh.UprightInverse.GradientLaw
public import TetrominoDeposition.Sh.UprightInverse.DoublingTarget
public import TetrominoDeposition.Sh.UprightInverse.Shift
public import TetrominoDeposition.Cell.FixedVarianceSquare
public import TetrominoDeposition.Cell.FixedVarianceRough
public import TetrominoDeposition.Cell.FixedVarianceRadius

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter

namespace TetrominoDeposition.Sh.Upright.Inverse

open Graphical Ages Cell Cell.FixedVariance

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {ν : Measure (Profile ℝ)} {c C t₀ : ℝ} {K b : ℝ → ℝ}

/-- Cost at either end of the flat interval under the independent
product law. The centering is always the mean at site zero. -/
lemma flat_abs (hN : Clocks P N) (ν : Measure (Profile ℝ)) [IsProbabilityMeasure ν]
    (t : Time) (hint : Integrable (Upright.field N t 0 0) P) (j : ℤ) :
    let f := fun z : Profile ℝ × Ω => run (3/4) (N z.2) full 0 0 t j
    let m := Growth.mean P N t 0
    Integrable (fun z => |f z - m|) (ν.prod P) ∧
      (∫ z, |f z - m| ∂ν.prod P) = Growth.mad P N t 0 := by
  have he := anchor_flat hN t 0
  have hx := (flat_same anchorLayer.{u}.2.2.2.2.1 hN t j).trans
    (IdentDistrib.of_ae_eq hint.aemeasurable he).symm
  have hc := hx.comp
    (show Measurable (fun y : ℝ => |y - Growth.mean P N t 0|) by fun_prop)
  have hi := hc.integrable_iff.mpr (hint.sub (integrable_const (Growth.mean P N t 0))).abs
  have hs : HasLaw Prod.snd P (ν.prod P) := measurePreserving_snd.hasLaw
  exact ⟨hs.integrable_comp hi, (hs.integral_comp hi.aestronglyMeasurable).trans hc.integral_eq⟩

/-- The discrepancy of the two gradients costs at most C/b per bond.
Time invariance supplies the lower bound on the whole increment. -/
lemma mad_interval (hN : Clocks P N) (hν : Equilibrium.Attains.{u} 0 ν)
    (hpg : Tilts.CommonPast.{u} 0 ν) (hpro : PastBounds.{u} c K)
    (hgrad : GradientEstimate P N ν b C t₀)
    (t : Time) (ht : t₀ ≤ (t:ℝ)) (hint : Integrable (Upright.field N t 0 0) P)
    (m : ℕ) (hm : 1 ≤ m) :
    c * Real.sqrt m ≤ m * (C / b t) + 2 * Growth.mad P N t 0 := by
  let : IsProbabilityMeasure ν := hν.1
  let G := fun (i : ℤ) (z : Profile ℝ × Ω) => run (3/4) (N z.2) full 0 z.1 t i
  let H := fun (i : ℤ) (z : Profile ℝ × Ω) => run (3/4) (N z.2) full 0 0 t i
  have hstat := hν.2.2.2.2.2 Ω P N hN t
  have hi := hν.2.2.2.1 (m : ℤ)
  have hg : Integrable (fun z => G m z - G 0 z) (ν.prod P) := hstat.integrable_comp hi
  have hlo : c * Real.sqrt m ≤ ∫ z, |G m z - G 0 z| ∂ν.prod P :=
    (hpro ν hν hpg 1 le_rfl m hm).2.1.trans_eq
      (hstat.integral_comp hi.abs.aestronglyMeasurable).symm
  refine hlo.trans (Cell.FixedVariance.rough G H (C / b t) (Growth.mean P N t 0)
    (Growth.mad P N t 0) (flat_abs hN ν t hint)
    (fun i => ?_) m hg)
  have hl := bond_same hN hν t i
  have hh := hgrad t ht
  simp only [bond_eq] at hh
  have he := hl.comp (show Measurable (fun x : ℝ => |x|) by fun_prop)
  exact ⟨(integrable_norm_iff hl.aemeasurable_fst.aestronglyMeasurable).mp (he.integrable_iff.mpr hh.1),he.integral_eq.trans_le hh.2⟩

/-- The radius lemma rounds up the square of c b/(4 C), losing at
most a factor two at large ages. -/
lemma mad_lower (hN : Clocks P N) (hν : Equilibrium.Attains.{u} 0 ν)
    (hpg : Tilts.CommonPast.{u} 0 ν) (hpro : PastBounds.{u} c K)
    (hgrad : GradientEstimate P N ν b C t₀)
    (hc : 0 < c) (hC : 0 < C) (t : Time) (ht : t₀ ≤ (t:ℝ))
    (hb : 0 < b t) (hlarge : 1 ≤ c / (4*C) * b t)
    (hint : Integrable (Upright.field N t 0 0) P) :
    (c * (c / (4*C)) / 4) * b t ≤ Growth.mad P N t 0 :=
  Cell.FixedVariance.radius_lower hc hC hb hlarge
    (mad_interval hN hν hpg hpro hgrad t ht hint)

lemma anchor_sandwich {F : Ω → ℝ} {m C B : ℝ} (hB : 0 < B)
    (hF : AEMeasurable F P) (hi : Integrable (fun ω => (F ω - m)^2) P)
    (hu : (∫ ω, (F ω - m)^2 ∂P) ≤ C * B^2) :
    MemLp F 2 P ∧ (∫ ω, |F ω - ∫ z, F z ∂P| ∂P) ≤ √(variance F P) ∧
      √(variance F P) ≤ √C * B := by
  have hf := Cell.FixedVariance.lift_second hF hi
  refine ⟨hf,?_,?_⟩
  · exact Real.le_sqrt_of_sq_le (Cell.FixedVariance.dev_sq hf)
  · have hv : variance F P ≤ C * B ^ 2 := by
      rw [← variance_sub_const hF.aestronglyMeasurable m]
      exact (variance_le_expectation_sq
        (hF.aestronglyMeasurable.sub aestronglyMeasurable_const)).trans hu
    simpa only [Real.sqrt_mul' _ (sq_nonneg B), Real.sqrt_sq hB.le] using Real.sqrt_le_sqrt hv

lemma heights {g : ℝ → ℝ} (hs : Upright.Speed.{u} g)
    (hb : Cell.PhysicalScaleProps g b) (hν : Equilibrium.Attains.{u} 0 ν)
    (hpast : Tilts.CommonPast.{u} 0 ν) {d : ℝ} (hd : 0 < d) (hprof : PastBounds.{u} d K)
    (hC : 0 < C) (hc : 0 < c)
    (hlaw : ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → RootSpecTails P N (g 0) b C c t₀)
    {D t₁ : ℝ} (hD : 0 < D)
    (hgrad : ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → GradientEstimate P N ν b D t₁) :
    ∃ l A T : ℝ, 0 < l ∧ 0 < A ∧ 1 ≤ T ∧ Heights.{u} b l A T := by
  let r := d / (4*D)
  have hr : 0 < r := by unfold r; positivity
  have hw := zero_lt_one.trans_le (weight_one (2*C) c)
  obtain ⟨T,hT⟩ := eventually_atTop.mp (hb.2.2.2.1.eventually (eventually_ge_atTop (1/r)))
  refine ⟨d*r/4,√(2 * weight (2*C) c),max 1 (max t₀ (max t₁ T)),by positivity,by positivity,
    le_max_left _ _,?_⟩
  intro S _ Q _ M h t ht
  obtain ⟨hp,hz⟩ := max_le_iff.mp ht
  obtain ⟨ht₀,hz⟩ := max_le_iff.mp hz
  obtain ⟨ht₁,ht'⟩ := max_le_iff.mp hz
  have hbt := hb.1 t (zero_lt_one.trans_le hp)
  have hi := ((hs.2.2.2 S Q M h).2 0).1 t 0
  have hlo := mad_lower h hν hpast hprof (hgrad S Q M h) hd hD t ht₁ hbt
    ((div_le_iff₀' hr).mp (hT t ht')) hi
  have h₂ := second (hi.aemeasurable.sub (aemeasurable_const (b := (t:ℝ)*g 0)))
    (by positivity : 0 < 2*C) hc hbt (fun z hz => by
      refine (real_event_le ?_).trans (centered_tail h (hlaw S Q M h) ht₀ hbt le_rfl z hz)
      filter_upwards [anchor_flat h t 0] with ω he hw
      rwa [← he])
  obtain ⟨mF,habs,hup⟩ := anchor_sandwich hbt hi.aemeasurable h₂.1 h₂.2
  exact ⟨mF,hlo,habs.trans hup,hlo.trans habs,hup⟩

/-- The height is four times the normalized flat score at every age. -/
theorem heightVariance : HeightVariance.{u} := by
  intro S _ Q _ M h t
  have hM := anchorLayer.{u}.2.2.2.1
  have hf : MemLp (field M t 0 0) 2 Q := by
    obtain ⟨_,_,H⟩ := flat_square hM t
    exact (memLp_congr_ae (anchor_flat h t 0)).mpr (H S Q M h t le_rfl).1
  have e : height M t =ᵐ[Q] fun ω => 4 * field M t 0 0 ω := by
    filter_upwards [good_ae h,anchor_flat h t 0] with ω hn he
    rw [he]
    have ec := (flatColumns _ hn t 0).2
    have ef : (fun x : ℤ => (0:ℝ) * x) = 0 := by ext; simp
    rw [xi,ef] at ec
    exact ec
  refine ⟨(memLp_congr_ae e).mpr (hf.const_mul 4),?_⟩
  rw [variance_congr e,variance_const_mul, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4^2),
    Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 4)]
  ring

end TetrominoDeposition.Sh.Upright.Inverse
