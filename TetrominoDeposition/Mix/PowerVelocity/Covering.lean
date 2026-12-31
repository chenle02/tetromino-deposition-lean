/-
Le Chen. Unit 4 of T:power-velocity: the measure g'' on a strict band, its image under g', and
the covering of a set of slopes with a small gap. Real analysis alone. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Mix.PowerVelocity.Units
public import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Mix.PowerVelocity

variable {g : ℝ → ℝ} {R : ℝ} {μ : Measure ℝ}

/-- The band [-R,R] lies in the band of the derivative. -/
lemma band_sub (hR : 0 < R) : Icc (-R) R ⊆ Icc (-(4 * R)) (4 * R) :=
  Icc_subset_Icc (by linarith) (by linarith)

/-- The derivative, held constant outside [-R,R]. -/
def bandDeriv (g : ℝ → ℝ) (R x : ℝ) : ℝ := deriv g (max (-R) (min R x))

lemma bandDeriv_mem (hR : 0 < R) (x : ℝ) : max (-R) (min R x) ∈ Icc (-R) R :=
  ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

lemma bandDeriv_eq {x : ℝ} (hx : x ∈ Icc (-R) R) : bandDeriv g R x = deriv g x := by
  rw [bandDeriv, min_eq_right hx.2, max_eq_right hx.1]

lemma bandDeriv_mono (hR : 0 < R) (h : StrictBand g R) : Monotone (bandDeriv g R) := fun _ _ hxy =>
  h.2.2.monotoneOn (band_sub hR (bandDeriv_mem hR _)) (band_sub hR (bandDeriv_mem hR _))
    (max_le_max le_rfl (min_le_min le_rfl hxy))

lemma bandDeriv_cont (hR : 0 < R) (h : StrictBand g R) : Continuous (bandDeriv g R) :=
  h.2.1.comp_continuous (by fun_prop) fun x => band_sub hR (bandDeriv_mem hR x)

theorem measureExists : MeasureExists := by
  intro g R hR h
  let F : StieltjesFunction ℝ :=
    ⟨bandDeriv g R, bandDeriv_mono hR h, fun x => (bandDeriv_cont hR h).continuousWithinAt⟩
  refine ⟨F.measure.restrict (Icc (-R) R), ?_, fun a b ha hab hb => ?_⟩
  · rw [Measure.restrict_apply measurableSet_Icc.compl, compl_inter_self, measure_empty]
  · have l : Function.leftLim F a = F a :=
      (bandDeriv_cont hR h).continuousAt.continuousWithinAt.leftLim_eq
    rw [Measure.restrict_apply measurableSet_Icc,
      inter_eq_left.2 (Icc_subset_Icc ha hb), StieltjesFunction.measure_Icc, l]
    change ENNReal.ofReal (bandDeriv g R b - bandDeriv g R a) = _
    rw [bandDeriv_eq ⟨ha.trans hab, hb⟩, bandDeriv_eq ⟨ha, hab.trans hb⟩]

/-- The mass of a set is that of its part in the band. -/
lemma mass_band (hμ : VelocityMeasure g R μ) (S : Set ℝ) : μ S = μ (S ∩ Icc (-R) R) :=
  le_antisymm ((measure_le_inter_add_sdiff μ S (Icc (-R) R)).trans (by
    rw [measure_mono_null (show S \ Icc (-R) R ⊆ (Icc (-R) R)ᶜ from fun _ hx => hx.2) hμ.1,
      add_zero])) (measure_mono inter_subset_left)

/-- The image of the measure under g' is Lebesgue measure on the interval of velocities. -/
lemma velocity_law (hR : 0 < R) (h : StrictBand g R) (hμ : VelocityMeasure g R μ) :
    μ.map (bandDeriv g R) = volume.restrict (Icc (deriv g (-R)) (deriv g R)) := by
  have hc := bandDeriv_cont hR h
  have hm := bandDeriv_mono hR h
  have l : -R ∈ Icc (-R) R := ⟨le_rfl, by linarith⟩
  have r : R ∈ Icc (-R) R := ⟨by linarith, le_rfl⟩
  have fin : IsFiniteMeasure μ := ⟨by
    rw [mass_band hμ, univ_inter, hμ.2 _ _ le_rfl (by linarith) le_rfl]
    exact ENNReal.ofReal_lt_top⟩
  have : IsFiniteMeasure (μ.map (bandDeriv g R)) := Measure.isFiniteMeasure_map μ _
  refine Measure.ext_of_Iic _ _ fun y => ?_
  rw [Measure.map_apply hc.measurable measurableSet_Iic, Measure.restrict_apply measurableSet_Iic,
    mass_band hμ]
  rcases lt_or_ge y (deriv g (-R)) with hy | hy
  · have e1 : bandDeriv g R ⁻¹' Iic y ∩ Icc (-R) R = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx => ?_
      have := hm hx.2.1
      rw [bandDeriv_eq l] at this
      exact absurd (this.trans hx.1) (not_le.2 hy)
    have e2 : Iic y ∩ Icc (deriv g (-R)) (deriv g R) = ∅ :=
      eq_empty_of_forall_notMem fun x hx => absurd (hx.2.1.trans hx.1) (not_le.2 hy)
    rw [e1, e2, measure_empty, measure_empty]
  rcases le_or_gt (deriv g R) y with hy' | hy'
  · have e1 : bandDeriv g R ⁻¹' Iic y ∩ Icc (-R) R = Icc (-R) R := by
      refine inter_eq_right.2 fun x hx => ?_
      have := hm hx.2
      rw [bandDeriv_eq r] at this
      exact this.trans hy'
    have e2 : Iic y ∩ Icc (deriv g (-R)) (deriv g R) = Icc (deriv g (-R)) (deriv g R) :=
      inter_eq_right.2 fun x hx => hx.2.trans hy'
    rw [e1, e2, hμ.2 _ _ le_rfl (by linarith) le_rfl, Real.volume_Icc]
  · obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc (by linarith : -R ≤ R)
      (h.2.1.mono (band_sub hR)) ⟨hy, hy'.le⟩
    have e1 : bandDeriv g R ⁻¹' Iic (deriv g t) ∩ Icc (-R) R = Icc (-R) t := by
      ext x
      constructor
      · intro hx
        have hx1 : bandDeriv g R x ≤ deriv g t := hx.1
        rw [bandDeriv_eq hx.2] at hx1
        exact ⟨hx.2.1, (h.2.2.le_iff_le (band_sub hR hx.2) (band_sub hR ht)).1 hx1⟩
      · intro hx
        have hx' : x ∈ Icc (-R) R := ⟨hx.1, hx.2.trans ht.2⟩
        refine ⟨?_, hx'⟩
        change bandDeriv g R x ≤ deriv g t
        rw [bandDeriv_eq hx']
        exact (h.2.2.le_iff_le (band_sub hR hx') (band_sub hR ht)).2 hx.2
    have e2 : Iic (deriv g t) ∩ Icc (deriv g (-R)) (deriv g R) =
        Icc (deriv g (-R)) (deriv g t) := by
      ext x
      exact ⟨fun hx => ⟨hx.2.1, hx.1⟩, fun hx => ⟨hx.2, hx.1, hx.2.trans hy'.le⟩⟩
    rw [e1, e2, hμ.2 _ _ le_rfl ht.1 ht.2, Real.volume_Icc]

theorem imageBound : ImageBound := by
  intro g R μ hR h hμ S hS
  set T := toMeasurable μ S ∩ Icc (-R) R with hT
  have mT : MeasurableSet T := (measurableSet_toMeasurable μ S).inter measurableSet_Icc
  have sT : S ⊆ T := fun x hx => ⟨subset_toMeasurable μ S hx, hS hx⟩
  have hTb : T ⊆ Icc (-R) R := inter_subset_right
  have inj : InjOn (deriv g) T := (h.2.2.injOn).mono (hTb.trans (band_sub hR))
  have mi : MeasurableSet (deriv g '' T) :=
    mT.image_of_continuousOn_injOn (h.2.1.mono (hTb.trans (band_sub hR))) inj
  have sub : deriv g '' T ⊆ Icc (deriv g (-R)) (deriv g R) := by
    rintro _ ⟨x, hx, rfl⟩
    have hx := hTb hx
    exact ⟨h.2.2.monotoneOn (band_sub hR ⟨le_rfl, by linarith⟩) (band_sub hR hx) hx.1,
      h.2.2.monotoneOn (band_sub hR hx) (band_sub hR ⟨by linarith, le_rfl⟩) hx.2⟩
  calc volume (deriv g '' S) ≤ volume (deriv g '' T) := measure_mono (image_mono sT)
    _ = μ.map (bandDeriv g R) (deriv g '' T) := by
      rw [velocity_law hR h hμ, Measure.restrict_apply mi, inter_eq_left.2 sub]
    _ = μ (bandDeriv g R ⁻¹' (deriv g '' T) ∩ Icc (-R) R) := by
      rw [Measure.map_apply (bandDeriv_cont hR h).measurable mi, mass_band hμ]
    _ ≤ μ T := measure_mono fun x hx => by
      obtain ⟨y, hy, e⟩ := hx.1
      rw [bandDeriv_eq hx.2] at e
      rwa [← h.2.2.injOn (band_sub hR (hTb hy)) (band_sub hR hx.2) e]
    _ ≤ μ (toMeasurable μ S) := measure_mono inter_subset_left
    _ = μ S := measure_toMeasurable S

/-- A chord in the band has a slope between the derivatives at its ends. -/
lemma band_chord (h : StrictBand g R) {x y : ℝ} (hx : -(4 * R) ≤ x) (hxy : x < y) (hy : y ≤ 4 * R) :
    deriv g x * (y - x) ≤ g y - g x ∧ g y - g x ≤ deriv g y * (y - x) := by
  have sub : Icc x y ⊆ Icc (-(4 * R)) (4 * R) := Icc_subset_Icc hx hy
  obtain ⟨z, hz, e⟩ := exists_deriv_eq_slope g hxy
    (fun w hw => (h.1 w (sub hw)).continuousAt.continuousWithinAt)
    (fun w hw => (h.1 w (sub (Ioo_subset_Icc_self hw))).differentiableWithinAt)
  have p : 0 < y - x := sub_pos.2 hxy
  have hz' := Ioo_subset_Icc_self hz
  have m := h.2.2.monotoneOn
  rw [eq_div_iff p.ne'] at e
  rw [← e]
  exact ⟨mul_le_mul_of_nonneg_right (m (sub ⟨le_rfl, hxy.le⟩) (sub hz') hz'.1) p.le,
    mul_le_mul_of_nonneg_right (m (sub hz') (sub ⟨hxy.le, le_rfl⟩) hz'.2) p.le⟩

/-- The mass near a slope with a small gap. -/
lemma mass_near (h : StrictBand g R) {v r b : ℝ} (hv : v ∈ Icc (-R) R) (hr : 0 < r)
    (hr' : r ≤ R) (hb : (g (v + r) + g (v - r)) / 2 - g v ≤ b) :
    deriv g (v + r / 2) - deriv g (v - r / 2) ≤ 4 * b / r := by
  have h1 := (band_chord h (x := v) (y := v + r / 2) (by linarith [hv.1]) (by linarith)
    (by linarith [hv.2])).1
  have h2 := (band_chord h (x := v + r / 2) (y := v + r) (by linarith [hv.1]) (by linarith)
    (by linarith [hv.2])).1
  have h3 := (band_chord h (x := v - r / 2) (y := v) (by linarith [hv.1]) (by linarith)
    (by linarith [hv.2])).2
  have h4 := (band_chord h (x := v - r) (y := v - r / 2) (by linarith [hv.1]) (by linarith)
    (by linarith [hv.2])).2
  rw [le_div_iff₀ hr]
  ring_nf at h1 h2 h3 h4 hb ⊢
  linarith

theorem coveringBound : CoverBound := by
  intro g R μ hR h hμ S hS r b hr hr' hb hgap
  set n := ⌈4 * R / r⌉₊ with hn
  have n1 : 4 * R / r ≤ n := Nat.le_ceil _
  have n2 : (n : ℝ) ≤ 5 * R / r := by
    have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 4 * R / r)).le
    have k : 1 ≤ R / r := (one_le_div hr).2 hr'
    calc (n : ℝ) ≤ 4 * R / r + 1 := this
      _ ≤ 4 * R / r + R / r := by linarith
      _ = 5 * R / r := by ring
  let cell (i : ℕ) : Set ℝ := Icc (-R + i * (r / 2)) (-R + (i + 1) * (r / 2))
  have cover : S ⊆ ⋃ i ∈ Finset.range n, S ∩ cell i := by
    intro v hv
    have hvR := hS hv
    have p : 0 ≤ (v + R) / (r / 2) := div_nonneg (by linarith [hvR.1]) (by positivity)
    have f1 := Nat.floor_le p
    have f2 := Nat.lt_floor_add_one ((v + R) / (r / 2))
    rw [le_div_iff₀ (by positivity)] at f1
    rw [div_lt_iff₀ (by positivity)] at f2
    rcases lt_or_ge ⌊(v + R) / (r / 2)⌋₊ n with hi | hi
    · exact mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 hi))
        ⟨hv, by constructor <;> linarith⟩
    · -- the right end of the band
      have n0 : 0 < n := Nat.ceil_pos.2 (by positivity)
      have c : (n : ℝ) ≤ ⌊(v + R) / (r / 2)⌋₊ := by exact_mod_cast hi
      rw [div_le_iff₀ hr] at n1
      have cn : ((n - 1 : ℕ) : ℝ) = n - 1 := by
        rw [Nat.cast_sub n0, Nat.cast_one]
      have up : (n : ℝ) * (r / 2) ≤ v + R := (mul_le_mul_of_nonneg_right c (by positivity)).trans f1
      refine mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 (Nat.sub_lt n0 one_pos)))
        ⟨hv, ?_, ?_⟩
      · rw [cn]; linarith
      · rw [cn]; linarith [hvR.2]
  have each (i : ℕ) : μ (S ∩ cell i) ≤ ENNReal.ofReal (4 * b / r) := by
    rcases (S ∩ cell i).eq_empty_or_nonempty with e | ⟨v, hv, hvc⟩
    · rw [e, measure_empty]; exact zero_le
    have hvR := hS hv
    have sub : S ∩ cell i ⊆ Icc (max (-R) (v - r / 2)) (min R (v + r / 2)) := fun x hx =>
      ⟨max_le (hS hx.1).1 (by linarith [hx.2.1, hvc.2]),
        le_min (hS hx.1).2 (by linarith [hx.2.2, hvc.1])⟩
    have lo : max (-R) (v - r / 2) ≤ v := max_le hvR.1 (by linarith)
    have up : v ≤ min R (v + r / 2) := le_min hvR.2 (by linarith)
    refine (measure_mono sub).trans ?_
    rw [hμ.2 _ _ (le_max_left _ _) (lo.trans up) (min_le_left _ _)]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ (mass_near h hvR hr hr' (hgap v hv)))
    have m := h.2.2.monotoneOn
    have m1 : deriv g (min R (v + r / 2)) ≤ deriv g (v + r / 2) :=
      m ⟨by linarith [hvR.1], by linarith [min_le_left R (v + r / 2)]⟩
        ⟨by linarith [hvR.1], by linarith [hvR.2]⟩ (min_le_right _ _)
    have m2 : deriv g (v - r / 2) ≤ deriv g (max (-R) (v - r / 2)) :=
      m ⟨by linarith [hvR.1], by linarith [hvR.2]⟩
        ⟨by linarith [le_max_left (-R) (v - r / 2)], by linarith [hvR.2]⟩ (le_max_right _ _)
    linarith
  calc μ S ≤ ∑ i ∈ Finset.range n, μ (S ∩ cell i) :=
        (measure_mono cover).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ _i ∈ Finset.range n, ENNReal.ofReal (4 * b / r) := Finset.sum_le_sum fun i _ => each i
    _ = ENNReal.ofReal (n * (4 * b / r)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_natCast]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by
        calc (n : ℝ) * (4 * b / r) ≤ 5 * R / r * (4 * b / r) :=
              mul_le_mul_of_nonneg_right n2 (by positivity)
          _ = _ := by field_simp; ring)

end TetrominoDeposition.Mix.PowerVelocity
