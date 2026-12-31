/-
Le Chen. Under a slope limit ν the height gain at any site over sticky time t is integrable on
ν ⊗ law (I7, step (a)). On good clocks the gain is at most d(2·gradMass + D) + |drift·t| with
D the clock-only search extent (`flow_growth`), and the mean gradient mass over m bonds is at
most m times a constant by shift invariance. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Speed.GainReplace
public import TetrominoDeposition.Speed.DynamicsLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal NNReal

namespace TetrominoDeposition.Speed

open Graphical Cell Ages

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω} {u : ℝ} {ν : Measure (Profile ℝ)}

/-- The tilted physical profile. -/
def physProfile (X : Diagram Ω) (u : ℝ) (P : Profile ℝ) : Profile ℝ := fun i => (P i + u * i) / X.d

lemma gain_le (X : Diagram Ω) {ω : Ω} (hn : good (X.N ω)) (hd : exactDepth (X.N ω)) (u t : ℝ)
    (P : Profile ℝ) (y : ℤ) :
    |evolveAt X u t P ω y - P y| ≤
      X.d * (2 * gradMass (physProfile X u P) y (depthAt (X.N ω) (X.physical t) y) +
        depthAt (X.N ω) (X.physical t) y) + |X.drift * t| := by
  have hd0 := d_pos X
  have hg := flow_growth (b := X.B ω) hn hd (physProfile X u P) (le_refl (X.physical t)) y
  have e : evolveAt X u t P ω y - P y = X.d * (flowOf (X.N ω) (X.B ω) (physProfile X u P)
      (X.physical t) y - physProfile X u P y) - X.drift * t := by
    simp only [evolveAt, Diagram.evolve, flowOf]
    change X.d * flow realStep (X.N ω) (marks (X.B ω)) 0 (physProfile X u P) (X.physical t) y -
      X.drift * t - u * y - P y = _
    generalize flow realStep (X.N ω) (marks (X.B ω)) 0 (physProfile X u P) (X.physical t) y = f
    simp only [physProfile]
    field_simp
    ring
  rw [e]
  refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
  rw [abs_mul, abs_of_pos hd0]
  exact mul_le_mul_of_nonneg_left hg hd0.le

lemma integral_abs_grad_eq (hl : SlopeLimit X u ν) (j : ℤ) :
    ∫ P, |grad P j| ∂ν = ∫ P, |grad P 0| ∂ν := by
  haveI := hl.1
  have := integral_comp_preserving (shiftBy_preserving hl j)
    (F := fun P : Profile ℝ => |grad P 0|) (slope_grad hl 0).1.abs.aestronglyMeasurable
  rw [← this]
  refine integral_congr_ae (Eventually.of_forall fun P => ?_)
  simp only [Function.comp, grad, repin, shift]
  ring_nf

/-- The mean gradient mass of the tilted profile over 2m bonds. -/
lemma lintegral_gradMass_le (hl : SlopeLimit X u ν) (y : ℤ) (m : ℕ) :
    ∫⁻ P, ENNReal.ofReal (gradMass (physProfile X u P) y m) ∂ν ≤
      ENNReal.ofReal (2 * ((∫ P, |grad P 0| ∂ν + |u|) / X.d)) * m := by
  haveI := hl.1
  have hd0 := d_pos X
  set c := (∫ P, |grad P 0| ∂ν + |u|) / X.d
  have hb (j : ℤ) : Integrable (fun P => |physProfile X u P (j + 1) - physProfile X u P j|) ν := by
    have e : (fun P => |physProfile X u P (j + 1) - physProfile X u P j|) =
        fun P => |grad P j + u| / X.d := by
      funext P
      simp only [physProfile, grad]
      rw [← abs_of_pos hd0, ← abs_div, abs_of_pos hd0]
      congr 1; push_cast; ring
    rw [e]
    exact ((slope_grad hl j).1.add (integrable_const u)).abs.div_const _
  have hbm (j : ℤ) : ∫ P, |physProfile X u P (j + 1) - physProfile X u P j| ∂ν ≤ c := by
    have e (P : Profile ℝ) : |physProfile X u P (j + 1) - physProfile X u P j| =
        |grad P j + u| / X.d := by
      simp only [physProfile, grad]
      rw [← abs_of_pos hd0, ← abs_div, abs_of_pos hd0]
      congr 1; push_cast; ring
    simp_rw [e]
    rw [integral_div]
    refine div_le_div_of_nonneg_right ?_ hd0.le
    rw [← integral_abs_grad_eq hl j]
    calc ∫ P, |grad P j + u| ∂ν ≤ ∫ P, (|grad P j| + |u|) ∂ν :=
          integral_mono ((slope_grad hl j).1.add (integrable_const u)).abs
            ((slope_grad hl j).1.abs.add (integrable_const _)) fun P => abs_add_le _ _
      _ = _ := by rw [integral_add (slope_grad hl j).1.abs (integrable_const _)]; simp
  unfold gradMass
  rw [show (fun P => ENNReal.ofReal (∑ j ∈ Finset.range (2 * m),
      |physProfile X u P (y - m + j + 1) - physProfile X u P (y - m + j)|)) =
      fun P => ∑ j ∈ Finset.range (2 * m),
        ENNReal.ofReal |physProfile X u P (y - m + j + 1) - physProfile X u P (y - m + j)| from
    funext fun P => ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _]
  rw [lintegral_finsetSum' _ fun j _ => (hb _).aemeasurable.ennreal_ofReal]
  calc ∑ j ∈ Finset.range (2 * m), ∫⁻ P, ENNReal.ofReal
        |physProfile X u P (y - m + j + 1) - physProfile X u P (y - m + j)| ∂ν
      ≤ ∑ j ∈ Finset.range (2 * m), ENNReal.ofReal c := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [← ofReal_integral_eq_lintegral_ofReal (hb _)
          (Eventually.of_forall fun _ => abs_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (hbm _)
    _ = ENNReal.ofReal (2 * c) * m := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hc : 0 ≤ c := div_nonneg (add_nonneg (integral_nonneg fun _ => abs_nonneg _)
          (abs_nonneg _)) hd0.le
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
        push_cast; ring

/-- The gain at site y over sticky time t is integrable under ν ⊗ law. -/
theorem gain_integrable (hl : SlopeLimit X u ν) (t : ℝ) (y : ℤ) :
    Integrable (fun z : Profile ℝ × Ω => evolveAt X u t z.1 z.2 y - z.1 y) (ν.prod X.law) := by
  haveI := hl.1
  have hd0 := d_pos X
  have hD := depth_law X.clocks.1 (X.physical t) y
  set R : Ω → ℕ := fun ω => depthAt (X.N ω) (X.physical t) y with hR
  have hRa : AEMeasurable R X.law := hD.2.1
  set Dm := hRa.mk R
  have hDm : Measurable Dm := hRa.measurable_mk
  have hDe : R =ᵐ[X.law] Dm := hRa.ae_eq_mk
  have hED : ∫⁻ ω, (Dm ω : ℝ≥0∞) ∂X.law < ∞ := by
    rw [show ∫⁻ ω, (Dm ω : ℝ≥0∞) ∂X.law = ∫⁻ ω, (R ω : ℝ≥0∞) ∂X.law from
      lintegral_congr_ae (hDe.mono fun ω h => by simp only [h])]
    have hi : Integrable (fun ω => (R ω : ℝ)) X.law := hD.2.2.1
    have := hi.lintegral_lt_top
    simpa only [ENNReal.ofReal_natCast] using this
  set c := 2 * ((∫ P, |grad P 0| ∂ν + |u|) / X.d)
  set F : ℕ → Profile ℝ → ℝ≥0∞ := fun m P =>
    ENNReal.ofReal (2 * X.d) * ENNReal.ofReal (gradMass (physProfile X u P) y m) +
      ENNReal.ofReal X.d * m + ENNReal.ofReal |X.drift * t| with hF
  have hGm (m : ℕ) : Measurable fun P => ENNReal.ofReal (gradMass (physProfile X u P) y m) := by
    refine ENNReal.measurable_ofReal.comp ?_
    unfold gradMass physProfile
    fun_prop
  have hFm (m : ℕ) : AEMeasurable (F m) ν :=
    (((measurable_const.mul (hGm m)).add measurable_const).add measurable_const).aemeasurable
  have hFb (m : ℕ) : ∫⁻ P, F m P ∂ν ≤
      (ENNReal.ofReal (2 * X.d) * ENNReal.ofReal c + ENNReal.ofReal X.d) * m +
        ENNReal.ofReal |X.drift * t| := by
    have hgm := lintegral_gradMass_le (X := X) hl y m
    rw [lintegral_add_right _ measurable_const, lintegral_add_right _ measurable_const,
      lintegral_const_mul _ (hGm m)]
    simp only [lintegral_const, measure_univ, mul_one]
    calc ENNReal.ofReal (2 * X.d) * ∫⁻ P, ENNReal.ofReal (gradMass (physProfile X u P) y m) ∂ν +
          ENNReal.ofReal X.d * m + ENNReal.ofReal |X.drift * t|
        ≤ ENNReal.ofReal (2 * X.d) * (ENNReal.ofReal c * m) + ENNReal.ofReal X.d * m +
          ENNReal.ofReal |X.drift * t| := by gcongr
      _ = _ := by ring
  have hpt : ∀ᵐ z ∂(ν.prod X.law),
      ENNReal.ofReal |evolveAt X u t z.1 z.2 y - z.1 y| ≤ F (Dm z.2) z.1 := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (search_event X.clocks.1),
      Measure.quasiMeasurePreserving_snd.ae hDe] with z hg hz
    rw [← hz]
    have hgm := gradMass_nonneg (physProfile X u z.1) y (R z.2)
    refine (ENNReal.ofReal_le_ofReal (gain_le X hg.1 hg.2 u t z.1 y)).trans_eq ?_
    simp only [F, R]
    have e1 : ENNReal.ofReal (2 * X.d) = ENNReal.ofReal 2 * ENNReal.ofReal X.d :=
      ENNReal.ofReal_mul (by norm_num)
    have e2 : ENNReal.ofReal (X.d * 2) = ENNReal.ofReal X.d * ENNReal.ofReal 2 :=
      ENNReal.ofReal_mul hd0.le
    have e3 : ENNReal.ofReal (X.d * (R z.2 : ℝ)) = ENNReal.ofReal X.d * (R z.2 : ℝ≥0∞) := by
      rw [ENNReal.ofReal_mul hd0.le, ENNReal.ofReal_natCast]
    rw [ENNReal.ofReal_add (by positivity) (abs_nonneg _), mul_add,
      ENNReal.ofReal_add (by positivity) (by positivity), ← mul_assoc,
      ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ X.d * 2), e2, e3, e1]
    ring
  have hmeas : Measurable (fun z : Profile ℝ × Ω => evolveAt X u t z.1 z.2 y - z.1 y) :=
    ((measurable_pi_apply y).comp (evolveAt_measurable X u t)).sub
      ((measurable_pi_apply y).comp measurable_fst)
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simp only [Real.norm_eq_abs]
  calc _ ≤ ∫⁻ z, F (Dm z.2) z.1 ∂(ν.prod X.law) := lintegral_mono_ae hpt
    _ ≤ _ := lintegral_indep_index_le hDm hFm hFb
    _ < ∞ := ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (ENNReal.add_lt_top.2
        ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩)
        hED, ENNReal.ofReal_lt_top⟩

end TetrominoDeposition.Speed
