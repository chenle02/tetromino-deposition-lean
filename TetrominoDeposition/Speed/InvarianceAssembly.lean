/-
Le Chen. Assembly of the invariance half of `LocalLimits` (I8), given the
1-Lipschitz bound of the speed (statement I7L, `SpeedLipschitz`). With the
random slope A = 0 a.s. (I7e): the coordinates have mean zero, the mean
current vanishes (the gain identity with E_ν q₀ = speed u at every site), and
the spatial mean follows from the one-sided maxima (I6). Together with cut 1
(`slopeInvariant_partial`) this gives `LocalLimitsInvariance`, hence
`StationaryGradients`, from `SpeedLipschitz`.
-/
module

public import TetrominoDeposition.Speed.RandomSlopeZero
public import TetrominoDeposition.Speed.RandomMeanTwoSided
public import TetrominoDeposition.Speed.SlopeInvariantPartial
public import TetrominoDeposition.Speed.SpeedLipschitzTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal ENNReal

namespace TetrominoDeposition.Speed

open Graphical Cell Ages

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω} {u : ℝ} {ν : Measure (Profile ℝ)}

lemma integral_grad_eq (hl : SlopeLimit X u ν) (j : ℤ) :
    ∫ P, grad P j ∂ν = ∫ P, grad P 0 ∂ν := by
  haveI := hl.1
  have := integral_comp_preserving (shiftBy_preserving hl j)
    (F := fun P : Profile ℝ => grad P 0) (slope_grad hl 0).1.aestronglyMeasurable
  rw [← this]
  refine integral_congr_ae (Eventually.of_forall fun P => ?_)
  simp only [grad, repin, shift]
  ring_nf

/-- With mean gradient zero, every coordinate has mean zero. -/
lemma coord_mean_zero (hl : SlopeLimit X u ν) (hg : ∫ P, grad P 0 ∂ν = 0) (i : ℤ) :
    ∫ P, P i ∂ν = 0 := by
  haveI := hl.1
  have hco := slope_coord_integrable hl
  have hgj (j : ℤ) : ∫ P, grad P j ∂ν = 0 := (integral_grad_eq hl j).trans hg
  induction i using Int.induction_on with
  | zero =>
    rw [integral_congr_ae (hl.2.1.mono fun P h => h)]
    simp
  | succ i ih =>
    have e : (fun P : Profile ℝ => P (i + 1)) = fun P => P i + grad P i := by
      funext P; simp [grad]
    rw [e, integral_add (hco i) (slope_grad hl i).1, ih, hgj, add_zero]
  | pred i ih =>
    have e : (fun P : Profile ℝ => P (-(i:ℤ) - 1)) = fun P => P (-(i:ℤ)) - grad P (-(i:ℤ) - 1) := by
      funext P; simp [grad]
    rw [e, integral_sub (hco _) (slope_grad hl _).1, ih, hgj, sub_zero]

lemma q0At_shift (X : Diagram Ω) (u : ℝ) (i : ℤ) (P : Profile ℝ) :
    q0At X u 0 (repin (shift i P)) = q0At X u i P := by
  simp only [q0At, grad, repin, shift]
  ring_nf

lemma q0At_continuous (X : Diagram Ω) (u : ℝ) (y : ℤ) : Continuous (q0At X u y) := by
  unfold q0At
  exact continuous_const.max (((grad_continuous y).add continuous_const).max
    ((grad_continuous (y - 1)).neg.sub continuous_const))

/-- The supremum over the window is bounded by the two one-sided maxima at slope 0. -/
lemma window_le (m : ℕ) (P : Profile ℝ) :
    (⨆ j : Finset.Icc (-(m:ℤ)) m, |P j|) ≤ posMax 0 m P + negMax 0 m P := by
  haveI : Nonempty (Finset.Icc (-(m:ℤ)) m) := ⟨⟨0, by simp⟩⟩
  have hp0 : 0 ≤ posMax 0 m P :=
    (abs_nonneg _).trans (Finset.le_sup' (fun j : ℕ => |P j - 0 * j|)
      (Finset.mem_range.2 (Nat.succ_pos m)))
  have hn0 : 0 ≤ negMax 0 m P :=
    (abs_nonneg _).trans (Finset.le_sup' (fun j : ℕ => |P (-(j:ℤ)) - 0 * (-(j:ℝ))|)
      (Finset.mem_range.2 (Nat.succ_pos m)))
  refine ciSup_le fun ⟨j, hj⟩ => ?_
  obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.1 hj
  rcases le_or_gt 0 j with h | h
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h
    have hk : k ∈ Finset.range (m + 1) := Finset.mem_range.2 (by omega)
    have := Finset.le_sup' (fun j : ℕ => |P j - 0 * j|) hk
    simp only [zero_mul, sub_zero] at this
    show |P k| ≤ _
    unfold posMax
    simp only [zero_mul, sub_zero] at *
    linarith
  · obtain ⟨k, hk⟩ := Int.exists_eq_neg_ofNat h.le
    have hkm : k ∈ Finset.range (m + 1) := Finset.mem_range.2 (by omega)
    have := Finset.le_sup' (fun j : ℕ => |P (-(j:ℤ)) - 0 * (-(j:ℝ))|) hkm
    show |P j| ≤ _
    rw [hk]
    unfold negMax
    simp only [zero_mul, sub_zero] at *
    linarith

theorem invariance_of_lipschitz (hlip : ∀ x y, |X.speed x - X.speed y| ≤ |x - y|)
    (hna : NotInteriorAffine X.speed u) (hl : SlopeLimit X u ν) :
    SlopeInvariant X u ν ∧ SpatialMean ν := by
  haveI := hl.1
  obtain ⟨A, hA, hmean, hinv, hfwd, -⟩ := spatial_average hl
  have hA0 := slope_zero hl hna hlip hA hmean hinv hfwd
  obtain ⟨hEA, hspeed⟩ := slope_mean_zero hl hna hlip hA hmean hinv hfwd
  have hg0 : ∫ P, grad P 0 ∂ν = 0 := hmean ▸ hEA
  have hpart := slopeInvariant_partial X u ν hl
  -- the mean launch rate is the speed at every site
  have hq (y : ℤ) : ∫ P, q0At X u y P ∂ν = X.speed u := by
    have h := integral_comp_preserving (shiftBy_preserving hl y) (F := q0At X u 0)
      (q0At_continuous X u 0).aestronglyMeasurable
    simp only [q0At_shift] at h
    rw [h, q0_eq_speed hl hA hinv hfwd, hspeed]
  refine ⟨⟨fun i => ⟨(hpart.1 i).1, coord_mean_zero hl hg0 i, (hpart.1 i).2⟩,
    fun t ht => ⟨hpart.2 t ht, fun i => ⟨?_, ?_⟩⟩⟩, ?_, ?_⟩
  · exact (gain_integrable hl t i).sub (integrable_const _)
  · have h := meanGain_eq hl i ht
    unfold meanGain at h
    simp only [gain0] at h
    unfold currentAt
    rw [integral_sub (gain_integrable hl t i) (integrable_const _), integral_const]
    simp only [probReal_univ, one_smul]
    rw [h, hq i]
    ring
  -- SpatialMean
  · intro m
    refine Integrable.mono' ((posMax_integrable hl hA m).add (negMax_integrable X hl hA m))
      (Measurable.iSup fun (j : Finset.Icc (-(m:ℤ)) m) =>
        (continuous_abs.comp (continuous_apply (j : ℤ))).measurable).aestronglyMeasurable ?_
    filter_upwards [hA0] with P hP
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.iSup_nonneg fun _ => abs_nonneg _)]
    simp only [Pi.zero_apply] at hP
    simp only [Pi.add_apply, hP]
    exact window_le m P
  · have hlim := (posMax_tendsto hl hA hinv hfwd).add (negMax_tendsto hl hA hinv hfwd)
    rw [add_zero] at hlim
    refine squeeze_zero (fun m => div_nonneg
      (integral_nonneg fun P => Real.iSup_nonneg fun _ => abs_nonneg _) (Nat.cast_nonneg m))
      (fun m => ?_) hlim
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg m)
    rw [← integral_add (posMax_integrable hl hA m) (negMax_integrable X hl hA m)]
    refine integral_mono_ae ?_ ((posMax_integrable hl hA m).add (negMax_integrable X hl hA m)) ?_
    · refine Integrable.mono' ((posMax_integrable hl hA m).add (negMax_integrable X hl hA m))
        (Measurable.iSup fun (j : Finset.Icc (-(m:ℤ)) m) =>
        (continuous_abs.comp (continuous_apply (j : ℤ))).measurable).aestronglyMeasurable ?_
      filter_upwards [hA0] with P hP
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.iSup_nonneg fun _ => abs_nonneg _)]
      simp only [Pi.zero_apply] at hP
      simp only [Pi.add_apply, hP]
      exact window_le m P
    · filter_upwards [hA0] with P hP
      simp only [Pi.zero_apply] at hP
      simp only [Pi.add_apply, hP]
      exact window_le m P

/-- The invariance half of `LocalLimits` from the 1-Lipschitz bound. -/
theorem localLimitsInvariance_of_lipschitz.{w} (hlip : SpeedLipschitz.{w}) :
    LocalLimitsInvariance.{w} :=
  fun Ω _ X u hna ν hl => invariance_of_lipschitz (fun x y => hlip Ω X x y) hna hl

/-- `StationaryGradients` from the 1-Lipschitz bound. -/
theorem stationaryGradients_of_lipschitz.{w} (hlip : SpeedLipschitz.{w}) :
    StationaryGradients.{w} :=
  stationaryGradients_of_invariance (localLimitsInvariance_of_lipschitz hlip)

end TetrominoDeposition.Speed
