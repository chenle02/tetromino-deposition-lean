/-
Le Chen. The inputs of the ages chain with constants common to all
fractions 0 < α ≤ 1, from the uniform modulus (A4) and the uniform curvature (F5); every other
input is already proved. With F7 this gives the uniform gap from these two statements alone.
Book, Chapter 14.
-/
module

public import TetrominoDeposition.Mix.AgesGap
public import TetrominoDeposition.Mix.ModulusTarget
public import TetrominoDeposition.Mix.LogTarget
public import TetrominoDeposition.Mix.ScoreTarget
public import TetrominoDeposition.Ages.NoiseProof
import TetrominoDeposition.Ages.KernelProof
import TetrominoDeposition.Ages.ScoreSupplyQuantileClosure
import TetrominoDeposition.Cell.CommonStationaryClosure
import TetrominoDeposition.Mix.LogClosure
import TetrominoDeposition.Mix.ScoreBias
import TetrominoDeposition.Mix.ScoreUniform
import TetrominoDeposition.Speed.GradientMoment
import TetrominoDeposition.Speed.GradientSubadd
import TetrominoDeposition.Speed.LipschitzFromReach
import TetrominoDeposition.Speed.RandomSlopeZero
import TetrominoDeposition.Speed.StrictClauses

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Mix.AgesAll

open Ages Ages.Diagram Graphical Cell TetrominoDeposition.Ages.Noise

universe v

/-- The noise input with J = 16 at every fraction; the proof is that of `Ages.noiseSupply`. -/
lemma noise_sixteen (h : LineInput.{v}) {Ω : Type v} [MeasurableSpace Ω] (X : Diagram Ω) :
    X.NoiseInput 16 := by
  intro D hD x hx τ
  have hτ : 0 < τ := by
    change 0 < 16 * D
    linarith
  set T := X.physical τ
  set m := x.natAbs
  set f := Diagram.pathTo x
  have hinj : ∀ j ≤ m, ∀ k ≤ m, f j = f k → j = k := fun j _ k _ => Diagram.pathTo_inj x j k
  let W : Ω → ℝ := fun ω => X.d * (Noise.along (X.supported ω) (X.sticky ω) f T T m : ℝ) -
    X.drift * τ
  have hW := X.noise_memLp f T m (X.drift * τ)
  have hΦ : Measurable fun p : Graphical.Counts × Graphical.Counts =>
      X.d * (Noise.along p.2 p.1 f T T m : ℝ) - X.drift * τ :=
    ((measurable_from_top.comp (Noise.measurable_along measurable_snd measurable_fst
      measurable_const f T m)).const_mul X.d).sub measurable_const
  have hpt (e : Graphical.Counts) (ω : Ω) :
      X.d * (Noise.along (X.supported ω) e f T T m : ℝ) - X.drift * τ =
        X.d * ((Noise.along (X.supported ω) e f T T m : ℝ) - (1 - (X.α:ℝ)) * T) := by
    rw [mul_sub, X.drift_physical hτ.le]
  refine ⟨{e | 0 < Noise.top e f T T m},
    measurableSet_lt measurable_const (Noise.measurable_top measurable_id measurable_const f T m),
    X.reach_prob hD hx, W, hW.integrable one_le_two, hW.integrable_sq, fun U hU => ⟨?_, ?_⟩,
    X.noise_score h τ x⟩
  · have := X.noise_fubini hΦ (c := 0) (fun e => by
      obtain ⟨i1, -, a1, -⟩ := X.along_moments e f m hinj T
      simp only [hpt]
      rw [integral_const_mul, a1, mul_zero]) (hW.integrable one_le_two) hU
    rw [zero_mul] at this
    exact this
  · have := X.noise_fubini (hΦ.pow_const 2) (c := (1 - (X.α:ℝ)) * τ) (fun e => by
      obtain ⟨-, -, -, a2⟩ := X.along_moments e f m hinj T
      simp only [hpt, mul_pow]
      rw [integral_const_mul, a2, X.d_sq, X.physical_coe hτ.le]
      field_simp [X.pos.ne']) hW.integrable_sq hU
    have key : (∫ ω in X.sticky ⁻¹' U, (W ω)^2 ∂X.law) =
        (1 - (X.α:ℝ)) * τ * X.law.real (X.sticky ⁻¹' U) := this
    change (∫ ω in X.sticky ⁻¹' U, (W ω)^2 ∂X.law) ≤ τ * X.law.real (X.sticky ⁻¹' U)
    rw [key]
    have h1 : 0 ≤ X.law.real (X.sticky ⁻¹' U) := measureReal_nonneg
    have h2 : (0:ℝ) ≤ X.α := X.pos.le
    nlinarith [mul_nonneg (mul_nonneg h2 hτ.le) h1]

/-- The gradient input on [-1/4,1/4] with one constant. -/
lemma gradient_input : ∃ G : ℝ, 0 < G ∧ AllFractions.{v} fun X => X.GradientInput (1/4) G := by
  obtain ⟨_,_,hL⟩ := uniformScore.{v} 0 le_rfl
  refine ⟨4*(1+8*(Real.exp 1+1))+2,by positivity,fun Ω _ X u hu =>
    ⟨fun t ht => ?_,fun T hT t ht s hs => (Speed.ageContraction.{v} Ω X u T t s hT ht hs).2.2⟩⟩
  obtain ⟨h₁,h₂⟩ := Speed.gradientMoment.{v} Ω X u t ht
  have h₃ := (abs_le.1 (Speed.speedLipschitz.{v} Ω X u 0)).2
  rw [sub_zero] at h₃
  have h₄ := (hL Ω X).2.2.2.2.2
  exact ⟨h₁,h₂.trans (by linarith)⟩

/-- A convex function with a positive second difference at every step inside [-H,H] is strictly
convex there. -/
lemma strict_of_midpoint {g : ℝ → ℝ} {H : ℝ} (hg : ConvexOn ℝ univ g)
    (hs : ∀ h : ℝ, 0 < h → ∀ u : ℝ, |u| ≤ H-h → 0 < (g (u+h)+g (u-h))/2-g u) :
    StrictConvexOn ℝ (Icc (-H) H) g := by
  refine strictConvexOn_of_slope_strict_mono_adjacent (convex_Icc _ _) ?_
  intro x y z hx hz hxy hyz
  let h := min (y-x) (z-y)
  have hh : 0 < h := lt_min (sub_pos.mpr hxy) (sub_pos.mpr hyz)
  have h₁ : h ≤ y-x := min_le_left _ _
  have h₂ : h ≤ z-y := min_le_right _ _
  have hm := hs h hh y (abs_le.mpr ⟨by linarith only [h₁,hx.1],by linarith only [h₂,hz.2]⟩)
  have hl := hg.secant_mono (mem_univ y) (mem_univ x) (mem_univ (y-h)) hxy.ne
    (by linarith only [hh] : y-h < y).ne (by linarith only [h₁])
  have hr := hg.secant_mono (mem_univ y) (mem_univ (y+h)) (mem_univ z)
    (by linarith only [hh] : y < y+h).ne' hyz.ne' (by linarith only [h₂])
  rw [← neg_div_neg_eq,neg_sub,neg_sub] at hl
  rw [← neg_div_neg_eq (g (y-h)-g y),neg_sub,neg_sub,sub_sub_cancel] at hl
  rw [add_sub_cancel_left] at hr
  refine hl.trans_lt (lt_of_lt_of_le ?_ hr)
  exact div_lt_div_of_pos_right (by linarith only [hm]) hh

/-- The flat growth of F2, in the form that the ages chain reads. -/
lemma flat_input : UniformFlatInput.{v} := by
  obtain ⟨c,s₀,hc,hs,h⟩ := uniformLog.{v}
  refine ⟨c,s₀,hc,hs,fun Ω _ X => ⟨stationaryInputs Ω X,fun t ht => ?_⟩⟩
  have hl : 0 < Real.log (2+t) := Real.log_pos (by linarith only [ht,hs])
  refine le_trans ?_ (h Ω X t 0 ht).1
  have hq : 1/Real.log (2+t)^2 ≤ √(logGain X.α t) := by
    refine Real.le_sqrt_of_sq_le ?_
    unfold logGain
    have h₁ : 0 ≤ (X.α:ℝ)/Real.log (2+t) := div_nonneg X.pos.le hl.le
    have h₂ : (1/Real.log (2+t)^2)^2 = 1/Real.log (2+t)^4 := by field_simp
    rw [h₂]
    exact le_add_of_nonneg_left h₁
  have hp : 0 ≤ c*t^((1:ℝ)/4) :=
    mul_nonneg hc.le (Real.rpow_nonneg (by linarith only [ht,hs]) _)
  have := mul_le_mul_of_nonneg_left hq hp
  rwa [mul_one_div] at this

/-- **The inputs of the ages chain from A4 and F5.** -/
theorem age_inputs (hm : UniformModulus.{v}) (hk : UniformCurvature.{v}) :
    ∃ a ∈ Ioc (0:ℝ) (1/4), ∃ γ : ℝ, UniformAgeInput.{v} a γ ∧ CurvatureBand.{v} a := by
  obtain ⟨A,γ,B,hA,_,hB,hmod⟩ := hm
  obtain ⟨H,hH,hcur⟩ := id hk
  obtain ⟨H',hH',hband⟩ := curvature_band hk
  let a := min (min A H) (min (2*H') 1)/4
  have h₀ : 0 < a := by unfold a; positivity
  have h₄ : 4*a = min (min A H) (min (2*H') 1) := by unfold a; ring
  have hA' : 4*a ≤ A := h₄.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hH₁ : 4*a ≤ H := h₄.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hH₂ : 4*a ≤ 2*H' := h₄.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have h₁ : 4*a ≤ 1 := h₄.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have ha : a ≤ 1/4 := by linarith only [h₁]
  obtain ⟨c,C,hc,hC,hs⟩ := uniformScoreBounds.{v} a h₀
  obtain ⟨G,hG,hgrad⟩ := gradient_input.{v}
  obtain ⟨_,_,hL⟩ := uniformScore.{v} 0 le_rfl
  have hl := Speed.lineInput.{v}
  let S := 1+8*(Real.exp 1+1)
  have hS : 0 < S := by unfold S; positivity
  refine ⟨a,⟨h₀,ha⟩,γ,⟨⟨hl,c,C,hc,hC,fun Ω _ X => ⟨kernelSupply.{v} X.α hl Ω X rfl,
    quantilesSupply.{v} Ω X a c C hc hC (hs Ω X),hs Ω X⟩⟩,B+G+S,16,by positivity,by norm_num,
    fun Ω _ X => ⟨noise_sixteen hl X,?_,?_⟩⟩,hband a (by linarith only [hH₂])⟩
  · have hx := Speed.speed_convex X
    refine ⟨hx,?_,Speed.speed_even X,Speed.speedLipschitz.{v} Ω X,
      ((hL Ω X).2.2.2.2.2).trans (by linarith only [hB,hG]),fun u hu =>
        ⟨(hmod Ω X u (hu.trans hA')).1,fun w hw =>
          ((hmod Ω X u (hu.trans hA')).2 w (hw.trans hA')).trans
            (mul_le_mul_of_nonneg_right (by linarith only [hG,hS])
              (Real.rpow_nonneg (abs_nonneg _) _))⟩⟩
    rw [neg_mul]
    refine (strict_of_midpoint hx (H := H) fun h hh u hu => ?_).subset
      (Icc_subset_Icc (neg_le_neg hH₁) hH₁) (convex_Icc _ _)
    have hh' : h ≤ H := by linarith only [hu,abs_nonneg u]
    obtain ⟨δ,hδ,hd⟩ := hcur h hh hh'
    exact hδ.trans_le (hd Ω X u hu)
  · intro u hu
    obtain ⟨h₂,h₃⟩ := hgrad Ω X u (hu.trans ha)
    exact ⟨fun t ht => ⟨(h₂ t ht).1,(h₂ t ht).2.trans (by linarith only [hB,hS])⟩,h₃⟩

/-- **F6 and F7: the uniform gap from the uniform modulus and the uniform curvature.** -/
theorem uniformGap_of_modulus (hm : UniformModulus.{v}) (hk : UniformCurvature.{v}) :
    UniformGap.{v} := by
  obtain ⟨a,ha,γ,hi,hκ⟩ := age_inputs hm hk
  exact uniformGap_of_ages ha hi hκ flat_input

end TetrominoDeposition.Mix.AgesAll
