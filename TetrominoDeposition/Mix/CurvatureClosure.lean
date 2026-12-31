/-
Le Chen. The last step: `UniformCurvature` from the affine rays of the
speed at α = 0. The speed is continuous in the fraction and the slope (E3), and at every
fraction in [0,1] it is strictly convex on one common interval. The half second difference is
then positive on a compact set. Book, Chapter 14, P:power-strict.
-/
module

public import TetrominoDeposition.Mix.CurvatureTarget
public import TetrominoDeposition.Mix.OrderTarget
public import TetrominoDeposition.Mix.PowerTarget
public import TetrominoDeposition.Mix.ZeroRaysTarget
public import TetrominoDeposition.Mix.LowerScoresEveryTarget
import TetrominoDeposition.Mix.ZeroShape
import TetrominoDeposition.Mix.Frac.Speed
import TetrominoDeposition.Mix.SpeedBridge
import TetrominoDeposition.Cell.Bits
import TetrominoDeposition.Mix.ZeroTails.Closure
import TetrominoDeposition.Mix.UpperJoin
import TetrominoDeposition.Mix.PaySumClosure
import TetrominoDeposition.Mix.SingleJoin
import TetrominoDeposition.Speed.StrictFromRays
import TetrominoDeposition.Speed.StrictNearZeroClosure

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Mix

open Ages (Diagram)

universe u

/-- The affine rays of the speed at fraction zero, a hypothesis here. -/
theorem curvature_of_rays (hr : ∀ g : ℝ → ℝ, ScoreSpeed.{u} 0 g → Speed.AffineRays g)
    (hs : UniformStrict.{u}) : UniformCurvature.{u} := by
  obtain ⟨g,hg,cont⟩ := Frac.speedContinuous.{u}
  obtain ⟨ω,h0,h1,hω⟩ := hs
  have strict (α : unitInterval) : StrictConvexOn ℝ (Icc (-(ω / 2)) (ω / 2)) (g α) := by
    rcases eq_or_lt_of_le α.2.1 with e | hα
    · obtain rfl : α = 0 := Subtype.ext e.symm
      obtain ⟨conv,even,low,chord⟩ := ZeroShape.speed_shape (hg 0)
      have c := chord _ hω
      exact Speed.strict_of_rays conv even low (hr _ (hg 0)) (by linarith)
        (by linarith : ω / 2 < 1) (by linarith)
    · obtain ⟨S,i,P,hP,N,B,hm⟩ := Cell.bits_exist.{u} α
      let X : Diagram S := ⟨α,hα,P,hP,N,B,hm⟩
      have e : X.speed = g α := SpeedBridge.score_speed_at (hg α) X rfl
      have c := hω S X
      rw [← e]
      exact Speed.strict_of_rays (Speed.speed_convex X) (Speed.speed_even X) (Speed.abs_le_speed X)
        (Speed.affineRays α hα S X rfl) (by linarith) (by linarith : ω / 2 < 1) (by linarith)
  refine ⟨ω / 2,by linarith,fun h hh hH => ?_⟩
  let f (p : unitInterval × ℝ) : ℝ := (g p.1 (p.2 + h) + g p.1 (p.2 - h)) / 2 - g p.1 p.2
  have cf : Continuous f := by
    have c₁ : Continuous fun p : unitInterval × ℝ => g p.1 (p.2 + h) :=
      cont.comp (continuous_fst.prodMk (continuous_snd.add continuous_const))
    have c₂ : Continuous fun p : unitInterval × ℝ => g p.1 (p.2 - h) :=
      cont.comp (continuous_fst.prodMk (continuous_snd.sub continuous_const))
    exact ((c₁.add c₂).div_const 2).sub cont
  obtain ⟨p,hp,least⟩ := ((isCompact_univ (X := unitInterval)).prod
    (isCompact_Icc (a := -(ω / 2 - h)) (b := ω / 2 - h))).exists_isMinOn
      ⟨(0,0),mem_univ _,by constructor <;> linarith⟩ cf.continuousOn
  have pos : 0 < f p := by
    have m₁ : p.2 + h ∈ Icc (-(ω / 2)) (ω / 2) := ⟨by linarith [hp.2.1],by linarith [hp.2.2]⟩
    have m₂ : p.2 - h ∈ Icc (-(ω / 2)) (ω / 2) := ⟨by linarith [hp.2.1],by linarith [hp.2.2]⟩
    have := (strict p.1).2 m₁ m₂ (by linarith) (show (0 : ℝ) < 1 / 2 by norm_num)
      (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
    simp only [smul_eq_mul] at this
    rw [show 1 / 2 * (p.2 + h) + 1 / 2 * (p.2 - h) = p.2 by ring] at this
    simp only [f]; linarith
  refine ⟨f p,pos,fun S _ X u hu => ?_⟩
  have e : X.speed = g X.α := SpeedBridge.score_speed_at (hg X.α) X rfl
  have : f p ≤ f (X.α,u) := least ⟨mem_univ _,abs_le.mp hu⟩
  rw [Diagram.curvature, e]
  exact this

/-- The affine rays at α = 0 from their two parts, hypotheses here. `ZeroTails` is a theorem. -/
theorem zeroRays_of (hp : ZeroPaths.{u}) (hb : ZeroExclusion.{u}) (g : ℝ → ℝ)
    (hg : ScoreSpeed.{u} 0 g) : Speed.AffineRays g :=
  hb g hg fun S _ P _ N W hc l r b ν h hw =>
    have t := zeroTails g hg S P N W hc l r b ν h hw
    ⟨t,hp g hg S P N W hc l r b ν h hw t⟩

/-- `UniformCurvature` from the two parts of the rays at α = 0. -/
theorem curvature_of_zero (hp : ZeroPaths.{u}) (hb : ZeroExclusion.{u}) : UniformCurvature.{u} :=
  curvature_of_rays (zeroRays_of hp hb) (strict_from_pay paySum)

/-- **T:single-variance** from its three remaining inputs. -/
theorem single_of_zero (hp : ZeroPaths.{u}) (hb : ZeroExclusion.{u})
    (hl : LowerScoresSupplyEvery.{u}) : SingleVariance.{u} :=
  single_of_open (curvature_of_zero hp hb) hl

end TetrominoDeposition.Mix
