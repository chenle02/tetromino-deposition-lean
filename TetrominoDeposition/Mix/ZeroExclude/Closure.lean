/-
Le Chen. `ZeroStationary` gives `ZeroExclusion`: at the Brownian endpoint every affine
interval of the speed lies in an affine ray. Book, Chapter 14, P:power-strict.
-/
module

public import TetrominoDeposition.Mix.ZeroExclude.Lists
public import TetrominoDeposition.Mix.ZeroStationaryTarget
public import TetrominoDeposition.Mix.ZeroShape
public import TetrominoDeposition.Speed.RaysAssembly.Endpoints
public import Mathlib.Analysis.Convex.Continuous

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Mix

namespace ZeroExclude

open Graphical ZeroTails ZeroRays

universe u

/-- An affine interval in no affine ray has a piece about its middle, with both ends finite and
interior to no affine interval. -/
theorem piece_of_failure {g : ℝ → ℝ} (hc : Continuous g) (hf : ¬ Speed.AffineRays g) :
    ∃ l r b ν h : ℝ, Piece g l r b ν h ∧ Speed.NotInteriorAffine g l ∧
      Speed.NotInteriorAffine g r := by
  obtain ⟨l,r,ν,c,hlr,he,hl,hr⟩ := Speed.finiteEndpoints g hc hf
  have hm : min ((r-l)/2) 1 ≤ (r-l)/2 := min_le_left _ _
  refine ⟨l,r,(l+r)/2,ν,min ((r-l)/2) 1,⟨lt_min (by linarith) one_pos,min_le_right _ _,
    by linarith,by linarith,fun e h => ?_⟩,hl,hr⟩
  rw [he e h,he ((l+r)/2) ⟨by linarith,by linarith⟩]
  ring

/-- The speed at α = 0 is continuous. -/
lemma speed_cont {g : ℝ → ℝ} (hg : ScoreSpeed.{u} 0 g) : Continuous g :=
  continuousOn_univ.mp ((ZeroShape.speed_shape hg).1.continuousOn isOpen_univ)

/-- A slope between two others is their average with weights. -/
lemma weights {x y z : ℝ} (hx : x < 0) (hy : 0 < y) (h₁ : x ≤ z) (h₂ : z ≤ y) :
    ∃ l : ℝ, 0 ≤ l ∧ l ≤ 1 ∧ l * x + (1 - l) * y = z := by
  have hd : 0 < y - x := by linarith
  refine ⟨(y - z) / (y - x),div_nonneg (by linarith) hd.le,(div_le_one hd).mpr (by linarith),?_⟩
  field_simp
  ring

end ZeroExclude

open ZeroExclude ZeroRays

universe u

/-- **P:power-strict (b) at α = 0, from the stationary laws.** -/
theorem zeroExclusion_of (stat : ZeroStationary.{u}) : ZeroExclusion.{u} := by
  intro g hg face
  by_contra hf
  obtain ⟨l,r,b,ν,η,w,hl,hr⟩ := piece_of_failure (speed_cont hg) hf
  obtain ⟨S,_,P,_,N,W,h⟩ := Frac.brownian_exists.{u}
  obtain ⟨ht,hp⟩ := face S P N W h l r b ν η w
  obtain ⟨grad,laws⟩ := stat g hg S P N W h
  have hη := w.pos
  have hlr : l ≤ r := by linarith [w.left, w.right]
  have line (θ : ℝ) (hθ : |θ| ≤ η) : g (b + θ) = g b + ν * θ := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp hθ
    rw [w.line _ ⟨by linarith [w.left],by linarith [w.right]⟩]
    ring
  obtain ⟨μ,hμ⟩ := (laws l).1
  obtain ⟨μ',hμ'⟩ := (laws r).1
  have := hμ.1
  have := hμ'.1
  obtain ⟨inv,sm⟩ := (laws l).2 hl μ hμ
  obtain ⟨inv',sm'⟩ := (laws r).2 hr μ' hμ'
  have e := potential_end h inv sm hμ.2.1 (w.line l ⟨le_rfl,hlr⟩)
  have e' := potential_end h inv' sm' hμ'.2.1 (w.line r ⟨hlr,le_rfl⟩)
  have dl : l - b < 0 := by linarith [w.left]
  have dr : 0 < r - b := by linarith [w.right]
  obtain ⟨c₁,h₁,h₁',s₁⟩ := weights (z := η / 4) dl dr (by linarith) (by linarith [w.right])
  obtain ⟨c₂,h₂,h₂',s₂⟩ := weights (z := -(η / 4)) dl dr (by linarith [w.left]) (by linarith)
  have pot := e.combine e' h₁ h₁'
  have pot' := e.combine e' h₂ h₂'
  rw [s₁] at pot
  rw [s₂] at pot'
  have dear (A ε δ : ℝ) (hA : 0 ≤ A) (hε : 0 < ε) (hδ : 0 < δ) :=
    cost h hη ht hp line pot pot' hA hε hδ
  have G : 0 ≤ 4 * g b + 2 * |b| :=
    (integral_nonneg fun _ => abs_nonneg _).trans (grad b 0 le_rfl 0).2
  exact no_piece h hη hp dear
    (point h hη ht hp dear G fun T i => grad b T T.2 i)

end TetrominoDeposition.Mix
