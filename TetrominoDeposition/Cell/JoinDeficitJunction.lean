/-
Le Chen. The bias at two durations. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.JoinDeficitIntegrate
public import TetrominoDeposition.Cell.FreshExtensionClosure
public import TetrominoDeposition.Cell.JunctionClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace JoinDeficit

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {α : unitInterval}
  {g : ℝ → ℝ} {h : TailParameters} {T d s L : Time}
  {a u ν e θ C J A B D S X η q : ℝ}

lemma join (hc : MarkedClocks α ρ frames flags)
    (hθ : 0 < θ) (hh : θ*(1+2*J) ≤ 1/200)
    (hr : 1/2 ≤ 1-e-2*θ) (hr' : 1-e-2*θ ≤ 1)
    (ht : d+s = T) (hs : 0 ≤ S)
    (he : e*((T:ℝ)*g u) ≤ S/200) (hb : B ≤ S/200)
    (G U V : Film → ℝ)
    (hi : Integrable G ρ) (hj : Integrable U ρ) (hk : Integrable V ρ)
    (hj' : (∫ f, U f ∂ρ) ≤ J*S) (hk' : (∫ f, V f ∂ρ) ≤ S/200) (W : ℝ) :
    let F := scoreFromZero frames (marks ∘ flags) .output u
    let m := ∫ f, F 0 T f ∂ρ
    (∫ f, G f ∂ρ) = m → 0 ≤ (T:ℝ)*g u - m →
    (∀ᵐ f ∂ρ, 0 ≤ U f ∧
      (∃ x p, optimalSplit (frames f) (marks (flags f)) u d T x p) ∧
      ∀ x p, optimalSplit (frames f) (marks (flags f)) u d T x p →
        p ≤ G f ∧ S/2*(|(x:ℝ)-ν*T|/W) ≤ U f+F x d f-(d:ℝ)*g u) →
    (∀ᵐ f ∂ρ, 0 ≤ V f ∧ ∀ x : ℤ,
      (1-e)*(F x d f+(s:ℝ)*g u) ≤ m+B+θ*S*(1+|(x:ℝ)-ν*T|/W)+V f) →
    2*((T:ℝ)*g u-m) ≤ ((d+T:Time):ℝ)*g u - (∫ f, F 0 (d+T) f ∂ρ) + S/20 := by
  intro F m hg hm hu hv
  rw [NNReal.coe_add]
  refine finish hr hr' hs hm ?_
  refine integrate (d:=(d:ℝ)) (Competition.score_int hc (d+T) 0 u)
    hi hj hk hg hj' hk' hθ hh hs he hb ?_
  filter_upwards [hu,hv] with f hf hf'
  obtain ⟨x,p,hp⟩ := hf.2.1
  obtain ⟨hg',hj''⟩ := hf.2.2 x p hp
  have heq : F 0 (d+T) f = F x d f+p := hp.2
  have h := absorb hθ (by linarith only [hr] : 0 ≤ 1-e-2*θ) heq hg' hj'' (hf'.2 x)
  rw [show (d:ℝ)+s = T by rw [← NNReal.coe_add,ht]] at h
  exact h

end JoinDeficit

end TetrominoDeposition.Cell
