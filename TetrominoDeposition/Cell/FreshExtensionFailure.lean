/-
Le Chen. The gain comparison on a fresh extension. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.FreshExtensionPath
public import TetrominoDeposition.Cell.FreshExtensionLoss

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace FreshExtension

variable {ρ : Measure Film} {α : unitInterval}
  {f z : Film} {x y j : ℤ} {d s T : Time} {g : ℝ → ℝ}
  {a u ν k X S W R θ A C m q ε η : ℝ}

def failureBound (ρ : Measure Film) (s : Time) (x y : ℤ) (g : ℝ → ℝ)
    (a S X ε q : ℝ) :=
  ∀ k : ℝ, 1 ≤ k → k ≤ X^((3:ℝ)/1000) →
    let D := joinFailure frames flags 0 s x y (bestValue g a s ((x:ℝ)-y) - 54*(k*S))
    NullMeasurableSet D ρ ∧ ρ.real D ≤ 4000*(1026000*k^(-1+ε))^q + X^(-10*q)

lemma extension_loss (hf : readyFilm f) (hz : ∀ᵐ z ∂ρ, readyFilm z)
    (ha : ∀ᵐ z ∂ρ, readyFilm (attachFilm d f z)) (ht : d+s = T)
    (hx : 1 ≤ X) (hs : 0 < S) (he : ε ≤ 1/2) (hq : 8000 ≤ q)
    (hl : tiltLoss g a s ((x:ℝ)-y) u ≤ S) (hb : failureBound ρ s x y g a S X ε q) :
    LossTail ρ (fun z => gain u y T (attachFilm d f z))
      (gain u x d f + (s:ℝ)*g u) S (X^((3:ℝ)/1000)) := by
  intro k hk hk'
  have hk₁ : 1 ≤ k := by linarith only [start_large,hk]
  obtain ⟨hd,hp⟩ := hb k hk₁ hk'
  refine ⟨_,hd,hp.trans (decay hx he hq hk hk'),?_⟩
  filter_upwards [hz,ha] with z hz' ha'
  intro h
  obtain ⟨j,hj,hr⟩ := not_not.mp h
  rw [zero_add] at hj
  have hh := append hf hz' ha' ht hj u
  unfold tiltLoss objective at hl
  linarith only [hl,hr,hh,mul_le_mul_of_nonneg_right hk₁ hs.le]

end FreshExtension

end TetrominoDeposition.Cell
