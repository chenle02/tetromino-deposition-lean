/-
Le Chen. Proof of L:mix-many: the old field of almost every sample is
ready at every mesh point, before and after new clocks.
-/
module

public import TetrominoDeposition.Mix.Many.Chain
public import TetrominoDeposition.Mix.Many.Fields
import TetrominoDeposition.Exchange.OptionsMany
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace TetrominoDeposition.Mix.Many

open Ages (Diagram)
open Cell (AxisZ)
open Cell.Chord (Film frames flags)
open Exchange
open Shells
open Shells.Variables (radius indices)

variable {S : Type*} [MeasurableSpace S] (X : Diagram S)

lemma usual_quiet {N : ℝ} (hN : 0 ≤ N) (l : Ordered.Offers) (s u : ℝ) :
    Usual X (Quiet N l s u) := by
  intro ρ _ hρ
  filter_upwards [usual_axis X ρ hρ,Exchange.Many.reached_film hρ hN l,
    usual_still X (u-15*s) ρ hρ,usual_still X (u-6*s) ρ hρ,usual_still X (u+6*s) ρ hρ,
    usual_still X (u+9*s) ρ hρ] with x h1 h2 h3 h4 h5 h6
  refine ⟨h1.1,h1.2,h2,fun T hT => ?_⟩
  rcases hT with rfl | rfl | rfl | rfl
  exacts [h3,h4,h5,h6]

/-- **The old field is ready** for almost every pair of samples. -/
theorem ready_ae {A : ℝ → ℝ} {D N : ℝ} (hN : 0 ≤ N) (hD : 24 ≤ D) (l : Ordered.Offers)
    {G : ℝ → Count.Centre → Set AxisZ} {J : Finset ℕ}
    (hA : ∀ j ∈ J, A (6*radius j)^2 ≤ 6*A (radius j)^2)
    (hG : ∀ j ∈ J, Count.Tests (filmLaw X) (6*(radius j/X.α)) (A (6*radius j)^2) (1/10)
      (G (radius j)))
    {ψ : S × S → AxisZ}
    (hψ : ∀ P : AxisZ → Prop, Usual X P → (∀ᵐ w ∂X.law.prod X.law, P (ψ w)) ∧
      ∀ (lo hi : ℝ) (F : Set ℤ), ∀ᵐ w ∂X.law.prod X.law, ∀ᵐ w' ∂X.law.prod X.law,
        P (fillBox lo hi F (ψ w) (film X w'))) :
    ∀ᵐ w ∂X.law.prod X.law, Ready X A D N l G J (ψ w) := by
  refine (ae_ball_iff J.countable_toSet).mpr fun j hj => ae_all_iff.mpr fun a => ?_
  have hs : 0 < radius j/X.α := div_pos (by unfold radius; positivity) X.pos
  have hl : (tubes X A D).lo j a ≤ (tubes X A D).hi j a := by
    change gridTime (radius j/X.α) a - 6*(radius j/X.α) ≤ gridTime (radius j/X.α) a +
      6*(radius j/X.α)
    linarith
  obtain ⟨h1,h2⟩ := hψ _ (usual_quiet X hN l (radius j/X.α) (gridTime (radius j/X.α) a))
  filter_upwards [h1,h2 ((tubes X A D).lo j a) ((tubes X A D).hi j a) ((tubes X A D).sites j a)]
    with w k1 k2
  refine ⟨k1,?_⟩
  filter_upwards [k2,safe_fixed (X := X) k1.regular (film_axis_regular X)
    (fun t => film_still X t)] with w' m1 m2
  refine ⟨m1,fun t z hz => ?_,iff_of_eq ((hG j hj _).2.1 _ _ m1.regular m2.right ?_)⟩
  · rw [refill,fill_launch hl _ m2,ite_eq_right fun k => hz ⟨k.1.mem,k.2⟩]
  · intro t ht z hz
    rw [refill,fill_launch hl _ m2,ite_eq_left]
    obtain ⟨t₁,t₂⟩ := ht
    change gridTime (radius j/X.α) a - 3*(radius j/X.α) ≤ t at t₁
    change t ≤ gridTime (radius j/X.α) a - 3*(radius j/X.α) + 6*(radius j/X.α) at t₂
    change |(z.1:ℝ) - meshPlace (A (radius j)^2) a| ≤ 4*A (6*radius j)^2 at hz
    refine ⟨inSpan_of ⟨?_,?_⟩,?_⟩
    · change gridTime (radius j/X.α) a - 6*(radius j/X.α) < t
      linarith
    · change t < gridTime (radius j/X.α) a + 6*(radius j/X.α)
      linarith
    · change |(z.1:ℝ) - meshPlace (A (radius j)^2) a| ≤ D*A (radius j)^2
      nlinarith [hA j hj,sq_nonneg (A (radius j))]

end TetrominoDeposition.Mix.Many
