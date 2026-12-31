/-
Le Chen. The join J5c: what holds almost surely for a system and for almost all its
fillings in the cylinders of the grid. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.OptionsChainTarget
public import TetrominoDeposition.Exchange.OptionsCuts
public import TetrominoDeposition.Exchange.OptionsScales
public import TetrominoDeposition.Shells.LineInput.Product

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Exchange

open Cell (AxisZ)
open Cell.Chord (Film frames flags)
open Shells
open Shells.Count
open Shells.Variables

namespace Decent

variable {α : unitInterval} {ρ : Measure Film} [IsProbabilityMeasure ρ]

/-- What holds for almost every system holds for almost every filling of almost every system. -/
lemma filling (hρ : MarkedClocks α ρ frames flags) (lo hi : ℝ) (F : Set ℤ) {A : AxisZ → Prop}
    (hA : ∀ᵐ x ∂ρ.prod ρ, A (axis x)) :
    ∀ᵐ x ∂ρ.prod ρ, ∀ᵐ y ∂ρ.prod ρ, A (fillBox lo hi F (axis x) (axis y)) := by
  obtain ⟨Φ,hΦ,he⟩ := filmSwapSupply α ρ hρ lo hi F
  refine Measure.ae_ae_of_ae_prod (p := fun w : (Film × Film) × (Film × Film) =>
    A (fillBox lo hi F (axis w.1) (axis w.2))) ?_
  filter_upwards [(measurePreserving_fst.comp hΦ).quasiMeasurePreserving.ae hA,he] with w h₁ h₂
  have h₃ : axis (Φ w).1 = fillBox lo hi F (axis w.1) (axis w.2) := congrArg Prod.fst h₂
  rw [← h₃]
  exact h₁

lemma calm_ae (hρ : MarkedClocks α ρ frames flags) (S : Scales) (H : ℝ) (l : Ordered.Offers)
    (hH : ∀ᵐ x ∂ρ.prod ρ, Reached H (axis x) (rewards l)) (j : ℕ) (a : ℤ × ℤ) :
    ∀ᵐ x ∂ρ.prod ρ, Calm S H l j a (axis x) := by
  obtain ⟨Ψ,-,eΨ⟩ := film_shift hρ (gridTime (radius j) a - 3*radius j)
    (gridSite S (radius j) a)
  filter_upwards [LineInput.stored_pair hρ,hH,
    Cuts.still hρ (gridTime (radius j) a - 15*radius j),eΨ] with x h₁ h₂ h₃ h₄
  exact ⟨h₁.1,h₁.2,h₂,h₃,_,h₄.1,fun t i e => (h₄.2 t i e).symm⟩

end Decent

theorem decentSupply : DecentSupply := by
  classical
  intro α ρ _ hρ S f D H l G hS hD hH
  have safe : ∀ᵐ x ∂ρ.prod ρ, ∀ᵐ y ∂ρ.prod ρ, Safe (axis x) (axis y) :=
    Measure.ae_ae_of_ae_prod (safe_ae hρ)
  refine ae_all_iff.mpr fun j => ae_all_iff.mpr fun a => ?_
  by_cases hj : S.t₀ ≤ radius j
  swap
  · exact .of_forall fun _ h => absurd h hj
  have hr : 0 < radius j := zero_lt_one.trans_le (hS.t₀_ge.trans hj)
  have hW : 0 < S.W (radius j) := pow_pos (hS.pos _ hr) 2
  have hW6 : S.W (6*radius j) ≤ 6*S.W (radius j) := by
    have := width_ratio hS hj (show radius j ≤ 6*radius j by linarith)
    rwa [mul_div_cancel_right₀ _ hr.ne'] at this
  have hl : (cylinders S D).lo j a ≤ (cylinders S D).hi j a := by
    change gridTime (radius j) a - 6*radius j ≤ gridTime (radius j) a + 6*radius j
    linarith
  have calm := Decent.calm_ae hρ S H l hH j a
  filter_upwards [calm,Decent.filling hρ ((cylinders S D).lo j a) ((cylinders S D).hi j a)
    ((cylinders S D).sites j a) calm,safe] with x h₁ h₂ h₃ _
  refine ⟨h₁,?_⟩
  filter_upwards [h₂,h₃] with y k₂ k₃
  refine ⟨k₂,fun t z hz => ?_,fun hG => iff_of_eq (hG _ _ k₂.regular k₃.right ?_)⟩
  · rw [renew,fill_launch hl _ k₃,ite_eq_right fun k => hz ⟨k.1.mem,k.2⟩]
  · intro t ht z hz
    rw [renew,fill_launch hl _ k₃,ite_eq_left]
    obtain ⟨t₁,t₂⟩ := ht
    change gridTime (radius j) a - 3*radius j ≤ t at t₁
    change t ≤ gridTime (radius j) a - 3*radius j + 6*radius j at t₂
    change |(z.1:ℝ) - gridSite S (radius j) a| ≤ 4*S.W (6*radius j) at hz
    refine ⟨inSpan_of ⟨?_,?_⟩,?_⟩
    · change gridTime (radius j) a - 6*radius j < t
      linarith
    · change t < gridTime (radius j) a + 6*radius j
      linarith
    · change |(z.1:ℝ) - gridSite S (radius j) a| ≤ D*S.W (radius j)
      nlinarith

end TetrominoDeposition.Exchange
