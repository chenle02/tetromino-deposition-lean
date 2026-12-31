/-
Le Chen. T:sh-order, I13 R4. L:sh-i13. Uniformity in the clock space follows by
minimizing over finitely many fixed radii. Adapted from Exchange.OptionsFail. Book, Chapter
20.
-/
module

public import TetrominoDeposition.Sh.UprightRefillProofSmaller
public import TetrominoDeposition.Shells.Variables.ScaleRatios

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function ProbabilityTheory
open scoped NNReal ENNReal Classical Topology

namespace TetrominoDeposition.Sh.Upright.Refill.ExteriorPrice

open Graphical (Counts good regular ring Clocks Time)
open Shells Anchor Exchange Cuts CuttingPlanarity
open Shells.Variables (Scales radius)
universe u v
open Exchange.FailBox (window_mono)

def Calibrated (S : Scales) (D τ ω l p r : ℝ) : Prop :=
  ∀ u : ℝ, ∀ y : ℤ, ∀ m : ℕ, ∀ ends : Fin m → ℤ × ℤ, Bands.UnderClocks.{u} fun μ =>
    Covers μ (u-6*r) (12*r) y (D*S.W r) ((D-1)*S.W r)
      (2*p*S.B r) (ω*S.W r) (l*r) τ ends

lemma calibrate {S : Scales} {v : ℝ → ℝ} (hS : S.Physical v) (hI : Cylinder.Inside.{u} S)
    {D τ ω l : ℝ} (hD : 1 < D) (hτ : 0 < τ) (hω : 0 < ω) (hl : 0 < l) (hl2 : l < 12) :
    ∃ p : ℝ, 0 < p ∧ p ≤ 1 ∧ ∀ᶠ r : ℝ in atTop, Calibrated.{u} S D τ ω l p r := by
  have hβ : l/12 ∈ Ioo (0:ℝ) 1 := ⟨by positivity,by linarith⟩
  let I := Finset.range (⌊48*D⌋₊+1)
  have h1 : ∀ k : ℕ, ∃ σ : ℝ, 0 < σ ∧ (1/24 < (k:ℝ)/48 → ∀ᶠ t : ℝ in atTop, ∀ a : ℝ, ∀ y : ℤ,
      ∀ m : ℕ, ∀ ends : Fin m → ℤ × ℤ, Bands.UnderClocks.{u} fun μ => Cylinder.LocalBound μ a t y ((k:ℝ)/48*S.W t)
        (((k:ℝ)/48-1/24)*S.W t) (σ*S.B t) (ω/12*S.W t) (l/12*t) τ ends) := by
    intro k
    by_cases hk : 1/24 < (k:ℝ)/48
    · obtain ⟨σ,h,h'⟩ := hI (k/48) (1/24) (l/12) τ (ω/12) (by norm_num) hk hβ hτ (by positivity)
      exact ⟨σ,h,fun _ => h'⟩
    · exact ⟨1,one_pos,fun h => absurd h hk⟩
  choose σ hσ hP using h1
  have hI0 : I.Nonempty := ⟨0,by simp [I]⟩
  obtain ⟨k₀,hk₀,hmin⟩ := I.exists_min_image σ hI0
  refine ⟨min 1 (σ k₀/2),lt_min one_pos (half_pos (hσ _)),min_le_left _ _,?_⟩
  have h2 : ∀ᶠ t : ℝ in atTop, ∀ k ∈ I, 1/24 < (k:ℝ)/48 → ∀ a : ℝ, ∀ y : ℤ,
      ∀ m : ℕ, ∀ ends : Fin m → ℤ × ℤ, Bands.UnderClocks.{u} fun μ => Cylinder.LocalBound μ a t y ((k:ℝ)/48*S.W t)
        (((k:ℝ)/48-1/24)*S.W t) (σ k*S.B t) (ω/12*S.W t) (l/12*t) τ ends := by
    refine (Filter.eventually_all_finset I).mpr fun k _ => ?_
    by_cases hk : 1/24 < (k:ℝ)/48
    · exact (hP k hk).mono fun t ht _ => ht
    · exact Eventually.of_forall fun t h => absurd h hk
  have h3 : Tendsto (fun r : ℝ => 12*r) atTop atTop := tendsto_id.const_mul_atTop (by norm_num)
  filter_upwards [h3.eventually h2,eventually_ge_atTop S.t₀] with r hr hr0 u y m ends Ω _ P _ N hN
  have hpos : 0 < r := zero_lt_one.trans_le (hS.t₀_ge.trans hr0)
  have hle : r ≤ 12*r := by linarith
  have hW : 0 < S.W r := pow_pos (hS.pos r hpos) 2
  have hW2 : 0 < S.W (12*r) := hW.trans_le (hS.W_mono hpos hle)
  have hW3 : S.W (12*r) ≤ 12*S.W r := by
    have := hS.upperWidth hr0 hle
    rwa [mul_div_cancel_right₀ _ hpos.ne'] at this
  obtain ⟨k,hk,hk1,hk2,hk3⟩ := Exchange.FailBox.mesh (s := S.W r/S.W (12*r)) hD
    (by rw [le_div_iff₀ hW2]; linarith) ((div_le_one hW2).mpr (hS.W_mono hpos hle))
  rw [← mul_div_assoc,le_div_iff₀ hW2] at hk2
  rw [← mul_div_assoc,div_le_iff₀ hW2] at hk3
  have hB : S.B r ≤ S.B (12*r) := hS.mono hpos (hpos.trans_le hle) hle
  have hB0 := hS.pos r hpos
  have hb : 2*min 1 (σ k₀/2)*S.B r ≤ σ k*S.B (12*r) := by
    have e1 : 2*min 1 (σ k₀/2) ≤ σ k := by
      linarith [min_le_right 1 (σ k₀/2),hmin k hk]
    exact mul_le_mul e1 hB hB0.le (hσ k).le
  obtain ⟨A,hA,hfail,hloc,hbound,-⟩ := hr k hk hk1 (u-6*r) y m ends Ω P N hN
  have hl3 : l/12*(12*r) = l*r := by ring
  rw [hl3] at hfail
  refine ⟨A,hA,fun X hX q hq => (hfail X hX q).mpr ?_,fun q X Y hX hY hXY => ?_,hbound⟩
  · refine fail_sub hk2 hk3 ?_ hb ?_ hq
    · exact mul_le_mul_of_nonneg_right (by linarith) hW2.le
    · calc ω/12*S.W (12*r) ≤ ω/12*(12*S.W r) := by gcongr
        _ = ω*S.W r := by ring
  · exact hloc q X Y hX hY fun t ht z hz => hXY t ht z (window_mono hk2 hz)

end TetrominoDeposition.Sh.Upright.Refill.ExteriorPrice
