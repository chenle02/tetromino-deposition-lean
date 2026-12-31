/-
Le Chen. From a fixed chance of shortfall to a single doubling factor for the inverse
scale. Book, Chapter 20. No ratio with positive lower exponent is assumed.
-/
module

public import TetrominoDeposition.Sh.Duration.Uniform
public import TetrominoDeposition.Sh.Duration.Parameters
public import TetrominoDeposition.Sh.Duration.Contradiction
public import TetrominoDeposition.Sh.Duration.BandBounds
public import TetrominoDeposition.Sh.Duration.EndBounds

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Set

namespace TetrominoDeposition.Sh.Duration

open Graphical Cell.PhysicalScaleRatio
universe u

/-- A single clock realization suffices because the inverse scale is already
chosen. All the quantities up to L are chosen before the duration s. -/
lemma doubling {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} {v C c t₀ : ℝ} {b K : ℝ → ℝ} {l D t₁ : ℝ}
    (hN : Clocks P N) (hC : 0 < C) (hc : 0 < c) (htail : AnchorInverseTails P N v b C c t₀)
    (hK : ∀ q : ℝ, 1 ≤ q → 0 < K q) (hflat : AnchorFlatMoments.{u} K)
    (hl : 0 < l) (H : Heights.{u} b l D t₁) (hm : MeanBound.{u} v)
    (hb : Tendsto b atTop atTop) (hpos : ∀ s, 0 < s → 0 < b s)
    (hmon : StrictMonoOn b (Ioi 0)) :
    ∃ J t₂ : ℝ, 1 < J ∧ 1 ≤ t₂ ∧ ∀ s : ℝ, t₂ ≤ s → 2*b s < b (J*s) := by
  obtain ⟨δ,η,t₂,hδ,hη,ht₂,hcut,hshort⟩ :=
    penalty_shortfall hN hC hc htail hK hflat hl H hm hb
  let ε := min (η/4) (1/32)
  have he : 0 < ε := by unfold ε; positivity
  have heη : ε ≤ η := (min_le_left _ _).trans (by linarith)
  have he' : ε ≤ 1/32 := min_le_right _ _
  have hgap : 0 < 1/4 - 2*ε := by linarith
  obtain ⟨M,_,hend⟩ := end_bounds.{u} hC hc
  obtain ⟨MpP,_,hprefix⟩ := band_prefix.{u} hC hc he
  obtain ⟨k,hk,hkδ⟩ := choose_k hδ MpP M
  obtain ⟨Mp,_,hband⟩ := band_endpoint.{u} hC hc he hk
  obtain ⟨A,hA,hcost⟩ := choose_radius hgap MpP M Mp k
  obtain ⟨p,hp,hp₁,hchance⟩ := hshort A hA
  obtain ⟨L,hL⟩ := choose_groups hp hp₁ k
  let J : ℝ := (L*k : ℕ) + 2
  have hJ : 1 < J := by unfold J; linarith [Nat.cast_nonneg (α := ℝ) (L*k)]
  refine ⟨J,t₂,hJ,ht₂,?_⟩
  intro s hs
  have hs' := zero_lt_one.trans_le (ht₂.trans hs)
  have hle := le_mul_of_one_le_left hs'.le hJ.le
  let t := s.toNNReal
  let T := (J*s).toNNReal
  have het : (t:ℝ) = s := Real.coe_toNNReal _ hs'.le
  have heT : (T:ℝ) = J*s := Real.coe_toNNReal _ (hs'.le.trans hle)
  have htime : gridTime 0 t (L*k) ≤ T := by
    apply time_le
    rw [gridTime_real, het, heT, NNReal.coe_zero, zero_add]
    exact mul_le_mul_of_nonneg_right (by unfold J; linarith) hs'.le
  have htt : t₂ ≤ (t:ℝ) := hs.trans_eq het.symm
  have htT : t₀ ≤ (T:ℝ) := ((hcut.trans hs).trans hle).trans_eq heT.symm
  have hbt : 0 < b t := het.symm ▸ hpos s hs'
  have hlo : b t ≤ b T := by
    rw [het,heT]
    exact hmon.monotoneOn hs' (hs'.trans_le hle) hle
  rw [← het, show J * (t:ℝ) = T by rw [het,heT]]
  by_contra! hsmall
  exact conflict hN hbt he heη (by linarith) hgap hk hkδ hcost hp hL htime
    (hchance t htt) (hband hN htail (hcut.trans htt) hbt)
    (fun _ hu => hprefix hN htail htT hu hbt hlo hsmall)
    (hend htail htT hbt hlo hsmall)

end TetrominoDeposition.Sh.Duration
