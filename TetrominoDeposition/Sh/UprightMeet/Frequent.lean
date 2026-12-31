/-
Le Chen. T:sh-order, I10i, P:sh-bar-count V.2 and V.4. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightMeet.PriceControl
public import TetrominoDeposition.Sh.UprightMeet.Growth
public import TetrominoDeposition.Sh.UprightMeet.ClusterBound
public import TetrominoDeposition.Sh.UprightMeet.Panel
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.Upright.Trace.Meet

open Graphical Shells Shells.Variables

universe u

variable {S : Scales} {g : ℝ → ℝ}

lemma cost_failure (hp : UprightPaths.{u}) (hs : S.Physical g)
    (ho : Intervals.{u} S (g 0)) {P κ η : ℝ} (hP : 1 ≤ P) (hk : κ ∈ Ioo (0:ℝ) (1/2))
    (he : 0 < η) :
    ∀ᶠ T : ℝ in atTop, ∀ m : ℕ, ∀ site : Fin m → ℤ, (∀ i, |(site i:ℝ)| ≤ T^P) →
      ∀ offer : Fin m → ℝ, FailureAtMost.{u} (T^(-κ)) (fun X => ∀ p,
        Near X 0 T (Free site offer) (S.B (T^(1-κ))) p →
          PieceCost S (g 0) (T^(1-κ)) (T^η) p) := by
  obtain ⟨C,p,k,hC,_,_,_,hc⟩ := ho 1 le_rfl
  filter_upwards [powers hs hk hP he hC p k] with T h
  obtain ⟨hs₀,hsT,hD,hW,hL,hk',hp',hz⟩ := h
  have ht := hs₀.trans hsT
  have ht' := zero_lt_one.trans_le (hs.t₀_ge.trans ht)
  obtain ⟨A,_,_,ha,hb⟩ := hc 0 T 0 _ ht hL
  intro m site hsite offer Ω _ μ _ N hN
  obtain ⟨M,hM,hg⟩ := slab_sample hp T hN
  refine le_trans ?_ ((ha _ _ M hM).trans hz)
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hg] with w hw
  intro hbad hwA
  apply hbad
  intro q hq
  obtain ⟨i,hi⟩ := near_start hq
  have hi' : |(q.start:ℝ)| ≤ T^P * S.W T := by
    rw [← hi]
    exact (hsite i).trans (le_mul_of_one_le_right (zero_le_one.trans hD) hW)
  exact piece_cost hs hw.2 hs₀ hp' hq (whole_entry ht' hD hs₀ hsT hk' (hb _ hw.1 hwA) hi')

lemma frequent (hp : UprightPaths.{u}) (hs : S.Physical g)
    (ho : Intervals.{u} S (g 0)) (hd : Priced.SmallInterval.{u} S)
    (hl : Loss.{u} S (g 0)) (hw : Winners.{u}) : Frequent.{u} S := by
  intro P κ hP hk
  obtain ⟨δ,C,hδ,hC,h⟩ := hd P 1 κ hP le_rfl hk
  refine cluster_bound (P := P) hs hw (missBound hs hl hw) hk hδ hC
    (fun _ => cost_failure hp hs ho hP hk) ?_
  filter_upwards [h] with T ht
  intro m site hsite offer Ω _ μ _ N hN
  obtain ⟨E,hE,he,hb,_⟩ := (ht 0 m (.free site) hsite).2 Ω μ N hN
  have hu := hb offer
  have hm : MeasurableSet {X | (offer,X) ∈ E} := hE.preimage measurable_prodMk_left
  rw [axis_transport hN hm] at hu
  refine le_trans ?_ hu
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [axis_support hN] with w hsup
  intro hbad
  exact (he _ hsup.1 hsup.2 offer).mpr (Classical.byContradiction hbad)

end TetrominoDeposition.Sh.Upright.Trace.Meet
