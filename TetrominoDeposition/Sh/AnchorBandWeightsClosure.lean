/-
Le Chen. Square V.3 Chapter 20. One local choice, made before the tightness tolerance.
-/
module

public import TetrominoDeposition.Sh.PanelBands.Tight
public import TetrominoDeposition.Sh.PanelBands.Select
public import TetrominoDeposition.Shells.Diameter.Association
public import TetrominoDeposition.Graphical.Depth

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
namespace TetrominoDeposition.Sh

open Graphical Shells AnchorPanel PanelBands
open Cuts.Parts.Supply.Meetings (BinLoss)
universe u

theorem anchorBandWeights_of (loss : BinLoss.{u}) : AnchorBandWeights.{u} := by
  intro g S hg hs D hD
  classical
  let J := fun (t : ℝ) (y : ℤ) => siteWindow y (D*S.W t)
  have hj (t : ℝ) (y : ℤ) : (J t y).Finite := Diameter.site_finite _ _
  have sel (t a : ℝ) (y : ℤ) :
      ∃ F : Counts → Weights, 0 < t → a+t/8 ≤ 0 →
        Measurable F ∧ (∀ m n, good m → good n →
          (∀ z ∈ J t y, ∀ u : Time, -(u:ℝ) ∈ Icc a (a+t/8) →
            (ring m z u ↔ ring n z u)) → F m = F n) ∧
        (∀ n, good n → Covers n a (a+t/8) (g 0) (D*S.B t) (J t y) (F n)) ∧
        ∀ n, good n → ∀ k, Light a (a+t/8) (g 0) (D*S.B t) (J t y) (Anchor.axis n) k →
          mass (F n) ≤ k := by
    by_cases h : 0 < t ∧ a+t/8 ≤ 0
    · obtain ⟨F,hF⟩ := selection (v := g 0) (d := D*S.B t)
        (lt_add_of_pos_right _ (by linarith [h.1] : 0 < t/8)) h.2 (hj t y)
      exact ⟨F,fun _ _ => hF⟩
    · exact ⟨fun _ => (0,fun _ => (0,false,0,0)),fun ht ha => (h ⟨ht,ha⟩).elim⟩
  choose F hF using sel
  refine ⟨F,fun t a ht ha y => ?_,?_⟩
  · obtain ⟨h₁,h₂,h₃,_⟩ := hF t a y ht ha
    exact ⟨h₁,h₂,h₃⟩
  intro ε hε
  obtain ⟨k,hk,hu⟩ := tight hg hs loss (by linarith : 0 < D*8) hε
  refine ⟨k,Nat.cast_pos.mpr hk,?_⟩
  have hlim : Tendsto (fun t : ℝ => t/8) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  filter_upwards [hlim.eventually hu,hlim.eventually_ge_atTop S.t₀]
    with t h ht a ha y Ω _ P _ N hn
  have hp : 0 < t/8 := zero_lt_one.trans_le (hs.t₀_ge.trans ht)
  have ht' : t/8 ≤ t := by linarith
  have hr : t/(t/8) = 8 := by rw [div_eq_iff hp.ne']; ring
  have hw : S.W t ≤ 8*S.W (t/8) := by
    simpa only [hr] using Diameter.power_width_linear hs ht ht'
  have hb : S.B t ≤ 8*S.B (t/8) := by
    have hh := (hs.ratios _ _ ht ht').2.2
    rw [hr] at hh
    exact (div_le_iff₀ (hs.pos _ hp)).mp (hh.trans (by rw [Real.sqrt_le_iff]; norm_num))
  refine le_trans ?_ (h a ha y (J t y) (hj t y) ?_ (D*S.B t) ?_ Ω P N hn)
  · apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [(depth_and_good hn).2] with ω hω hm hl
    exact not_lt_of_ge ((hF t a y (by linarith) ha).2.2.2 _ hω k hl) hm
  · intro i hi
    rw [mul_assoc]
    exact le_trans hi (mul_le_mul_of_nonneg_left hw (zero_le_one.trans hD))
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hb (zero_le_one.trans hD)

end TetrominoDeposition.Sh
