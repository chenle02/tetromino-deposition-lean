/- Le Chen. V.3. The bin list may be chosen after observing the paths. Book, Chapters 16 and
20. Adapted from Shells.Interior for the square decision reward. -/
module

public import TetrominoDeposition.Sh.AnchorClose.Trial
public import TetrominoDeposition.Sh.AnchorClose.Codes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Choose

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Sh.SquareClose
open Shells Shells.Interior
open Cell (AxisZ Tag)
open Shells.Diameter (panel slab)
open Shells.Variables (Scales)

open Diameter (grid grid_card)
open Graphical
universe u

def NearPanel (a t W U b h : ℝ) (j : ℕ) (i : ℤ) (Z : Cell.Copies) : Prop :=
  let Y := Points (a+j*t) t (binCenter W i) (twinRadius U * W) b
  Near h (Y Z.1) (Y Z.2)

variable {S : Scales} {g : ℝ → ℝ}

def Hit {Ω : Type*} [MeasurableSpace Ω] (D : World Ω) (K U h b : ℝ)
    (m : ℕ) (a t : ℝ) (Z : Cell.Copies) : Prop :=
  TwinRecord m (grid (K*m+1)) U
    (fun j i => NearPanel a t (D.W t) U (b*D.B t) (h*D.W t) j i Z)

lemma hit_bound (hm : AnchorMidpoint.{u}) (hg : Cuts.Speed.{u} g) (hs : S.Physical g)
    {K U : ℝ} (hK : 0 ≤ K) (hU : 0 < U) :
    ∃ h b : ℝ, 0 < h ∧ 0 < b ∧ ∀ᶠ t : ℝ in atTop, ∀ (m : ℕ) (a : ℝ), a+m*t ≤ 0 →
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {N : Ω → Counts} (hN : Clocks P N),
        let D := world hN hs
        (D.law.prod D.law).real {ω | Hit D K U h b m a t (readout D ω)} ≤ twinRate K m := by
  obtain ⟨p,hp,hc⟩ := count_bound.{u} hU
  obtain ⟨h,b,h₁,h₂,h₃⟩ := hm g S hg hs (twinRadius U) p (by unfold twinRadius; linarith) hp
  refine ⟨h,b,h₁,h₂,?_⟩
  filter_upwards [h₃,eventually_gt_atTop (0:ℝ)] with t ht ht'
  intro m a ha Ω _ P _ N hN D
  choose F hm hl hb hr using fun (j : ℕ) (i : ℤ) =>
    trial hN hs hp (fun hu => ht (a+j*t) hu (binCenter (S.W t) i) Ω P N hN)
  have he : Trials D a t p F := fun j i => ⟨hm j i,hl j i,hb j i⟩
  have hstep (j : ℕ) (hj : j < m) : a+j*t+t ≤ 0 := by
    rw [add_assoc,← add_one_mul,← Nat.cast_succ]
    exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) ht'.le)) ha
  have hb := hc D ht' F he m (grid (K*m+1))
  refine le_trans ?_ (hb.trans (mul_le_mul_of_nonneg_right (grid_card
    (le_add_of_nonneg_left (mul_nonneg hK (Nat.cast_nonneg m)))) (Real.exp_pos _).le))
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  rw [← (pair_map D).map_eq]
  refine le_trans (measure_mono_ae ?_) (Measure.le_map_apply (pair_map D).measurable.aemeasurable _)
  filter_upwards [pair_support D] with ω hω
  rintro ⟨u,h₄,h₅,J,hJ,hj,hh⟩
  exact ⟨u,h₄,h₅,J,hJ,hj,fun j hi =>
    ((hr j (u j) (hstep j (Finset.mem_range.mp (hJ hi)))).2 (readout D ω) hω.1 hω.2).mpr (hh j hi)⟩

end TetrominoDeposition.Sh.SquareClose
