/-
Le Chen. T:sh-order, I4a, following SQ1 Q4e. Translation of the stationary gradient
discrepancy. Book, Chapter 20. Adapted from Sh/Scales/PairProfile.lean for the upright bar
(move reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightScales.PathField

public import TetrominoDeposition.Ages.StationaryProfileSum

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.UprightScales.Compare

open Graphical
open Cell (initialWindow)

universe u

open TetrominoDeposition.Sh.UprightScales.Path Ages.Diagram

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {T t r s : Time} {v B w C c z σ D h a b : ℝ}
open Speed Ages

variable {g : ℝ → ℝ} {L A f : Time → ℝ} {ν : Measure (Profile ℝ)} {cap : ℝ}

/-- The profile process read from the field. Replace missing inputs by
the unadvanced value at the output, which is dominated by a stay. -/
def observed (t : Time) (i : ℤ) (X : Profile ℝ × AnchorField) :=
  ⨆ k : ℤ, if 0 ≤ (X.2 i (initialWindow t)).1 k then
    X.1 (i+k) + (X.2 i (initialWindow t)).1 k else X.1 i

lemma observed_m (t : Time) (i : ℤ) : Measurable (observed t i) := by
  unfold observed
  exact Measurable.iSup fun _ => Measurable.ite (measurableSet_le measurable_const
    (by fun_prop)) (by fun_prop) (by fun_prop)

lemma observed_eq {n : Counts} (hn : good n) (p : Profile ℝ) (d i : ℤ) (t : Time) :
    observed t i (repin (shift d p), shift d (anchorField (3/4) n)) =
    run (3/4) n full 0 p t (i+d) - p d := by
  let Y := run (3/4) n full 0 p t (i+d)
  let U (k : ℤ) := pairValue (3/4) n (initialWindow t) (i+d+k) (i+d)
  let W (k : ℤ) := if 0 ≤ U k then p (i+k+d) - p d + U k else p (i+d) - p d
  have hp := run_best (3/4) full hn (show (0 : Time) ≤ t from bot_le) p (i+d)
  have hz : p (i+d) ≤ Y := by
    have he := best_self (ρ := 3/4) (y := i+d) (b := full) (by constructor <;> norm_num) hn
      (show (0:Time) ≤ t from bot_le)
    obtain ⟨q,hq,_⟩ := optimal hn (show (0:Time) ≤ t from bot_le)
      (ne_bot_of_gt (WithBot.bot_lt_coe (0:ℝ) |>.trans_le (by simpa using he)) :
        best (3/4) n full 0 t (i+d) (i+d) ≠ ⊥)
    rw [hq,← WithBot.coe_zero,WithBot.coe_le_coe] at he
    exact (le_add_of_nonneg_right he).trans (hp.1 _ _ hq)
  have hlu (k : ℤ) : W k ≤ Y - p d := by
    unfold W
    split
    · next hk =>
      have he : (↑(U k) : WithBot ℝ) ≤ best (3/4) n full 0 t (i+d+k) (i+d) := by
        refine (hit_zero hn _ _ _ _).mp ?_
        simp only [hit,mem_ofPred_eq,add_sub_cancel_left,max_eq_right hk]
        exact le_rfl
      obtain ⟨q,hq,_⟩ := optimal hn (show (0:Time) ≤ t from bot_le)
        (ne_bot_of_gt ((WithBot.bot_lt_coe _).trans_le he))
      rw [hq,WithBot.coe_le_coe] at he
      rw [show i+k+d = i+d+k by omega]
      unfold Y
      linarith only [hp.1 _ _ hq,he]
    · linarith only [hz]
  obtain ⟨x,q,hq,he⟩ := hp.2
  obtain ⟨cs,_,rfl⟩ := ((best_coe hn (show (0:Time) ≤ t from bot_le)).mp hq).1
  have hq0 := (mul_nonneg (by norm_num : (0:ℝ) ≤ 3/4) (Nat.cast_nonneg (α := ℝ) cs.length)).trans
    (reward_bounds (by constructor <;> norm_num) cs).1
  have hw : W (x-(i+d)) = Y - p d := by
    have hu : U (x-(i+d)) = reward (3/4) cs := by
      simp [U,pairValue,initialWindow,show i+d+(x-(i+d)) = x by omega,hq]
    rw [show Y = _ from he]
    unfold W
    rw [hu,ite_eq_left hq0,show i+(x-(i+d))+d=x by omega]
    ring
  have hc : observed t i (repin (shift d p), shift d (anchorField (3/4) n)) = ⨆ k, W k := by
    simp only [observed,W,U,shift,repin,anchorField,zero_add]
  rw [hc]
  exact le_antisymm (ciSup_le hlu) (hw ▸ le_ciSup
    (show BddAbove (range W) from ⟨_,forall_mem_range.mpr hlu⟩) (x-(i+d)))

end TetrominoDeposition.Sh.UprightScales.Compare
