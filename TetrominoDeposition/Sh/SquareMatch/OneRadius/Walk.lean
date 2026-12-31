/- Le Chen. A path with a square option split into two ordinary paths. -/
module

public import TetrominoDeposition.Sh.SquareMatch.OneRadius.Schedule
public import TetrominoDeposition.Sh.SquareMatch.OneRadius.Exhaust
public import TetrominoDeposition.Sh.Vacancy.SquareWindows.Options

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Function Set
open scoped Classical ENNReal

namespace TetrominoDeposition.Sh.SquareMatch.Join

open Shells Exchange Graphical Anchor
open Shells.Lines (Datum Allowed)
open Exchange.Match (stripStart stripSpan stripLines owner assigned seen hole)
open Cell (Tag fillAt)
open Shells.Variables (Scales Readers radius side assign)
open Cell (AxisZ Copies)
open Cuts (Data)

universe u

open Shells.CuttingPlanarity
open Shells.Variables (time_mono nearTime nearSite Visit earlier before_layer after_layer)
open scoped NNReal

variable {S : Scales} {v r D₀ ξ ξ' w τ R K L δ η W B h D : ℝ}
  {s : Board} {q : Bool → History} {c : Bool → ℝ} {p u : History}
  {X : AxisZ} {a b : Layer} {J i : Bool} {x y : ℝ}
open Shells.Variables (on_first on_last cut_cut join_endpoints)
open Refill (cost)
open Vacancy.SquareWindows (Step)
open Shells.Variables (before_after)
variable {Y : AxisZ} {t : Board} {e : ℝ}

structure Walk where
  left : History
  right : History
  bonus : ℝ
  offer : ℝ

namespace Walk
variable {z : Walk}

structure Runs (s : Board) (X : AxisZ) (J : Bool) (z : Walk) : Prop where
  left : z.left.Across X none (first s.base) (after 0)
  right : z.right.Across X none (after 0) (last s.base)
  link : Step z.left.finish z.right.start z.bonus
  start : s.offered J z.left.start z.offer

def score (z : Walk) := z.offer + pay z.left + z.bonus + pay z.right

def value (z : Walk) (v : ℝ) := cost v z.left - z.offer - z.bonus + cost v z.right

lemma Runs.excess (hz : Runs s X J z) (H : Around s.base s.axis) (v : ℝ) :
    z.value v - classCost s v J = s.best J - z.score := by
  have hd : z.left.duration + z.right.duration = s.hor := by
    rw [History.duration,History.duration,hz.left.2.1,hz.left.2.2,hz.right.2.1,hz.right.2.2]
    change (0 - -s.base.o.1) + ((s.base.rest : ℝ) - 0) = (s.base.T : ℝ)
    rw [rest_age H.1]
    ring
  unfold value Refill.cost classCost score
  rw [← hd]
  ring

lemma Runs.bonus (hz : Runs s X J z) : z.bonus ≤ 1 := by
  obtain ⟨_,_,_,_,_,_,he⟩ := hz.link
  rw [he]
  split <;> norm_num

lemma Runs.dist (hz : Runs s X J z) : |(z.left.finish : ℝ) - z.right.start| ≤ 2 := by
  obtain ⟨_,sh,_,_,hm,he,_⟩ := hz.link
  suffices |z.left.finish - z.right.start| ≤ 2 by exact_mod_cast this
  split at hm <;> cases sh <;>
    simp only [abs_le,Bool.false_eq_true,ite_false,ite_true] at he hm ⊢ <;> omega

lemma full_run (o : Original S r D₀ ξ ξ' w τ R s) (hz : Runs s s.axis J z) :
    z.score ≤ s.best J + τ*S.B r := by
  obtain ⟨j,sh,m,hj,hm,hq,hb⟩ := hz.link
  have hp := o.good.outward (zero_last s.base) hz.left
  have hr := o.good.outward le_rfl hz.right
  rw [place_first o.good.1,Vacancy.SquareWindows.place_cut o.good.1] at hp
  rw [place_last,Vacancy.SquareWindows.place_cut o.good.1] at hr
  obtain ⟨i,hi,ho⟩ := hz.start
  have hf : (globalPath s.base z.left).finish = z.left.finish + s.base.o.2 :=
    (Moments.carry_site z.left.last).trans (sub_neg_eq_add _ _)
  have hrun : s.base.Runs (some (j,sh)) J (globalPath s.base z.left) (m+s.base.o.2)
      (globalPath s.base z.right) z.score := by
    refine ⟨hp,hr,z.offer + pay z.left,j,sh,rfl,
      ⟨i,by rw [global_start,hi]; exact sub_add_cancel _ _,by rw [ho,globalPath,carry_pay]⟩,?_⟩
    simp only [hf,add_sub_cancel_right,add_sub_add_right_eq_sub,add_left_inj,global_start]
    refine ⟨hm,?_,?_⟩
    · rw [hq]; split <;> omega
    rw [score,hb,globalPath,carry_pay]
  exact (o.ready.options _ ⟨j,sh,rfl,hj⟩ _ _ _ _ _ hrun).1

end Walk

end TetrominoDeposition.Sh.SquareMatch.Join
