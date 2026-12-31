/-
Le Chen. T:sh-order, I13 R1. L:sh-i13. The IV.2 reader needs only launches inside the
original open-ended interval. Transfer validity with the same two optional zero decisions.
Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightPositiveCutsProofInstant

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped Classical NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Upright.Refill.First

open Graphical (Time Counts Clocks good)
open Shells Cuts
open Shells.Variables (Scales radius)
open Exchange (Cut cuts bulk sixOptions)
open Anchor (pre post)
universe u v
variable {d : Data} {m : Counts} {o : Cut} {s : Exchange.System} {J : Bool}
  {opt : ZeroOption} {p : History} {c : ℝ} {B : ℝ} {X : Cell.AxisZ}

open Exchange.Windows (before_iff after_before)

def Reads (s : Exchange.System) (X : Cell.AxisZ) : Prop :=
  ∀ t i e, -s.cut.1 ≤ t → t < s.rest →
    (Launch s.axis t (i,e) ↔ Launch X t (i,e))

lemma across_change {X Y : Cell.AxisZ} {t u : ℝ}
    (h : ∀ r i e, t ≤ r → r < u → (Launch X r (i,e) ↔ Launch Y r (i,e)))
    (hp : p.Across X opt (before t) (before u)) : p.Across Y opt (before t) (before u) := by
  refine ⟨Exchange.Windows.transfer hp.1 hp.1.1 hp.1.2.1 ?_,hp.2⟩
  intro a b z ha hb
  rw [hp.2.1] at ha
  rw [hp.2.2] at hb
  unfold Required
  refine or_congr ?_ Iff.rfl
  constructor
  · rintro ⟨r,e,hL,rfl,rfl,rfl⟩
    exact ⟨r,e,(h _ _ _ (before_iff.mp ha) (after_before.mp hb)).mp hL,rfl,rfl,rfl⟩
  · rintro ⟨r,e,hL,rfl,rfl,rfl⟩
    exact ⟨r,e,(h _ _ _ (before_iff.mp ha) (after_before.mp hb)).mpr hL,rfl,rfl,rfl⟩

lemma ordinary_before (t : ℝ) : Variables.ordinary (before t) = before t := by
  have H : before t ≠ between := by
    intro h
    have he := congrArg (fun x : Layer => (ofLex x).2) h
    exact (by decide : (0 : Fin 3) ≠ 1) he
  exact ite_eq_right H

lemma competes (paths : UprightPaths.{u}) (hs : Windows.Admissible (system d m o))
    (hx : Reads (system d m o) X) (hp : (system d m o).Runs opt J p c)
    (hb : Windows.best (system d m o) J - B ≤ c + pay p) :
    Swaps.Competes X opt (Free (shifted d o J) (group d J).offer) B p := by
  refine ⟨(across_change hx hp.1).1,Windows.best (system d m o) J,c+pay p,?_,
    (shifted_score (m := m)).mpr ⟨c,(runs.mp hp).2,rfl⟩,hb⟩
  rw [hp.1.2.1,hp.1.2.2,ordinary_before,ordinary_before]
  obtain ⟨⟨q,hq,hf⟩,hle⟩ := relative_best paths hs J
  refine ⟨⟨q,across_change hx hq,hf⟩,?_⟩
  rintro a ⟨z,hz,hf⟩
  exact hle ⟨z,across_change (fun t i e hu hv => (hx t i e hu hv).symm) hz,hf⟩

end TetrominoDeposition.Sh.Upright.Refill.First
