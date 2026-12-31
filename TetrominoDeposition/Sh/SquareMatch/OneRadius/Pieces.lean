/- Le Chen. Separating the two short joins and the two halves of the middle. -/
module

public import TetrominoDeposition.Sh.SquareMatch.OneRadius.Prices

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Function Set
open scoped Classical ENNReal

namespace TetrominoDeposition.Sh.SquareMatch.Join

open Shells Exchange Anchor
open Shells.Lines (Datum Allowed)
open Exchange.Match (stripStart stripSpan stripLines owner assigned seen hole)
open Cell (Tag fillAt)
open Shells.Variables (Scales Readers radius side assign)
open Cell (AxisZ Copies)
open Cuts (Data)

universe u

open Exchange.Match (Bounds Radii Sizes)
variable {E : Bounds} {c : Radii E} {ξ ξ' : ℝ} {f : c.Wide ξ} {g : f.Fine ξ'} {a : g.Last}
  {S : Scales} {v r D h R : ℝ} {s sk sl t : Board} {q qk ql : Bool → History}
  {b bk bl : Bool → ℝ}
  {X : AxisZ} {Q : Set (ℝ × Tag)} {σ a₀ a₁ : Fin 4 → ℝ} {z : Walk} {J : Bool}

open Shells.Variables (time_mono nearTime nearSite earlier before_layer after_layer
  on_first on_last before_after)
open Shells.CuttingPlanarity
open Refill (cost)

variable {P : Stage a S v r D h R σ sk sl t X Q qk ql bk bl}

namespace Passage
variable (m : Passage P z J)
include m

def leftJoin := z.left.restrict (after (m.y 0)) (before (m.x 1))
def rightJoin := z.right.restrict (after (m.y 2)) (before (m.x 3))
def leftHalf := z.left.restrict (after (m.y 1)) (after 0)
def rightHalf := z.right.restrict (after 0) (before (m.x 2))

lemma leftJoin_spec :
    Endpoints X none (after (m.y 0)) (before (m.x 1))
      (z.position (after (m.y 0))) (z.position (before (m.x 1))) m.leftJoin ∧
    cost v m.leftJoin = m.gapCost 0 1 := by
  have ha := m.run.left_on P.range.1 (after_layer _ (m.y 0)) (m.yin 0) (m.yneg 0 (by decide)).le
  have hb := m.run.left_on P.range.1 (before_layer _ (m.x 1)) (m.xin 1) (m.xneg 1 (by decide)).le
  have h := m.parts.before_next P.size.r_pos (show (0 : Fin 4) < 1 by decide)
  have hc := m.parts.gap P.size.r_pos P.used (i := 0) (j := 1) rfl
  rw [m.ly 0 (by decide),m.lx 1 (by decide)]
  exact ⟨Match.portion (cutting _) m.run.left.1 ha hb h
    (Walk.left_same P.off hc (m.xneg 1 (by decide)).le),(Walk.cost_left m.run ha hb h v).symm⟩

lemma rightJoin_spec :
    Endpoints X none (after (m.y 2)) (before (m.x 3))
      (z.position (after (m.y 2))) (z.position (before (m.x 3))) m.rightJoin ∧
    cost v m.rightJoin = m.gapCost 2 3 := by
  have ha := m.run.right_on P.range.2.1 (after_layer _ (m.y 2)) (m.yin 2) (m.ypos 2 (by decide))
  have hb := m.run.right_on P.range.2.1 (before_layer _ (m.x 3)) (m.xin 3) (m.xpos 3 (by decide))
  have h := m.parts.before_next P.size.r_pos (show (2 : Fin 4) < 3 by decide)
  have hc := m.parts.gap P.size.r_pos P.used (i := 2) (j := 3) rfl
  rw [m.ry 2 (by decide),m.rx 3 (by decide)]
  exact ⟨Match.portion (cutting _) m.run.right.1 ha hb h
    (Walk.right_same P.off hc (m.ypos 2 (by decide)).le),
    (Walk.cost_right m.run ha hb h (m.ypos 2 (by decide)) v).symm⟩

lemma leftHalf_spec :
    Endpoints X none (after (m.y 1)) (after 0)
      (z.position (after (m.y 1))) z.left.finish m.leftHalf := by
  have ha := m.run.left_on P.range.1 (after_layer _ (m.y 1)) (m.yin 1) (m.yneg 1 (by decide)).le
  have hb := on_last m.run.left.1
  rw [m.run.left.2.2] at hb
  have h := ha.2.2.trans m.run.left.2.2.le
  have hc := m.parts.gap P.size.r_pos P.used (i := 1) (j := 2) rfl
  have he := Match.portion (cutting _) m.run.left.1 ha hb h (Walk.left_same P.off
    (fun t i j => hc t i (j.trans (Walk.flip (a := before (m.x 2)) (m.xpos 2 (by decide))))) le_rfl)
  rw [m.ly 1 (by decide),History.finish,m.run.left.2.2]
  exact he

lemma rightHalf_spec :
    Endpoints X none (after 0) (before (m.x 2))
      z.right.start (z.position (before (m.x 2))) m.rightHalf := by
  have ha := on_first m.run.right.1
  rw [m.run.right.2.1] at ha
  have hb := m.run.right_on P.range.2.1 (before_layer _ (m.x 2)) (m.xin 2) (m.xpos 2 (by decide))
  have h := m.run.right.2.1.symm.le.trans hb.2.1
  have hc := m.parts.gap P.size.r_pos P.used (i := 1) (j := 2) rfl
  have hn : after (m.y 1) ≤ after 0 := Interior.cyl_after (m.yneg 1 (by decide)).le
  have he := Match.portion (cutting _) m.run.right.1 ha hb h (Walk.right_same P.off
    (fun t i j => hc t (hn.trans i) j) le_rfl)
  rw [← m.run.right.2.1,site_initial m.run.right.1,m.run.right.2.1] at he
  rw [m.rx 2 (by decide)]
  exact he

lemma middle_eq : m.gapCost 1 2 = cost v m.leftHalf - z.bonus + cost v m.rightHalf := by
  unfold gapCost leftHalf rightHalf
  rw [Walk.cost_cross (a := after (m.y 1)) (b := before (m.x 2)) m.run (m.yneg 1 (by decide)).le (m.xpos 2 (by decide)),
    tail,head,m.run.left.2.2,m.run.right.2.1]

end Passage

end TetrominoDeposition.Sh.SquareMatch.Join
