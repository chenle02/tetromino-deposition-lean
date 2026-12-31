/- Le Chen. Competition between two offers, with left priority at equality. -/
module

public import TetrominoDeposition.Sh.Spatial.PartsTarget
public import TetrominoDeposition.Sh.Vacancy.Read

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Classical

namespace TetrominoDeposition.Sh.AnchorMoment.Hole

open Graphical


abbrev Score := WithBot ℝ

def bill (v : Pair) (l r : Score) : Score :=
  joint v + if v.2 ≤ v.1 then l else r

def merge (v w : Pair) : Pair := (max v.1 w.1, max v.2 w.2)

def lost (v w : Pair) (l r : Score) : Score :=
  if v.2 ≤ v.1 then
    if w.2 ≤ w.1 then ⊥ else min v.1 w.2 + if w.2 ≤ v.1 then r else l
  else
    if w.2 ≤ w.1 then min w.1 v.2 + if v.2 ≤ w.1 then r else l else ⊥

lemma cross (v w : Pair) (l r : Score) (hv : v.2 ≤ v.1) (hw : w.1 < w.2) :
    max (bill v l r) (bill w l r) = max (bill (merge v w) l r) (lost v w l r) := by
  simp only [bill, joint, lost, ite_eq_left hv, ite_eq_right hw.not_ge,
    max_eq_left hv, max_eq_right hw.le]
  rcases le_or_gt w.2 v.1 with h|h
  · have h₁ := max_le hv h
    have hm : (merge v w).2 ≤ (merge v w).1 := h₁.trans (le_max_left _ _)
    rw [max_eq_left hm,ite_eq_left hm,ite_eq_left h,min_eq_right h]
    simp [merge,hw.le.trans h]
  · have h₁ := max_lt h hw
    have hm : (merge v w).1 < (merge v w).2 := h₁.trans_le (le_max_right _ _)
    rw [max_eq_right hm.le,ite_eq_right hm.not_ge,ite_eq_right h.not_ge,min_eq_left h.le,max_comm]
    simp [merge,hv.trans h.le]

lemma competition (v w : Pair) (l r : Score) :
    max (bill v l r) (bill w l r) = max (bill (merge v w) l r) (lost v w l r) := by
  rcases le_or_gt v.2 v.1 with hv|hv <;> rcases le_or_gt w.2 w.1 with hw|hw
  · have h : (merge v w).2 ≤ (merge v w).1 := max_le_max hv hw
    simp only [bill,joint,lost,ite_eq_left hv,ite_eq_left hw,ite_eq_left h,max_eq_left hv,
      max_eq_left hw,max_eq_left h,max_bot_right,max_add_add_right]
    rfl
  · exact cross v w l r hv hw
  · rw [max_comm, cross w v l r hw hv,show merge w v = merge v w by
      simp [merge,max_comm]]
    simp [lost,hw,hv.not_ge]
  · have h : (merge v w).1 < (merge v w).2 := max_lt_max hv hw
    simp only [bill,joint,lost,ite_eq_right hv.not_ge,ite_eq_right hw.not_ge,ite_eq_right h.not_ge,
      max_eq_right hv.le,max_eq_right hw.le,max_eq_right h.le,max_bot_right,max_add_add_right]
    rfl

def bump (v : Pair) : Pair := (v.1 + 1,v.2 + 1)

lemma bump_le (v : Pair) : (bump v).2 ≤ (bump v).1 ↔ v.2 ≤ v.1 := by
  rcases v with ⟨a,b⟩
  cases a <;> cases b <;> simp [bump,← WithBot.coe_one,← WithBot.coe_add]

lemma joint_bump (v : Pair) : joint (bump v) = joint v + 1 := by
  simp only [joint,bump,max_add_add_right]

def charge (p : ℤ → Pair) (f : ℤ → ℝ) (i : ℤ) : Score :=
  joint (p i) + ↑(f (imageSite p i))

lemma charge_bill (p : ℤ → Pair) (f : ℤ → ℝ) (i : ℤ) :
    charge p f i = bill (p i) (f i) (f (i+1)) := by
  unfold charge imageSite bill
  split <;> rfl

lemma joint_up (p : ℤ → Pair) (z i : ℤ) : joint (p i) ≤ joint (update p z i) := by
  unfold update
  split
  · exact max_le_max (le_max_left _ _) (le_max_left _ _)
  · exact le_rfl

end TetrominoDeposition.Sh.AnchorMoment.Hole
