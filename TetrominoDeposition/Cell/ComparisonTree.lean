/-
Le Chen. Repeated launches on the chosen path and a common ancestor. Book, Chapters 13, 14 and
15. Physical units, fixed positive sticky fraction. For the changes to the acceleration and
assigned gaps.
-/
module

public import TetrominoDeposition.Cell.BeforeComparison

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open Retention

variable {O D p : ParentHistory} {n : Counts} {C : Parents}
  {u : ℝ} {r v t T : Time} {w : Set Time} {y i j : ℤ} {z : Slot} {l m : List Slot}

variable {A : ParentHistory} {s a b : Time} {e d : Bool} {c : ℤ}

lemma ExtendsLine.step (h : ExtendsLine u r T O A)
    (hv : v ∈ Ioc r T) (hr : ring A.1.1 i v)
    (hc : rowCompare u r v O A i) : valueCompare u r v O A i := by
  by_cases ho : ring O.1.1 i v
  · obtain ⟨_,he,hd⟩ := h.keep i v hv ho
    exact compare_launch hc h.ordinary h.faster hv.1 ho hr he hd
  refine ⟨?_,fun _ => h.extra i v hv hr ho⟩
  have he := (hc 0 (by decide) (by decide)).1
  rw [add_zero] at he
  rw [quiet_at_value h.ordinary hr.1 u ho]
  exact he.trans ((le_add_of_nonneg_right zero_le_one).trans (line_stay h.faster hr u))

lemma ExtendsLine.bounded (h : ExtendsLine u r T O A)
    (ht : t ∈ Icc r T) (k : ℕ) (hk : ¬chain A.1.1 r k i (Ioc r t)) :
    valueCompare u r t O A i := by
  induction k generalizing t i with
  | zero => exact (hk trivial).elim
  | succ k ih =>
    rcases parent_last h.faster.1 A.1.2 (w:=Ioc r t) ⟨t,fun _ hv => hv.2⟩ i with
      hq|⟨v,hv,hr,hl⟩
    · apply h.quiet le_rfl ht.1 ht.2 hq
      simp [valueCompare,h.start,mark_cut h.ordinary,mark_cut h.faster]
    have hvT : v ∈ Ioc r T := ⟨hv.1,hv.2.trans ht.2⟩
    apply h.quiet hv.1.le hv.2 ht.2
      (fun s hs hx => hs.1.not_ge (hl s ⟨hv.1.trans hs.1,hs.2⟩ hx))
    apply h.step hvT hr
    intro c hc hd
    apply h.prior hvT
    intro s hs
    apply ih ⟨hs.1,hs.2.le.trans hvT.2⟩
    intro f
    refine hk ⟨v,hv,0,by decide,by simpa using hr,c,by simp; omega,?_⟩
    rw [sub_zero]
    exact chain_mono f (fun _ ha => ⟨ha.1,ha.2.trans_lt hs.2⟩)

lemma ExtendsLine.compare (h : ExtendsLine u r T O A) (ht : t ∈ Icc r T)
    (i : ℤ) : valueCompare u r t O A i := by
  obtain ⟨k,hk⟩ := h.faster.2 r t ht.1 i
  exact h.bounded ht _ hk

lemma ExtendsLine.preserve_test (h : ExtendsLine u r T O A) (ht : t ∈ Ioc r T)
    (he : eligible u r t O i e d = true) : eligible u r t A i e d = true := by
  have hc : rowCompare u r t O A i := fun c _ _ =>
    h.prior ht fun s hs => h.compare ⟨hs.1,hs.2.le.trans ht.2⟩ _
  exact hc.inherits e d he

end TetrominoDeposition.Cell
