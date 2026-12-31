/- Le Chen. X4, B5. Square windows, Chapter 20. -/
module

public import TetrominoDeposition.Sh.Vacancy.SquareWindows.Options
public import TetrominoDeposition.Sh.VacancyLaws.Tests
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open Set MeasureTheory
open scoped Classical

namespace TetrominoDeposition.Sh.Vacancy.SquareWindows
open Graphical Shells Anchor

open CuttingPlanarity
variable {s t : Trial} {p q : History} {J : Bool} {j x y : ℤ} {e v : ℝ}

abbrev inserted (s : Trial) (j : ℤ) := Ages.Insert.addRing (s.o.2+j) s.rest s.n
abbrev lo (s : Trial) := pre s.rest
abbrev hi (s : Trial) := post s.rest

lemma cut_eq (hs : s.Valid) : cut s = hi s := by
  rw [cut,face,ite_eq_right (Real.toNNReal_pos.mpr hs.2.2.1).ne']
  rfl

lemma rest_pos (hs : s.Valid) : 0 < s.rest := by
  refine tsub_pos_of_lt ?_
  exact_mod_cast (show (s.o.1.toNNReal:ℝ) < s.T by
    rw [Real.coe_toNNReal _ hs.2.2.1.le]; exact hs.2.2.2)

lemma good_ins (hs : s.Valid) (hq : s.Quiet) (j : ℤ) : good (inserted s j) :=
  Exchange.PriceTable.InsertChain.good_addRing hs.1 (rest_pos hs) hq

lemma rings (hs : s.Valid) (hq : s.Quiet) (j i : ℤ) (u : Time) :
    ring (inserted s j) i u ↔ ring s.n i u ∨ i = s.o.2+j ∧ u = s.rest :=
  Ages.Insert.ring_add hs.1.1 (rest_pos hs) hq

lemma start_lo (s : Trial) : pre s.T ≤ lo s := (span_pre tsub_le_self).2.2.1
lemma lo_hi (s : Trial) : lo s ≤ hi s := pre_le_post _
lemma hi_stop (s : Trial) : hi s ≤ post 0 := post_zero _

lemma before_ins (hs : s.Valid) (hq : s.Quiet) (j : ℤ) (p : History) :
    path (inserted s j) (pre s.T) (lo s) p ↔ path s.n (pre s.T) (lo s) p := by
  refine transfer_iff hs.1 (good_ins hs hq j) (span_pre tsub_le_self) ?_ p
  intro i u _ hu
  have ne : u ≠ s.rest := fun h => (pre_lt_post _).not_ge (h ▸ hu)
  simp [rings hs hq,ne]

lemma after_ins (hs : s.Valid) (hq : s.Quiet) (j : ℤ) (p : History) :
    path (inserted s j) (hi s) (post 0) p ↔ path s.n (hi s) (post 0) p := by
  refine transfer_iff hs.1 (good_ins hs hq j)
    ⟨post_layer _ _,post_layer _ _,hi_stop s,le_rfl⟩ ?_ p
  intro i u hu _
  have ne : u ≠ s.rest := fun h => (pre_lt_post _).not_ge (h ▸ hu)
  simp [rings hs hq,ne]

def Jump (j x y : ℤ) (e : ℝ) := if x = j then |y-x| ≤ 1 ∧ e = 1 else y = x ∧ e = 0

lemma jump_iff (hs : s.Valid) (hq : s.Quiet) (j x y : ℤ) (e : ℝ) :
    Jump j x y e ↔ Vacancy.edge (inserted s j) s.rest (s.o.2+x) (s.o.2+y) e := by
  simp [Jump,Vacancy.edge,rings hs hq,hq _,add_sub_add_left_eq_sub]

lemma Jump.step (hj : j = 0 ∨ j = 1) (hh : Jump j x y e) : Step x y e := by
  unfold Jump at hh
  split at hh
  next eq => exact hh.2.symm ▸ launched (eq.symm ▸ hj) hh.1 (Or.inl rfl)
  obtain ⟨rfl,rfl⟩ := hh
  exact idle _

def Cross (s : Trial) (j : ℤ) (J : Bool) (x y : ℤ) (v : ℝ) : Prop :=
  ∃ p, path (inserted s j) (pre s.T) (post 0) p ∧ fromList (s.cls J) p v ∧
    p.site (lo s) = s.o.2+x ∧ p.site (hi s) = s.o.2+y

lemma Cross.split (hs : s.Valid) (hq : s.Quiet) (hc : Cross s j J x y v) :
    ∃ e w, Jump j x y e ∧ Split s J x y w ∧ v = w + e := by
  obtain ⟨p,hp,⟨i,hi',rfl⟩,hx,hy⟩ := hc
  have dl := pre_layer none (-(s.rest:ℝ))
  have dh := post_layer none (-(s.rest:ℝ))
  have il : lo s ∈ Icc (pre s.T) (post 0) := ⟨start_lo s,(lo_hi s).trans (hi_stop s)⟩
  have ih : hi s ∈ Icc (lo s) (post 0) := ⟨lo_hi s,hi_stop s⟩
  obtain ⟨hl,hr,hf,ha,_⟩ := cut_path hp dl il
  obtain ⟨hc,hd,hg,hb,_⟩ := cut_path hr dh ih
  have hh := site_piece hp.1.2.2.2.1 ih
  have hj := (jump_iff hs hq j x y _).mpr ((Vacancy.edge_iff (good_ins hs hq j) _ _ _ _).mpr
    ⟨_,hc,hb.trans hx,Prod.ext (hy.symm.trans (hh.symm.trans hg.symm)) rfl⟩)
  obtain ⟨r,rp,rs,re⟩ := (Vacancy.edge_iff hs.1 s.rest (s.o.2+x) (s.o.2+x) 0).mp
    (by simp [Vacancy.edge,hq _])
  obtain ⟨rf,rv⟩ := Prod.mk.inj re
  obtain ⟨hu,hu',_⟩ := glue ((before_ins hs hq j _).mp hl) rp ((hf.trans hx).trans rs.symm)
  refine ⟨_,(s.cls J).offer i + pay ((p.restrict (pre s.T) (lo s)).join r) +
    pay ((p.restrict (lo s) (post 0)).restrict (hi s) (post 0)),hj,?_,?_⟩
  · unfold Split
    rw [cut_eq hs]
    exact ⟨_,_,_,hu,(after_ins hs hq j _).mp hd,⟨i,ha.trans hi',rfl⟩,hu'.trans rf.symm,
      hh.trans hy,rfl⟩
  rw [pay_split hp (on_path hp dl il),pay_split hr (on_path hr dh ih),pay_join,← rv]
  simp only [lo,hi,pre,post]
  ring

end TetrominoDeposition.Sh.Vacancy.SquareWindows
