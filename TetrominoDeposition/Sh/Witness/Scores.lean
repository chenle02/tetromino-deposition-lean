/-
Le Chen. T:sh-order, I12c. Attained cut scores in book units. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightWitnessTarget
public import TetrominoDeposition.Bar.WinnerProofCut
public import TetrominoDeposition.Bar.RingStep
public import TetrominoDeposition.Exchange.PathMaxima

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Set
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Upright.Witness

open Graphical Shells
open Anchor (pre)
open Bar (edgeMarks pval hMax)
open Ages.Insert (addRing)

universe u

variable {n : Counts} {r H s t : Time} {l : Ordered.Offers} {x y z i : ℤ}
  {d : Datum} {a b j K R L : ℝ}

lemma cut_range (hq : d.Quiet) : 0 < d.r ∧ d.r < d.H := by
  have h := hq.2.1
  have he : (d.r:ℝ) = (d.H:ℝ)-d.o.1 := Real.coe_toNNReal _ (sub_nonneg.mpr h.2.le)
  rw [← NNReal.coe_lt_coe,← NNReal.coe_lt_coe,he,NNReal.coe_zero]
  exact ⟨sub_pos.mpr h.2,sub_lt_self _ h.1⟩

lemma qle {a b : WithBot ℝ} : quarter a ≤ quarter b ↔ a ≤ b := by
  cases a <;> cases b <;> simp [quarter,div_le_div_iff_of_pos_right (by norm_num : (0:ℝ)<4)]

lemma qeq {a b : WithBot ℝ} : quarter a = quarter b ↔ a = b :=
  by rw [le_antisymm_iff,le_antisymm_iff (a := a),qle,qle]

lemma qadd (a b : WithBot ℝ) : quarter (a+b) = quarter a + quarter b := by
  cases a <;> cases b <;> simp [quarter,← WithBot.coe_add,add_div]

lemma qoffer (v : ℝ) (a : WithBot ℝ) :
    quarter ((↑(4*v):WithBot ℝ) + a) = (v : WithBot ℝ) + quarter a := by
  rw [qadd]
  have he : quarter (↑(4*v):WithBot ℝ) = v := by
    change (↑(4*v/4):WithBot ℝ) = v
    congr 1
    ring
  rw [he]

def arr (n : Counts) (r H : Time) (l : Ordered.Offers) (x : ℤ) :=
  Finset.univ.sup fun k : Fin l.size =>
    (↑(l.offer k):WithBot ℝ) + quarter (pval n edgeMarks r H x (l.site k))

def high (n : Counts) (H : Time) (l : Ordered.Offers) :=
  Finset.univ.sup fun k : Fin l.size =>
    (↑(l.offer k):WithBot ℝ) + quarter (hMax n edgeMarks H (l.site k))

def cont (n : Counts) (r : Time) (x : ℤ) : ℝ := (quarter (hMax n edgeMarks r x)).unbotD 0

lemma cont_coe (hn : good n) (r : Time) (x : ℤ) :
    (cont n r x : WithBot ℝ) = quarter (hMax n edgeMarks r x) := by
  unfold cont
  rw [← Bar.coe_hMax hn x]
  rfl

lemma qsup {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → WithBot ℝ) :
    quarter (Finset.univ.sup f) = Finset.univ.sup (fun k => quarter (f k)) := by
  obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty f
  exact le_antisymm (by rw [he]; exact Finset.le_sup (f := fun k => quarter (f k)) hi :
    quarter (Finset.univ.sup f) ≤ _) (Finset.sup_le fun k hk => qle.mpr (Finset.le_sup hk))

lemma arr_raw (n : Counts) (r H : Time) (l : Ordered.Offers) (x : ℤ) :
    quarter (Bar.dA n edgeMarks r H (uprightOffers l) x) = arr n r H l x := by
  have : Nonempty (Fin l.size) := ⟨⟨0,l.nonempty⟩⟩
  unfold Bar.dA uprightOffers
  dsimp only
  rw [qsup]
  exact Finset.sup_congr rfl fun _ _ => qoffer _ _

lemma high_raw (n : Counts) (H : Time) (l : Ordered.Offers) :
    quarter (Bar.mABot n edgeMarks H (uprightOffers l)) = high n H l := by
  have : Nonempty (Fin l.size) := ⟨⟨0,l.nonempty⟩⟩
  unfold Bar.mABot uprightOffers
  dsimp only
  rw [qsup]
  exact Finset.sup_congr rfl fun _ _ => qoffer _ _

lemma high_coe (hn : good n) (H : Time) (l : Ordered.Offers) :
    (↑((high n H l).unbotD (0:ℝ)) : WithBot ℝ) = high n H l := by
  rw [← high_raw]
  obtain ⟨a,ha⟩ := WithBot.ne_bot_iff_exists.mp
    (Bar.mABot_ne_bot (l := uprightOffers l) (m := edgeMarks) (hor := H) hn)
  rw [← ha]
  rfl

def menu (l : Ordered.Offers) (side : Bool) := if side then l else Exchange.single l

lemma arr_single (n : Counts) (r H : Time) (l : Ordered.Offers) (x : ℤ) :
    arr n r H (Exchange.single l) x = quarter (pval n edgeMarks r H x l.j) := by
  have : Unique (Fin (Exchange.single l).size) := inferInstanceAs (Unique (Fin 1))
  rw [arr,Finset.univ_unique,Finset.sup_singleton]
  exact zero_add _

lemma high_single (n : Counts) (H : Time) (l : Ordered.Offers) :
    high n H (Exchange.single l) = quarter (hMax n edgeMarks H l.j) := by
  have : Unique (Fin (Exchange.single l).size) := inferInstanceAs (Unique (Fin 1))
  rw [high,Finset.univ_unique,Finset.sup_singleton]
  exact zero_add _

end TetrominoDeposition.Sh.Upright.Witness
