/-
Le Chen. I12c. Ordinary histories at arbitrary layers. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightGradientsTarget
public import TetrominoDeposition.Sh.Witness.Optimal
public import TetrominoDeposition.Shells.Variables.Stay

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter
open scoped NNReal Classical Topology

namespace TetrominoDeposition.Sh.Upright.Cuts.Gradient

open Graphical (Counts Time good Clocks)
open Shells
open Shells.Variables (Scales)
open Anchor (pre post Span)
open Witness (Datum)

universe u

variable {n : Counts} {a b c : Layer} {i j x y : ℤ} {d : Data} {S : Scales}
  {p q : History} {H t : Time} {v K R L : ℝ}

lemma axis_eq (n : Counts) : Anchor.axis n = Bar.edgeAxis n := by
  unfold Anchor.axis Bar.edgeAxis
  refine Prod.ext ?_ rfl
  funext m t
  rcases m with ⟨m,e⟩
  cases e <;> simp [Cell.storeField,Cell.fieldOf,Cell.stream,Cell.splitAt,Cell.splitCount,Cell.hits]

lemma time_mono (h : a ≤ b) : time a ≤ time b := by
  rcases Prod.Lex.le_iff.mp h with ht|⟨he,_⟩
  · exact le_of_lt ht
  exact le_of_eq he

lemma before_le (h : v ≤ time a) : before v ≤ a := by
  rcases h.lt_or_eq with h|h
  · exact Prod.Lex.le_iff.mpr (.inl h)
  exact Prod.Lex.le_iff.mpr (.inr ⟨h,Fin.zero_le _⟩)

lemma terminal (t : Time) : Span (pre t) (post 0) :=
  ⟨.inl rfl,.inr (.inl rfl),before_le (neg_le_neg (NNReal.coe_le_coe.mpr (bot_le : (0:Time) ≤ t))),le_rfl⟩

lemma pre_span (ht : t ≤ H) : Span (pre H) (pre t) :=
  ⟨.inl rfl,.inl rfl,before_le (neg_le_neg (NNReal.coe_le_coe.mpr ht)),(terminal t).2.2.1⟩

lemma idle (hn : good n) (h : Span a b) (x : ℤ) :
    ∃ p, path n a b p ∧ p.start = x ∧ p.finish = x := by
  have hr : RegularAxis (Anchor.axis n) := by
    rw [axis_eq]
    exact Exchange.past_regular hn full
  obtain ⟨p,hp,_⟩ := Variables.stay hr h.1 h.2.1 h.2.2.1 x 0
  exact ⟨p,hp⟩

lemma nonneg (U : UprightPaths.{u}) (hn : good n) (h : Span a b) (hp : path n a b p) :
    0 ≤ pay p :=
  le_trans (by positivity) (((U.geometry.2 n hn).2 a b h).2.2 p hp).2.1

lemma join (U : UprightPaths.{u}) (hn : good n) (hp : path n a b p) (hq : path n b c q)
    (he : p.finish = q.start) :
    path n a c (p.join q) ∧ (p.join q).start = p.start ∧
      (p.join q).finish = q.finish ∧ pay (p.join q) = pay p + pay q := by
  have hj := (U.geometry.2 n hn).1.2.2 p q none hp.1 hq.1 (hp.2.2.trans hq.2.1.symm) he
  rw [hp.2.1,hq.2.2] at hj
  refine ⟨hj.1,rfl,?_,?_⟩
  · exact CuttingPlanarity.join_right hp.1 hq.1 (hp.2.2.trans hq.2.1.symm) he hq.1.2.2.1
  · rw [pay,pay,pay,U.join,Int.cast_add,add_div]

def BestPay (n : Counts) (a b : Layer) (x : ℤ) (s : ℝ) :=
  IsGreatest {r | ∃ p, path n a b p ∧ p.start = x ∧ r = pay p} s

lemma best (U : UprightPaths.{u}) (hn : good n) (h : Span a b) (x : ℤ) :
    ∃ r, BestPay n a b x r := by
  obtain ⟨p,hp,hx,_⟩ := idle hn h x
  have hf := (((U.geometry.2 n hn).2 a b h).1 x).image pay
  have hh : (pay '' {p | path n a b p ∧ p.start = x}).Nonempty := ⟨pay p,p,⟨hp,hx⟩,rfl⟩
  have he : pay '' {p | path n a b p ∧ p.start = x} =
      {r | ∃ p, path n a b p ∧ p.start = x ∧ r = pay p} := by
    ext s
    simp only [mem_image,mem_ofPred_eq,and_assoc,eq_comm]
  rw [he] at hf hh
  exact ⟨_,hh.csSup_mem hf,fun _ hu => le_csSup hf.bddAbove hu⟩

end TetrominoDeposition.Sh.Upright.Cuts.Gradient
