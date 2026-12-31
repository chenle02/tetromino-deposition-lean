/-
Le Chen. T:sh-order, I10c. From the countable tests to both faces at both ends.
P:sh-bar-count III.1, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightConnectionsProofCuts
public import TetrominoDeposition.Sh.Anchor.Insert
public import TetrominoDeposition.Shells.Variables.Stay

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped NNReal

namespace TetrominoDeposition.Sh.Upright.Joins

open Graphical Shells

universe w

lemma pay_join (h : Bar.BarRewardJoin) (p q : History) :
    pay (p.join q) = pay p + pay q := by
  unfold pay
  rw [h p q, Int.cast_add, add_div]

lemma still (h : Geometry) {n : Counts} (hn : good n) {a b : Layer} (hab : Anchor.Span a b)
    (x : ℤ) : ∃ p, path n a b p ∧ p.start = x ∧ p.finish = x ∧ 0 ≤ pay p := by
  obtain ⟨p,⟨hp,hs,hf⟩,_⟩ := Variables.stay (Anchor.axis_regular hn.1) hab.1 hab.2.1 hab.2.2.1 x 0
  have hbound := ((h.2 n hn).2 a b hab).2.2 p hp
  exact ⟨p,hp,hs,hf,le_trans (by positivity) hbound.2.1⟩

/-- Use the two idle pieces only for their nonnegative pay. The
threshold on the middle word already includes the whole duration. -/
theorem event_connect (paths : UprightPaths.{w}) {n : Counts} (hn : good n)
    {G : Requests} {v K : ℝ} (he : n ∈ event G v K) {s r : Time} (hsr : s < r)
    {x y : ℤ} (hg : G s r x y) {a b : Layer} (hab : Anchor.Span a b)
    (ha : time a = -(r : ℝ)) (hb : time b = -(s : ℝ)) :
    connect v n a b x y (K / 4) := by
  obtain ⟨hij,ht⟩ := he _ _ x y _ ⟨s,r,hg,rfl,rfl,rfl⟩
  let i : Time := leftCut s
  let j : Time := rightCut r
  have ho : i ≤ j := by unfold i j; exact_mod_cast hij
  have h₁ : a ≤ Anchor.pre j := Prod.Lex.le_iff.mpr (.inl
    (ha.trans_lt (neg_lt_neg (NNReal.coe_lt_coe.mpr
      (right_bounds ((show (0:Time) ≤ s from zero_le).trans_lt hsr)).1))))
  have h₂ : Anchor.pre i ≤ b := Prod.Lex.le_iff.mpr (.inl
    ((neg_lt_neg (NNReal.coe_lt_coe.mpr (left_bounds s).1)).trans_eq hb.symm))
  obtain ⟨cs,q,⟨hr,hq⟩,hk⟩ := (reaches_iff hn.1 ho).mp ht
  obtain ⟨p,hp,hpx,hpy,_,hv⟩ :=
    (((paths.agreement n hn).2 i j ho x).1 y cs (reward (3/4) cs)).mp ⟨hr,rfl⟩
  have hm := Anchor.span_pre ho
  obtain ⟨l,hl,hlx,hlx',hlp⟩ := still paths.geometry hn
    ⟨hab.1,hm.1,h₁,hm.2.2.1.trans hm.2.2.2⟩ x
  obtain ⟨d,hd,hdy,hdy',hdp⟩ := still paths.geometry hn
    ⟨hm.2.1,hab.2.1,h₂,hab.2.2.2⟩ y
  obtain ⟨hp',hf,_⟩ := Anchor.glue hl hp (hlx'.trans hpx.symm)
  obtain ⟨hpath,hend,_⟩ := Anchor.glue hp' hd ((hf.trans hpy).trans hdy.symm)
  refine ⟨_,hpath,hlx,hend.trans hdy',?_⟩
  have hs : 4 * v * ((r : ℝ)-s) - K ≤ (q:ℝ) := Int.ceil_le.mp hk
  rw [hq,units_real] at hs
  rw [cost,History.duration,hpath.2.2,hpath.2.1,ha,hb,
    pay_join paths.join,pay_join paths.join,hv]
  linarith

end TetrominoDeposition.Sh.Upright.Joins
