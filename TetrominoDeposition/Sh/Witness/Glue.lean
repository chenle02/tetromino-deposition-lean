/-
Le Chen. T:sh-order, I12c. Glue optimal halves and locate every occupied arrival. Book,
Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Witness.Disjoint
public import TetrominoDeposition.Sh.Witness.Survival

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

lemma through (U : UprightPaths.{u}) (hq : d.Quiet) (side : Bool)
    (ha : arr d.m d.r d.H (menu d.list side) (d.site side) = ↑a)
    (hs : (high d.m d.H (menu d.list side)).unbotD 0 - (a + cont d.m d.r (d.site side)) ≤ L) :
    ∃ p, d.Through side L p := by
  obtain ⟨p,hp,hx,hv⟩ := arr_attained U hq.1 (cut_range hq).2.le ha
  obtain ⟨q,ht,hy,he,hb⟩ := rest U hq.1 d.r (d.site side)
  have hj := (U.geometry.2 d.m hq.1).1.2.2 p q none hp.1 ht.1
    (hp.2.2.trans ht.2.1.symm) (hx.trans hy.symm)
  rw [hp.2.1,hp.2.2,ht.2.1,ht.2.2] at hj
  have hl : (p.join q).site (pre d.r) = d.site side := by
    have h := congrArg History.start hj.2.2.2
    exact h.trans hy
  refine ⟨p.join q,⟨hj.1,a+cont d.m d.r (d.site side),_,?_,?_,hs⟩,hl,?_⟩
  · rw [ticket_eq,ticket_iff]
    obtain ⟨k,hk,hv⟩ := ticket_iff.mp hv
    have hh : pay (p.join q) = pay p + pay q := by
      unfold pay
      rw [U.join,Int.cast_add,add_div]
    exact ⟨k,hk,by rw [hh,he,hv,add_assoc]⟩
  · rw [ticket_eq]; exact high_best U hq.1 _ _
  rw [hj.2.2.1,hj.2.2.2]
  refine ⟨⟨hp,hx,a,?_,?_⟩,ht,hy,⟨q,ht,hy,rfl⟩,?_⟩
  · rwa [ticket_eq]
  · rw [ticket_eq]
    refine ⟨⟨p,hp,hx,hv⟩,?_⟩
    rintro v ⟨e,h₁,h₂,h₃⟩
    have h := arr_ge U hq.1 (cut_range hq).2.le h₁ h₃
    rw [h₂,ha] at h
    exact WithBot.coe_le_coe.mp h
  · rintro _ ⟨w,hw,hw',rfl⟩
    exact hb w hw hw'

lemma two_witnesses (U : UprightPaths.{u}) (hq : d.Quiet)
    (hp : (d.data.prices d.o.2).Nonempty) (hs : d.Slack L) :
    ∃ p q, d.Through true L p ∧ d.Through false L q ∧
      (p.restrict (pre d.H) (pre d.r)).Apart (q.restrict (pre d.H) (pre d.r)) none := by
  obtain ⟨b,hb⟩ := hp
  obtain ⟨ha,hj⟩ := active hb
  obtain ⟨p,hp⟩ := through U hq true (a := d.A) ha hs.1
  have he : arr d.m d.r d.H (Exchange.single d.list) (d.o.2+1) = ↑d.B := by
    rw [arr_single]; exact hj
  obtain ⟨q,hq'⟩ := through U hq false (a := d.B) he (by
    change (high d.m d.H (Exchange.single d.list)).unbotD 0 - _ ≤ L
    rw [high_single]
    exact hs.2)
  exact ⟨p,q,hp,hq',apart U hq hb hp.2.2.1 hq'.2.2.1⟩

lemma occupied (U : UprightPaths.{u}) (hq : d.Quiet) (h : d.Bounds K R)
    {l : Ordered.Offers} (hs : ∀ k, l.site k = d.list.j ∨ ∃ i, d.list.site i = l.site k)
    (ha : arr d.m d.r d.H l x = (a : WithBot ℝ)) : |(x:ℝ)| ≤ K := by
  obtain ⟨p,hp,hx,hv⟩ := arr_attained U hq.1 (cut_range hq).2.le ha
  obtain ⟨k,hk,_⟩ := ticket_iff.mp hv
  rw [← hx]
  exact h.2.2.1 p hp (by rw [← hk]; exact hs k)

lemma near_bounds (U : UprightPaths.{u}) (hq : d.Quiet) (ha : d.Active)
    (h : d.Bounds K R) : Near d R := by
  have hz := occupied U hq h (l := d.list) (x := d.o.2) (a := d.A) (fun k => .inr ⟨k,rfl⟩) ha.1
  intro x y hx hy
  have hx' : |(x:ℝ) - d.o.2| ≤ 2 := by exact_mod_cast hx
  apply h.2.2.2 x y
  · rw [abs_le] at hz hx' ⊢; constructor <;> linarith
  rw [abs_le] at hx hy ⊢; omega

end TetrominoDeposition.Sh.Upright.Witness
