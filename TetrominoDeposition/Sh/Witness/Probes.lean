/-
Le Chen. T:sh-order, I12c. The rational probes dominate the actual cut and continuations.
Book, Chapter 20. Uses Exchange.Weights.steps_bdd and adapts cont_le_steps from
Exchange/WitnessSteps.
-/
module

public import TetrominoDeposition.Sh.Witness.Labels
public import TetrominoDeposition.Sh.Witness.Optimal
public import TetrominoDeposition.Sh.Witness.Survival
public import TetrominoDeposition.Bar.BaseProofSteady
public import TetrominoDeposition.Bar.MovingTime
public import TetrominoDeposition.Exchange.WitnessSteps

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

lemma prefix_reach (hq : d.Quiet) (ha : d.Active) : |(d.o.2:ℝ)| ≤ d.reach := by
  let S := ({d.list.j} ∪ range d.list.site : Set ℤ)
  let F (x : ℤ) := |x| + Exchange.PriceIdentity.siteBoxRad d.m d.H x
  have hf : S.Finite := (finite_singleton _).union (finite_range _)
  obtain ⟨B,hB⟩ := (hf.image F).bddAbove
  have hr : (d.r:ℝ) < d.H := (cut_range hq).2
  have hu : arr d.m d.r d.H d.list d.o.2 = ↑d.A := ha.1
  obtain ⟨k,hk⟩ := choice d.list (fun k => (↑(d.list.offer k):WithBot ℝ) +
    quarter (pval d.m edgeMarks d.r d.H d.o.2 (d.list.site k)))
  rw [arr,hk] at hu
  have hv : pval d.m edgeMarks d.r d.H d.o.2 (d.list.site k) ≠ ⊥ := fun e => by
    rw [e,show quarter ⊥ = ⊥ from rfl,WithBot.add_bot] at hu
    exact WithBot.coe_ne_bot hu.symm
  obtain ⟨δ,hδ,hg⟩ := Bar.exists_gap hq.1 d.r d.H (d.list.site k)
  obtain ⟨q,hq₁,hq₂⟩ := exists_rat_btwn
    (show max 0 ((d.H:ℝ)-d.r-δ) < d.H-d.r from max_lt (sub_pos.mpr hr) (sub_lt_self _ hδ))
  obtain ⟨hq₁,hq₃⟩ := max_lt_iff.mp hq₁
  let t := ((d.H:ℝ) - q).toNNReal
  have te : (t:ℝ) = (d.H:ℝ)-q := Real.coe_toNNReal _ (by linarith [d.r.coe_nonneg])
  have he : pval d.m edgeMarks d.r d.H d.o.2 (d.list.site k) =
      pval d.m edgeMarks t d.H d.o.2 (d.list.site k) :=
    Bar.pval_right_quiet hq.1 (NNReal.coe_le_coe.mp (by linarith))
      (NNReal.coe_le_coe.mp (by linarith))
      (fun v hv h => by linarith [hg v hv h.1]) d.o.2 (Finset.mem_singleton_self _)
  rw [he] at hv
  refine le_csSup ?_ ⟨q,d.o.2,d.list.site k,hq₁.le,by linarith [d.r.coe_nonneg],
    .inr ⟨k,rfl⟩,Bar.pval_ne_bot_iff.mp hv,rfl⟩
  refine ⟨(B:ℝ),?_⟩
  rintro _ ⟨q,x,y,_,_,hy,hp,rfl⟩
  have h := Bar.reach_box hq.1 (Bar.pval_ne_bot_iff.mpr hp)
  have hf' : F y ≤ B := hB (mem_image_of_mem F (show y ∈ S from hy))
  have ht : |x| ≤ F y := by
    unfold F
    linarith only [h,abs_sub_abs_le_abs_sub x y]
  exact_mod_cast ht.trans hf'

lemma depth_pos (d : Datum) : 0 ≤ d.depth := by
  refine Real.sSup_nonneg ?_
  rintro _ ⟨_,_,_,k,_,_,_,_,_,rfl⟩
  exact Nat.cast_nonneg _

lemma height_box (U : UprightPaths.{u}) (hq : d.Quiet)
    (hx : |(x:ℝ)| ≤ d.reach + 5) : cont d.m d.r x ∈ Icc 0 d.depth := by
  obtain ⟨p,hp,hs,he,_⟩ := rest U hq.1 d.r x
  rw [← he]
  obtain ⟨⟨q,hq'⟩,hw⟩ := (((U.agreement d.m hq.1).2 0 d.r bot_le x).1 p.finish p.word
    (pay p)).mpr ⟨p,hp,hs,rfl,rfl,rfl⟩
  have hh := (Exchange.Sizes.route_chain hq').1
  have hl : (p.word.count 0 : ℝ) ≤ p.word.length := by exact_mod_cast List.count_le_length
  rw [hw,reward]
  refine ⟨by linarith [Nat.cast_nonneg (α := ℝ) (p.word.count 0)],
    le_trans (b := (p.word.length:ℝ)) (by linarith) ?_⟩
  rcases hc : p.word.length with _ | k
  · simpa using depth_pos d
  rw [hc] at hh
  obtain ⟨t,ht,ht'⟩ := exists_rat_btwn (NNReal.coe_lt_coe.mpr (cut_range hq).2)
  refine le_csSup (Exchange.Weights.steps_bdd hq.1 _) ⟨0,t,x,k,by simp,?_,ht'.le,hx,?_,rfl⟩
  · rw [Rat.cast_zero]; exact d.r.coe_nonneg.trans ht.le
  rw [Rat.cast_zero,Real.toNNReal_zero]
  exact chain_mono hh (Ioc_subset_Ioc_right (NNReal.le_toNNReal_of_coe_le ht.le))

lemma near_depth (U : UprightPaths.{u}) (hq : d.Quiet) (ha : d.Active) : Near d d.depth := by
  have hr := abs_le.mp (prefix_reach hq ha)
  have hm (x : ℤ) (hx : |x-d.o.2| ≤ 2) : cont d.m d.r x ∈ Icc 0 d.depth := by
    have hx' : |(x:ℝ)-d.o.2| ≤ 2 := by exact_mod_cast hx
    apply height_box U hq
    rw [abs_le] at hx' ⊢
    constructor <;> linarith
  intro x y hx hy
  obtain ⟨a,b⟩ := hm x hx
  obtain ⟨c,e⟩ := hm y (by omega)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end TetrominoDeposition.Sh.Upright.Witness
