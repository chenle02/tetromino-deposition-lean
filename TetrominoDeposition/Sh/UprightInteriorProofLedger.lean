/-
Le Chen. T:sh-order, I10j, P:sh-bar-count V.3. Book, Chapters 16 and 20. Lift a priced
interior path and restrict a retained path without losing slack. Adapted from Shells,
Interior.CylSlice, Interior.CylLift, Interior.CylLower, Interior.CylCut, Interior.CylCost.
-/
module

public import TetrominoDeposition.Sh.UprightInteriorProofExit
public import TetrominoDeposition.Sh.UprightInteriorProofTables

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior.BarIn

open Cell (AxisZ Tag)
open Variables (Scales Shape)
open Diameter

section CylSlice

structure CylLedger (a T y W w s l : ℝ) (X : AxisZ) (U V : CylTable) : Prop where
  cut : Cutting X
  fin : FiniteSearch X
  slice : Slice a T s l
  firstTable : tableAt (before a) (before s) (siteWindow y W) X U
  lastTable : tableAt (after (s+l)) (after (a+T)) (siteWindow y W) X V
  inside : ExitPiece s l y W w X

end CylSlice

section CylLift

namespace CylLedger

variable {m : ℕ} {a T y W w s l b : ℝ} {X : AxisZ} {U V : CylTable}
  {ends : Fin m → ℤ × ℤ} {r : Fin m → ℝ} {p q : History} {z : ℝ}

/-- Any interior score can be matched or improved by a full confined
score, using the original pair corresponding to that interior offer. -/
lemma lift (h : CylLedger a T y W w s l X U V)
    (hq : Scores (slab s l X) (cylOffers ends r (siteWindow y w) U V) q z) :
    ∃ p t, Scores (Confined a T y W X) (Pairs ends r) p t ∧ z ≤ t := by
  obtain ⟨hs,_,⟨hi,hj,i,u,v,hu,hv,rfl⟩,rfl⟩ := hq
  obtain ⟨p,⟨hp,cp⟩,hx,hy,hr⟩ := h.inside q hs hi hj
  obtain ⟨j,⟨hj,cj⟩,he⟩ := (h.firstTable _).mp hu
  obtain ⟨k,⟨hk,ck⟩,hf⟩ := (h.lastTable _).mp hv
  simp only [Prod.mk.injEq] at he hf
  have ha := he.2.1.trans hx.symm
  have hb := hy.trans hf.1.symm
  obtain ⟨hjp,h₁⟩ := splice_two h.cut hj hp ha
  obtain ⟨hjp',h₂⟩ := splice_two h.cut hjp hk (h₁.trans hb)
  have hconf := cyl_join h.cut hjp hk (h₁.trans hb) (cyl_join h.cut hj hp ha cj cp) ck
  refine ⟨_,_,⟨⟨hjp',hconf⟩,r i,⟨i,?_,rfl⟩,rfl⟩,?_⟩
  · rw [h₂]
    change ends i = (j.start,k.finish)
    rw [he.1,hf.2.1]
  rw [splice_join_reward,splice_join_reward,pay_eq j,pay_eq k,he.2.2,hf.2.2]
  linarith only [hr]

end CylLedger

end CylLift

section CylLower

namespace CylLedger

variable {m : ℕ} {a T y W w s l b : ℝ} {X : AxisZ} {U V : CylTable}
  {ends : Fin m → ℤ × ℤ} {r : Fin m → ℝ} {p q : History} {z : ℝ}

lemma lower (h : CylLedger a T y W w s l X U V)
    (hp : Scores (Confined a T y W X) (Pairs ends r) p z)
    (hw : p.Confined none (siteWindow y w)) :
    Scores (slab s l X) (cylOffers ends r (siteWindow y w) U V) (cylPiece s l p) z := by
  obtain ⟨⟨hp,hc⟩,_,⟨i,he,rfl⟩,rfl⟩ := hp
  have hh := h.slice.within hp
  obtain ⟨hl,h₁,h₂,hr,h₃,h₄⟩ := splice_outer h.cut hp (.inl rfl) (.inr (.inl rfl)) hh
  have hc₁ := cyl_restrict h.cut hp.1 hc hp.1.1 (.inl rfl)
    (show p.Within p.first (before s) from ⟨le_rfl,hh.1,hh.2.1.trans hh.2.2⟩)
  have hc₂ := cyl_restrict h.cut hp.1 hc (.inr (.inl rfl)) hp.1.2.1
    (show p.Within (after (s+l)) p.last from ⟨hh.1.trans hh.2.1,hh.2.2,le_rfl⟩)
  obtain ⟨hs,hx,hy⟩ := h.slice.restrict h.cut hp
  obtain ⟨hi,hj⟩ := h.slice.window h.cut hp hw
  let u := (p.restrict p.first (before s)).barNum
  let v := (p.restrict (after (s+l)) p.last).barNum
  have hu : ((ends i).1,(cylPiece s l p).start,u) ∈ U := by
    apply (h.firstTable _).mpr
    exact ⟨_,⟨hl,hc₁⟩,by rw [h₁,h₂,hx,he]⟩
  have hv : ((cylPiece s l p).finish,(ends i).2,v) ∈ V := by
    apply (h.lastTable _).mpr
    exact ⟨_,⟨hr,hc₂⟩,by rw [h₃,h₄,hy,he]⟩
  refine ⟨hs,r i + (u:ℝ)/4 + (v:ℝ)/4,⟨hi,hj,i,u,v,hu,hv,rfl⟩,?_⟩
  unfold u v
  rw [splice_reward h.cut hp.1 (.inl rfl) (.inr (.inl rfl)) hh]
  unfold cylPiece
  simp only [pay_eq]
  ring

lemma retain (h : CylLedger a T y W w s l X U V)
    (hp : Retained a T y W w b ends r X p) :
    Contender (slab s l X) (cylOffers ends r (siteWindow y w) U V) b (cylPiece s l p) := by
  obtain ⟨⟨_,⟨m,t,hm,hs,rfl⟩,hb⟩,hw⟩ := hp
  obtain ⟨n,e,r',_,he⟩ := cyl_offers_list ends r (siteWindow y w) U V
  refine cyl_compete h.fin ⟨n,e,r',he⟩ (h.lower hs hw) ?_
  intro q u hu
  obtain ⟨p',w',hp',hh⟩ := h.lift hu
  linarith only [hh,hb,(maximum_iff.mp hm).2 _ _ hp']

end CylLedger

end CylLower

section CylCut

variable {m : ℕ} {a T y W w s l b : ℝ} {X : AxisZ}
  {ends : Fin m → ℤ × ℤ} {r : Fin m → ℝ} {p : History}

lemma cyl_slab (hp : Retained a T y W w b ends r X p) : slab a T X p := by
  obtain ⟨⟨_,⟨_,_,_,hs,_⟩,_⟩,_⟩ := hp
  exact hs.1.1

lemma cyl_ledger (hs : Slice a T s l) (hc : Cutting X) (hf : FiniteSearch X)
    (he : ExitPiece s l y W w X) :
    ∃ U V, CylLedger a T y W w s l X U V := by
  obtain ⟨U,hU⟩ := table_exists (a := before a) (b := before s) hc hf (site_finite y W)
  obtain ⟨V,hV⟩ := table_exists (a := after (s+l)) (b := after (a+T)) hc hf (site_finite y W)
  exact ⟨U,V,hc,hf,hs,hU,hV,he⟩

lemma cyl_control {K H : ℝ} (hw : w ≤ K) (hb : b ≤ H)
    (hs : Slice a T s l) (hc : Cutting X) (hf : FiniteSearch X)
    (he : ExitPiece s l y W w X) (hp : Retained a T y W w b ends r X p) :
    Own s l y K H X (cylPiece s l p) := by
  obtain ⟨_,_,h⟩ := cyl_ledger hs hc hf he
  obtain ⟨hi,hj⟩ := hs.window hc (cyl_slab hp) hp.2
  have ho := cyl_own hf (h.retain hp) hi hj
  obtain ⟨i,j,d,hd,hd'⟩ := ho
  exact ⟨le_trans i hw,le_trans j hw,d,hd,hd'.trans hb⟩

end CylCut

section CylCost

variable {s l y K R : ℝ} {X : AxisZ} {S : Scales} {v : ℝ} {p : History}

def Costly (S : Scales) (v s l y K R : ℝ) (X : AxisZ) : Prop :=
  ∃ p, Own s l y (K*S.W l) (S.B l) X p ∧ ¬ RangeCost S v (l/8) R p

lemma cyl_cost (hl : 0 < l) (hc : Cutting X) (hp : slab s l X p)
    (hr : RangeCost S v (l/8) R p) : p.bandCost v ≤ R*S.B l := by
  have hh := hp.1.2.2.1
  have h₁ : p.On none p.first := ⟨hp.1.1,le_rfl,hh⟩
  have h₂ : p.On none p.last := ⟨hp.1.2.1,hh,le_rfl⟩
  have he : time p.last - time p.first = l := by
    rw [hp.2.1,hp.2.2]
    exact add_sub_cancel_left _ _
  have hm := hr p.first p.last h₁ h₂ hh (by rw [he]; linarith)
  have hw := hm.1
  rw [he] at hw
  have ht := splice_cost hc hp.1 hp.1.1 hp.1.2.1 ⟨le_rfl,hh,le_rfl⟩ v
  rw [splice_cost_zero hc hp.1 h₁,splice_cost_zero hc hp.1 h₂,zero_add,add_zero] at ht
  exact (ht.trans_le (le_abs_self _)).trans hw

lemma cyl_cheap {a T W w b : ℝ} {m : ℕ} {e : Fin m → ℤ × ℤ} {r : Fin m → ℝ}
    (hW : 0 < S.W l) (hB : 0 < S.B l) (hw : w ≤ K*S.W l) (hb : b ≤ S.B l)
    (hs : Slice a T s l) (hc : Cutting X) (hf : FiniteSearch X)
    (he : ExitPiece s l y W w X) (hn : ¬ Costly S v s l y K R X)
    (hp : Retained a T y W w b e r X p) :
    slab s l X (cylPiece s l p) ∧ (cylPiece s l p).start ∈ siteWindow y (max K R*S.W l) ∧
      (cylPiece s l p).bandCost v ≤ max K R*S.B l := by
  have ho := cyl_control hw hb hs hc hf he hp
  have hr := of_not_not (fun h => hn ⟨_,ho,h⟩)
  have ht := (hs.restrict hc (cyl_slab hp)).1
  exact ⟨ht,le_trans ho.1 (mul_le_mul_of_nonneg_right (le_max_left _ _) hW.le),
    (cyl_cost hs.pos hc ht hr).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hB.le)⟩

end CylCost

end TetrominoDeposition.Shells.Interior.BarIn
