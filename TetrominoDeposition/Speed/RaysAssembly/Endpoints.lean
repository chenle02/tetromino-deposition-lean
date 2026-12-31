/-
Le Chen. Extend a failed ray to a maximal bounded interval. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Speed.RaysAssembly.Target

@[expose] public section
noncomputable section

open Set
namespace TetrominoDeposition.Speed

namespace FiniteEndpoints

/-- Agreement at two different sites identifies the affine functions. -/
lemma same_line {x y m c p q : ℝ} (lt : x < y)
    (hx : m * x + c = p * x + q) (hy : m * y + c = p * y + q) :
    m = p ∧ c = q := by
  have hz : (m-p) * (y-x) = 0 := by linarith
  have hm := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr lt.ne'))
  subst p
  exact ⟨rfl, add_left_cancel hx⟩

end FiniteEndpoints

theorem finiteEndpoints : FiniteEndpoints := by
  intro g hg hn
  unfold AffineRays at hn
  push Not at hn
  obtain ⟨l,r,m,c,hlr,seg,⟨x,hlx,hx⟩,⟨y,hyr,hy⟩⟩ := hn
  let F := {t | g t = m * t + c}
  have hF : IsClosed F := isClosed_eq hg ((continuous_const.mul continuous_id).add continuous_const)
  let L := {a | a ≤ l ∧ Icc a r ⊆ F}
  let R := {b | r ≤ b ∧ Icc l b ⊆ F}
  have hl : l ∈ L := ⟨le_rfl, fun t ht => seg t ht⟩
  have hr : r ∈ R := ⟨le_rfl, fun t ht => seg t ht⟩
  have low : BddBelow L := ⟨y, fun a ha => le_of_not_gt fun h => hy (ha.2 ⟨h.le,hyr⟩)⟩
  have high : BddAbove R := ⟨x, fun b hb => le_of_not_gt fun h => hx (hb.2 ⟨hlx,h.le⟩)⟩
  let a := sInf L
  let b := sSup R
  have al : a ≤ l := csInf_le low hl
  have rb : r ≤ b := le_csSup high hr
  have ab := al.trans_lt (hlr.trans_le rb)
  have hleft : a ∈ L := by
    refine ⟨al, fun t ht => ?_⟩
    rcases ht.1.eq_or_lt with e|lt
    · subst t
      have sub : L ⊆ F := fun z hz => hz.2 ⟨le_rfl,hz.1.trans hlr.le⟩
      exact (closure_minimal sub hF) (csInf_mem_closure ⟨_,hl⟩ low)
    · obtain ⟨z,hz,hzt⟩ := exists_lt_of_csInf_lt (s := L) ⟨_,hl⟩ lt
      exact hz.2 ⟨hzt.le,ht.2⟩
  have hright : b ∈ R := by
    refine ⟨rb, fun t ht => ?_⟩
    rcases ht.2.eq_or_lt with e|lt
    · subst t
      have sub : R ⊆ F := fun z hz => hz.2 ⟨hlr.le.trans hz.1,le_rfl⟩
      exact (closure_minimal sub hF) (csSup_mem_closure ⟨_,hr⟩ high)
    · obtain ⟨z,hz,htz⟩ := exists_lt_of_lt_csSup (s := R) ⟨_,hr⟩ lt
      exact hz.2 ⟨ht.1,htz.le⟩
  have all : ∀ t ∈ Icc a b, g t = m * t + c := by
    intro t ht
    rcases le_total t r with h|h
    · exact hleft.2 ⟨ht.1,h⟩
    · exact hright.2 ⟨hlr.le.trans h,ht.2⟩
  refine ⟨a,b,m,c,ab,all,?_,?_⟩
  · rintro ⟨u,v,p,q,hu,hv,he⟩
    have ht := lt_min ab hv
    obtain ⟨rfl,rfl⟩ := FiniteEndpoints.same_line ht
      ((all a ⟨le_rfl,ab.le⟩).symm.trans (he a ⟨hu.le,hv.le⟩))
      ((all _ ⟨ht.le,min_le_left _ _⟩).symm.trans (he _ ⟨hu.le.trans ht.le,min_le_right _ _⟩))
    apply hu.not_ge
    apply csInf_le low
    refine ⟨hu.le.trans al, fun z hz => ?_⟩
    rcases le_total z a with h|h
    · exact he z ⟨hz.1,h.trans hv.le⟩
    · exact hleft.2 ⟨h,hz.2⟩
  · rintro ⟨u,v,p,q,hu,hv,he⟩
    have ht := max_lt ab hu
    obtain ⟨rfl,rfl⟩ := FiniteEndpoints.same_line ht
      ((all _ ⟨le_max_left _ _,ht.le⟩).symm.trans (he _ ⟨le_max_right _ _,ht.le.trans hv.le⟩))
      ((all b ⟨ab.le,le_rfl⟩).symm.trans (he b ⟨hu.le,hv.le⟩))
    apply hv.not_ge
    apply le_csSup high
    refine ⟨rb.trans hv.le, fun z hz => ?_⟩
    rcases le_total z b with h|h
    · exact hright.2 ⟨hz.1,h⟩
    · exact he z ⟨hu.le.trans h,hz.2⟩

end TetrominoDeposition.Speed
