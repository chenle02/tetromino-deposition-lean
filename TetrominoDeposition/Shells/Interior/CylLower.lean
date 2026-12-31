/-
Le Chen. The interior offer retains every tested path. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.CylLift

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ Tag)
open Variables (Scales Shape)
open Diameter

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
  let u := (p.restrict p.first (before s)).reward
  let v := (p.restrict (after (s+l)) p.last).reward
  have hu : ((ends i).1,(cylPiece s l p).start,u) ∈ U := by
    apply (h.firstTable _).mpr
    exact ⟨_,⟨hl,hc₁⟩,by rw [h₁,h₂,hx,he]⟩
  have hv : ((cylPiece s l p).finish,(ends i).2,v) ∈ V := by
    apply (h.lastTable _).mpr
    exact ⟨_,⟨hr,hc₂⟩,by rw [h₃,h₄,hy,he]⟩
  refine ⟨hs,r i + u + v,⟨hi,hj,i,u,v,hu,hv,rfl⟩,?_⟩
  unfold u v
  rw [splice_reward h.cut hp.1 (.inl rfl) (.inr (.inl rfl)) hh]
  unfold cylPiece
  push_cast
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

end TetrominoDeposition.Shells.Interior
