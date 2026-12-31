/-
Le Chen. Pricing an interior competitor by its full pair. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.CylSlice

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
  rw [splice_join_reward,splice_join_reward,he.2.2,hf.2.2]
  push_cast
  linarith only [show (q.reward:ℝ) ≤ p.reward by exact_mod_cast hr]

end CylLedger

end TetrominoDeposition.Shells.Interior
