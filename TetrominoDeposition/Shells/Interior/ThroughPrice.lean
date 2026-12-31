/-
Le Chen. Price the middle piece by the two prescribed exterior vertices. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.BandTable
public import TetrominoDeposition.Shells.Interior.CylCompete
public import TetrominoDeposition.Shells.Diameter.SpliceJoin
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ)
open Variables (Scales)
open Diameter (slab)

open Diameter (splice_join splice_replace splice_restrict splice_reward splice_nested_reward)

/-- One zero offer for the two vertices on the outer bands. The
induced central prices retain every feasible exterior reward. -/
def vertexPrice (i j : ℤ) (J : Set ℤ) (U V : CylTable) : Price :=
  cylOffers (m := 1) (fun _ => (i,j)) 0 J U V

lemma vertex_price_list (i j : ℤ) (J : Set ℤ) (U V : CylTable) :
    ∃ (n : ℕ) (ends : Fin n → ℤ × ℤ) (r : Fin n → ℝ),
      (∀ u, (ends u).1 ∈ J ∧ (ends u).2 ∈ J) ∧ vertexPrice i j J U V = Pairs ends r :=
  cyl_offers_list _ _ _ _ _

variable {a t y w b s l : ℝ} {X : AxisZ} {p q : History}
  {J : Set ℤ} {U V : CylTable} {c e : Layer}

lemma own_bound (hp : Own a t y w b X p) (hq : slab a t X q)
    (hi : q.start = p.start) (hj : q.finish = p.finish) :
    (q.reward:ℝ) ≤ p.reward + b := by
  obtain ⟨_,_,_,⟨z,_,hm,⟨_,_,⟨i,he,rfl⟩,rfl⟩,rfl⟩,hb⟩ := hp
  have hq' : Scores (slab a t X)
      (Pairs (m := 1) (fun _ => (p.start,p.finish)) (fun _ => 0)) q (0+q.reward : ℝ) :=
    ⟨hq,_,⟨i,by rw [hi,hj],rfl⟩,rfl⟩
  linarith only [(Diameter.maximum_iff.mp hm).2 _ _ hq',hb]

lemma vertex_join {z : ℝ} {i j : ℤ}
    (hc : Cutting X) (hu : outerTable c (before s) J X U)
    (hv : outerTable (after (s+l)) e J X V)
    (hq : Scores (slab s l X) (vertexPrice i j J U V) q z) :
    ∃ r : History, r.Across X none c e ∧ r.start = i ∧ r.finish = j ∧ (r.reward:ℝ) = z := by
  obtain ⟨hq,_,⟨_,_,_,x,y,hx,hy,rfl⟩,rfl⟩ := hq
  obtain ⟨p,hp,_,he⟩ := (hu (i,q.start,x)).mp hx
  obtain ⟨r,hr,_,hf⟩ := (hv (q.finish,j,y)).mp hy
  simp only [Prod.mk.injEq] at he hf
  obtain ⟨w,hw,hi,hj,hg⟩ := splice_join hc hp hq hr he.2.1 hf.1.symm
  refine ⟨w,hw,hi.trans he.1,hj.trans hf.2.1,?_⟩
  simp only [hg,Int.cast_add,he.2.2,hf.2.2,Pi.zero_apply,zero_add]
  exact add_right_comm _ _ _

end TetrominoDeposition.Shells.Interior
