/-
Le Chen. Translate a whole pair offer without changing its value. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.SpatialValid
public import TetrominoDeposition.Shells.Interior.LocalWide

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ)
open Variables (Scales)
open Diameter (slab)

open Diameter (Layout Wide)

variable {X : AxisZ} {p : History} {m : ℕ} {ends : Fin m → ℤ × ℤ}
  {r : Fin m → ℝ} {a t d s : ℝ}

def shiftEnds (n : ℤ) (f : Fin m → ℤ × ℤ) (i : Fin m) : ℤ × ℤ :=
  ((f i).1-n,(f i).2-n)

lemma shift_ends_undo (n : ℤ) (f : Fin m → ℤ × ℤ) : shiftEnds (-n) (shiftEnds n f) = f := by
  funext i
  simp [shiftEnds]

lemma shift_scores (n : ℤ)
    (h : Scores (slab a t X) (Pairs ends r) p s) :
    Scores (slab a t (shiftAxis n X)) (Pairs (shiftEnds n ends) r) (shiftPath n p) s := by
  obtain ⟨hp,u,⟨i,he,hi⟩,rfl⟩ := h
  exact ⟨(shift_across n).mpr hp,u,⟨i,by rw [shiftEnds,he,shift_finish]; rfl,hi⟩,
    by rw [shift_reward]⟩

lemma shift_maximum (n : ℤ)
    (h : Maximum (slab a t X) (Pairs ends r) ↑s) :
    Maximum (slab a t (shiftAxis n X)) (Pairs (shiftEnds n ends) r) ↑s := by
  obtain ⟨⟨p,hp⟩,hh⟩ := Diameter.maximum_iff.mp h
  refine Diameter.maximum_iff.mpr ⟨⟨_,shift_scores n hp⟩,fun q v hq => ?_⟩
  have hs := shift_scores (-n) hq
  rw [shift_inverse,shift_ends_undo] at hs
  exact hh _ _ hs

lemma shift_contender (n : ℤ)
    (h : Contender (slab a t X) (Pairs ends r) d p) :
    Contender (slab a t (shiftAxis n X)) (Pairs (shiftEnds n ends) r) d (shiftPath n p) := by
  obtain ⟨_,⟨_,_,hm,hs,rfl⟩,hd⟩ := h
  exact ⟨_,⟨_,_,shift_maximum n hm,shift_scores n hs,rfl⟩,hd⟩

lemma shift_distance (n : ℤ) (p q : History) (c : Layer) :
    ((shiftPath n p).site c : ℝ) - (shiftPath n q).site c = (p.site c : ℝ) - q.site c := by
  rw [shift_site,shift_site,Int.cast_sub,Int.cast_sub,sub_sub_sub_cancel_right]

lemma shift_wide (n : ℤ) {w : ℝ} (h : Wide a t d w (.pairs ends) r X) :
    Wide a t d w (.pairs (shiftEnds n ends)) r (shiftAxis n X) := by
  obtain ⟨c,p,q,hp,hq,hu,hv,hc⟩ := h
  exact ⟨c,_,_,shift_contender n hp,shift_contender n hq,hu,hv,by rwa [shift_distance]⟩

end TetrominoDeposition.Shells.Interior
