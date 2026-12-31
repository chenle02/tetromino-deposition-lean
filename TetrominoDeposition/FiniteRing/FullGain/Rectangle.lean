/-
Le Chen. L:full-gain. At each count every translate of the next footprint meets a highest
site. Book, Chapter 7.
-/
module

public import TetrominoDeposition.FiniteRing.FullGain.Launch
public import TetrominoDeposition.FiniteRing.FullGain.Census
public import TetrominoDeposition.FiniteRing.FullGain.Hit

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.FiniteRing.Gain

open Graphical TetrominoDeposition.Ring

variable {L : ℕ} [NeZero L] {p : Shape}

omit [NeZero L] in
lemma rectangle (hp : ExceptionalShape L p) (b : Bool) :
    ∀ j ∈ footprint (p,b), ∀ i ∈ footprint (p,b),
    weight (p,b) j i = (pieceHeight (p,false) : ℤ) := by
  rcases hp with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> cases b <;> decide

def Level (p : Shape) (f : Surface L) (v : ℝ) : Prop :=
  peak f = v ∧ ∀ b : ZMod L, ∃ i ∈ footprint (p,false), f (b+i) = v

lemma start (p : Shape) : Level (L := L) p 0 0 := by
  obtain ⟨k,hk⟩ := Landing.exists_floor_offset p
  exact ⟨by obtain ⟨x,hx⟩ := peak_attained (0 : Surface L); exact hx,
    fun _ => ⟨k,Landing.in_foot (p,false) hk,rfl⟩⟩

lemma flat_on (hp : ExceptionalShape L p) {a : Letter L} (hs : a.2.1 = p)
    (hw : Landing.width (p,false) < L) {f : Surface L} {v : ℝ} (hv : Level p f v)
    (j : ℤ) (hj : j ∈ footprint a.2) :
    launch f a (a.1+j) = v + pieceHeight (p,false) := by
  rcases a with ⟨z,q,b⟩
  change q = p at hs
  subst q
  obtain ⟨i,hi,hi'⟩ := hv.2 z
  have hi'' : i ∈ readers (p,b) := (step_bounds (p,b) i hi).1
  have h := (Cell.real_row hj (fun c => f (z+c))).2
    (Set.mem_image_of_mem (fun c : ℤ => f (z+c) + (weight (p,b) j c : ℝ)) hi'')
  have he := rectangle hp b j hj i hi
  rw [he, Int.cast_natCast, hi'] at h
  apply le_antisymm
  · simpa only [pieceHeight,hv.1] using bound (a := (z,(p,b))) hw f (z+j)
  · rw [on_foot (a := (z,(p,b))) hw hj]
    exact h

lemma advance (hL : 3 ≤ L) (hp : ExceptionalShape L p) {a : Letter L}
    (hs : a.2.1 = p) (hw : Landing.width (p,false) < L) {f : Surface L} {v : ℝ}
    (hv : Level p f v) : Level p (launch f a) (v + pieceHeight (p,false)) := by
  have all (b : ZMod L) : ∃ i ∈ footprint (p,false),
      launch f a (b+i) = v + pieceHeight (p,false) := by
    have hd : b - a.1 ∈ differences L (p,false) :=
      by rw [(census L hL (p,false) hw).mpr hp]; exact Set.mem_univ _
    obtain ⟨j,i,hj,hi,he⟩ := hd
    have he' : b + i = a.1 + j := by
      rw [Int.cast_sub] at he
      rw [← sub_add_cancel b a.1, ← he]
      abel
    have hj' : j ∈ footprint a.2 := by
      unfold footprint
      rw [hs]
      exact Landing.in_foot (p,false) hj
    exact ⟨i,Landing.in_foot (p,false) hi,he' ▸ flat_on hp hs hw hv j hj'⟩
  refine ⟨le_antisymm ?_ ?_, all⟩
  · obtain ⟨x,hx⟩ := peak_attained (launch f a)
    have hw' : Landing.width a.2 < L := by simpa only [Landing.width, hs] using hw
    exact hx.le.trans (by simpa only [pieceHeight,hs,hv.1] using bound hw' f x)
  · obtain ⟨i,_,hi⟩ := all 0
    exact hi.ge.trans (le_peak _ _)

lemma timeline (hL : 3 ≤ L) (hp : ExceptionalShape L p)
    (hw : Landing.width (p,false) < L) {z : Stream L} (hz : ∀ n, (z n).2.1 = p) (n : ℕ) :
    Level p (height z n) (n * (pieceHeight (p,false) : ℝ)) := by
  induction n with
  | zero => simpa [height,run] using start (L := L) p
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, height, List.range_succ, List.map_append,
      List.map_singleton, run_snoc]
    exact advance hL hp (hz n) hw ih

end TetrominoDeposition.FiniteRing.Gain
