/-
Le Chen. The normalized path score and the offset carried to the next slab. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Cell.PhysicalStrictDrop.Record

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace TetrominoDeposition.Cell.PhysicalStrictDrop

open Graphical

def charge (t : Time) (v b p : ℝ) (x y q : ℤ) : ℝ :=
  ((q:ℝ) - (t:ℝ)*v)/b + p * (((x:ℝ) - y)/b^2 - 1)

def pathScore (t : Time) (v b p : ℝ) (j : ℕ) (x y q : ℤ) : ℝ :=
  ((q:ℝ) + p/b*((x:ℝ)-y) - ((j*t : Time):ℝ)*v)/b - j*p

lemma score_split (t : Time) (v b p : ℝ) (j : ℕ) (x k y q r : ℤ) :
    pathScore t v b p (j+1) x y (q+r) =
      charge t v b p k y r + pathScore t v b p j x k q := by
  simp only [pathScore,charge,NNReal.coe_mul,NNReal.coe_natCast,Int.cast_add,
    Nat.cast_add,Nat.cast_one,NNReal.coe_add,NNReal.coe_one,div_eq_mul_inv]
  ring

variable {n : Counts} {a : Marks} {G : Reader} {w t : Time}
  {v b ζ p l z : ℝ} {k y r : ℤ}

/-- The penalty pays for the change of record and the new offset,
after subtracting the offset already paid for at the previous step. -/
lemma charge_step (hn : good n) (hg : Reads G t v b ζ p l)
    (hb : 0 < b) (hz : 0 < ζ) (hl : 0 < l)
    (hw : r ∈ weightsAt n a w (w+t) k y) (hy : |(y:ℝ) - z| ≤ ζ*b^2) :
    ∃ i : ℤ, |(k:ℝ) - (z + (1+ζ*i)*b^2)| ≤ ζ*b^2 ∧
      charge t v b p k y r - l * offset b y z ≤
        G w z (n,a) - l*ζ/3*|(i:ℝ)| - l * offset b k (z + (1+ζ*i)*b^2) := by
  obtain ⟨i,hi,he⟩ := next_band hb hz k y z
  have h : charge t v b p k y r + l * |((k:ℝ)-y)/b^2 - 1| ≤ G w z (n,a) :=
    (hg.best w z n a hn).2 ⟨k,y,r,hw,hy,rfl⟩
  exact ⟨i,hi,by linarith only [h,mul_le_mul_of_nonneg_left he hl.le]⟩

end TetrominoDeposition.Cell.PhysicalStrictDrop
