/-
Le Chen. Ranges on a regular partition of a maximizing path. Book, Chapter 14. Fixed positive
fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.RangeParts

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {H : TailParameters}
  {n : Counts} {b : ℝ} {t u l s d : Time} {x y z : ℤ}
  {v : ℝ → ℝ} {a w h X p e E c D q r V g θ T ξ B C L R ν Z A U Y : ℝ}

variable {m : Marks} {i j k : ℤ} {f : Finset ℝ}

lemma finite_piece (hd : exactDepth n) (ht : s ≤ t) (x y k : ℤ) (m : Marks)
    (d : Time) (ν : ℝ) :
    ∃ B, inRange n m d ν B s t x y k := by
  let D := extent (seek .output n outputs inputs s t y)
  refine ⟨1+4*(D:ℝ)+|(y:ℝ)|+|ν| *((d:ℝ)+t),?_⟩
  rintro p ⟨u,hu,z,i,⟨cs,hcs⟩,j,⟨ls,hls⟩,_,hp⟩
  have h := join_route hu.1 hu.2 hls hcs
  have hh : (ls++cs).length ≤ D :=
    (hd .output outputs inputs s t ht y _).mp (route_search (all_fit m) h .output)
  have h₁ := (route_size hls).1
  simp only [List.length_append] at hh
  have hz : |(z:ℝ)-y| ≤ 4*(D:ℝ) := by
    exact_mod_cast (show |z-y| ≤ 4*(D:ℤ) by omega)
  have hu' : (u:ℝ) ≤ t := hu.2
  have h₂ : |(d:ℝ)-u| ≤ (d:ℝ)+t :=
    abs_le.mpr ⟨by linarith [d.coe_nonneg],by linarith [u.coe_nonneg,t.coe_nonneg]⟩
  have h₃ := mul_le_mul_of_nonneg_left h₂ (abs_nonneg ν)
  rw [← abs_mul] at h₃
  unfold relativeSite at hp
  rw [abs_le] at hz h₃ hp ⊢
  constructor <;> linarith [le_abs_self (y:ℝ),neg_le_abs (y:ℝ)]

end Chord

end TetrominoDeposition.Cell
