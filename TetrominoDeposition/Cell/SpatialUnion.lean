/-
Le Chen. Ranges on a regular partition of a maximizing path. Book, Chapter 14. Fixed positive
fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.SpatialIntervals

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

variable {m : Marks} {i j k : ℤ} {f : Finset ℝ} {F J : ℝ} {t₀ t₁ t₂ : Time}

lemma spatial_union (hb : stripBound P N M v s w J e B) (hJ : 0 < J)
    (he : 0 < e) (hB : 0 ≤ B) (ν : ℝ) (d t : Time) :
    P.real (spatialFailure N M v d ν J w e t s) ≤ 4*B := by
  let X := ν*((d:ℝ)-((t+s:Time):ℝ))
  let F := fun i : ℕ => stripHigh N M v t s w J (((i:ℝ)+1)*e)
  let G := fun i : ℕ => F i (X+i*J) ∪ F i (X-((i:ℝ)+1)*J)
  have h₁ (i : ℕ) : P.real (G i)*((i:ℝ)+1)^2 ≤ 2*B := by
    have hp : (1:ℝ) ≤ (i:ℝ)+1 := by simp
    have h₂ := hb t (X+i*J) _ hp
    have h₃ := hb t (X-((i:ℝ)+1)*J) _ hp
    refine (mul_le_mul_of_nonneg_right (measureReal_union_le _ _) (sq_nonneg _)).trans ?_
    rw [add_mul,two_mul]
    exact add_le_add h₂ h₃
  have h₂ := square_union G (by positivity) h₁
  rw [← mul_assoc,show (2:ℝ)*2 = 4 by norm_num] at h₂
  refine (measureReal_mono ?_).trans h₂
  intro ω h
  change ¬ spatialTest _ _ _ _ _ _ _ _ _ _ at h
  unfold spatialTest at h
  push Not at h
  obtain ⟨Z,hZ,y,hy,hh⟩ := h
  obtain ⟨i,hi,hi'⟩ := spatial_index hJ (show |(y:ℝ)-X| ≤ Z from hy)
  have hp : (s:ℝ)*v w + 56*(((i:ℝ)+1)*e) <
      lineScore (N ω) (marks (M ω)) y (spanWindow t s) .output w := by
    linarith only [hh,mul_le_mul_of_nonneg_left hi he.le,
      mul_nonneg he.le (div_nonneg hZ hJ.le),he]
  exact mem_iUnion.mpr ⟨i,hi'.imp (fun hl => ⟨y,hl,hp⟩) (fun hr => ⟨y,hr,hp⟩)⟩

end Chord

end TetrominoDeposition.Cell
