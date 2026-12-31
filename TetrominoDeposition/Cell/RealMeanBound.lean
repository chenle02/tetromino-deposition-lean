/-
Le Chen. The common speed on the line, its mean formula and its response to tilt. Book,
Chapter 4.
-/
module

public import TetrominoDeposition.Cell.MultipleMean

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark}
  {side : EndFixed} {u v ε : ℝ} {z : ℤ} {t : Time}

variable [IsProbabilityMeasure μ]

lemma mean_below_speed (h : Inputs μ P N B) (side : EndFixed) (u : ℝ) (z : ℤ) (t : Time) :
    (∫ ω, scoreFromZero N B side u z t ω ∂P) ≤ lineSpeed P N B side u * (t : ℝ) := by
  rw [(same_score h side u t z).integral_eq]
  let v := lineSpeed P N B side u
  let a := ∫ ω, scoreFromZero N B side u 0 t ω ∂P
  by_contra! ht
  have ha : 0 < a - v * (t : ℝ) := sub_pos.mpr ht
  obtain ⟨m,hm⟩ := exists_nat_gt (v / (a - v * (t : ℝ)))
  have he := (div_lt_iff₀ ha).mp hm
  have hl : (m : ℝ)*a ≤ v * (((m:Time)*t : Time) + 1 : ℝ) :=
    (multiple_mean h side u t m z).trans (mean_next h side u z (m*t))
  rw [NNReal.coe_mul,NNReal.coe_natCast] at hl
  linarith

lemma ratio_lub (h : Inputs μ P N B) (side : EndFixed) (u : ℝ) (z : ℤ) :
    IsLUB (meanRatio P N B side u z '' Set.Ioi 0) (lineSpeed P N B side u) := by
  constructor
  · rintro _ ⟨t,ht,rfl⟩
    exact (div_le_iff₀ (show (0:ℝ) < t from ht)).mpr (mean_below_speed h side u z t)
  · intro a ha
    by_contra! he
    obtain ⟨t,ht,hh⟩ := speed_witness he
    have hle := (div_le_iff₀ (show (0:ℝ) < t from ht)).mp (ha (mem_image_of_mem _ ht))
    rw [(same_score h side u t z).integral_eq] at hle
    exact hh.not_ge hle

end TetrominoDeposition.Cell
