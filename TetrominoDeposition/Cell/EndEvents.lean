/-
Le Chen. The common speed on the line, its mean formula and its response to tilt. Book,
Chapter 4.
-/
module

public import TetrominoDeposition.Cell.EscapeDepth

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark}
  {side : EndFixed} {u v ε : ℝ} {z : ℤ} {t : Time}

def endSites (K m : ℕ) := Finset.Icc (-((4*K*m:ℕ):ℤ)) ((4*K*m:ℕ):ℤ)

def lowOrigin (N : Ω → Counts) (B : Ω → Marks) (side : EndFixed) (u a : ℝ) (m : ℕ) :=
  {ω | scoreFromZero N B side u 0 m ω / (m:ℝ) < a}

def highOpposite (N : Ω → Counts) (B : Ω → Marks)
    (side : EndFixed) (u b : ℝ) (K m : ℕ) :=
  ⋃ x ∈ endSites K m, {ω | b < scoreFromZero N B (opposite side) u x m ω / (m:ℝ)}

lemma gap_cover (h : Clocks P N) (B : Ω → Marks) (side : EndFixed)
    (u : ℝ) {a b : ℝ} (hba : b < a) (K m : ℕ) :
    1 ≤ P.real (lowOrigin N B side u a m) + P.real (deepAtZero N side K m) +
      P.real (highOpposite N B side u b K m) := by
  let L := lowOrigin N B side u a m
  let D := deepAtZero N side K m
  let H := highOpposite N B side u b K m
  have he : P.real Set.univ ≤ P.real ((L ∪ D) ∪ H) := by
    refine real_event_le ?_
    filter_upwards [search_event h] with ω hw
    intro _
    by_cases h₁ : ω ∈ L
    · exact .inl (.inl h₁)
    by_cases h₂ : ω ∈ D
    · exact .inl (.inr h₂)
    obtain ⟨x,hx,he⟩ := opposite_candidate hw.1 hw.2 (B ω) (initialWindow m) side u
    have hd : scoreDepth (N ω) 0 (initialWindow m) side ≤ K*m := le_of_not_gt h₂
    have he' : |x| ≤ ((4*K*m:ℕ):ℤ) := by
      refine hx.trans ?_
      rw [mul_assoc]
      exact_mod_cast Nat.mul_le_mul_left 4 hd
    have ha : a ≤ scoreFromZero N B side u 0 m ω / (m:ℝ) := le_of_not_gt h₁
    right
    refine mem_biUnion (show x ∈ endSites K m from Finset.mem_Icc.mpr (abs_le.mp he')) ?_
    exact (hba.trans_le ha).trans_le (div_le_div_of_nonneg_right he (by positivity))
  rw [probReal_univ] at he
  exact (he.trans (measureReal_union_le _ _)).trans (add_le_add_left (measureReal_union_le _ _) _)

end TetrominoDeposition.Cell
