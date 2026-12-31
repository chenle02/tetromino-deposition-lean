/-
Le Chen. The cost of reaching other intervals and upper deviations on the line. Book, Chapter
4.
-/
module

public import TetrominoDeposition.Cell.IntervalField

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

def sampleRecord {Ω : Type*} (N : Ω → Counts) (B : Ω → Marks) (ω : Ω) : Scored :=
  ((N ω,B ω),scores (N ω) (B ω))

lemma interval_zero {Ω : Type*} (N : Ω → Counts) (B : Ω → Marks) (ω : Ω)
    (side : EndFixed) (u : ℝ) (b : ℕ) (t : Time) :
    intervalMax side u b t 0 (sampleScores N B ω) = blockScore N B side u b t ω := by
  simp only [intervalMax,blockScore,column,zero_mul,add_zero]
  rfl

lemma charges_le {Ω : Type*} {N : Ω → Counts} (B : Ω → Marks) {ω : Ω}
    (hn : good (N ω)) (hd : exactDepth (N ω)) (side : EndFixed) (u θ : ℝ)
    (b T : ℕ) (s : Finset ℤ) :
    ∑ i ∈ s, charge side u θ b T i (sampleRecord N B ω) ≤
      blockWeight N B side u θ b T ω := by
  classical
  let R := blockRadius (N ω) side b T
  let S := s.filter fun i => (N ω,B ω) ∈ reached side b T i
  let e := intervalExp side u θ b T T 0 (sampleScores N B ω)
  have hs : S ⊆ Finset.Icc (-(R:ℤ)) R := fun i hi =>
    Finset.mem_Icc.mpr (abs_le.mp (reached_radius hn hd (Finset.mem_filter.mp hi).2))
  have hc : S.card ≤ 2*R+1 := by
    refine (Finset.card_le_card hs).trans ?_
    rw [Int.card_Icc]
    omega
  have he : ∑ i ∈ s, charge side u θ b T i (sampleRecord N B ω) = (S.card : ℝ) * e := by
    rw [← nsmul_eq_mul,← Finset.sum_const]
    unfold S
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ => by
      by_cases h : (N ω,B ω) ∈ reached side b T i <;>
        simp [charge,sampleRecord,e,sampleScores,h]
  rw [he]
  unfold e intervalExp
  rw [interval_zero]
  exact mul_le_mul_of_nonneg_right (show (S.card : ℝ) ≤ 2 * (R:ℝ)+1 by exact_mod_cast hc)
    (Real.exp_pos _).le

end TetrominoDeposition.Cell
