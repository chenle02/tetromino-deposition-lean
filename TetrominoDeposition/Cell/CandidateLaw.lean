/-
Le Chen. Rate-two candidates with independent fair retention. For the fixed-fraction meeting
argument, Chapter 13.
-/
module

public import TetrominoDeposition.Cell.CandidateMasks
public import TetrominoDeposition.Cell.Regroup

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {n : Counts} {K : Bits} {i : ℤ} {t s : Time} {w : Set Time} {k : ℕ}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits}

lemma portion_array (h : MarkedClocks unitInterval.half P N B) :
    iIndepFun (fun j : ℤ × Bool => fun ω => portion j.2 (N ω) (B ω) j.1) P := by
  let d := fun v : Time → ℕ => fun t : Time => v (2*t)
  have hm : Measurable d := Measurable.of_eval fun t => measurable_pi_apply (2*t)
  exact (channels_independent h).comp (fun _ => d) (fun _ => hm)

lemma portion_indep (h : MarkedClocks unitInterval.half P N B) :
    IndepFun (fun ω => portion true (N ω) (B ω))
      (fun ω => portion false (N ω) (B ω)) P := by
  have hm : Measurable (fun ω (j : ℤ × Bool) => portion j.2 (N ω) (B ω) j.1) :=
    Measurable.of_eval fun j => (portion_meas h j.2).eval
  have hi := regroup hm (portion_array h) (K:=fun _ : Bool => ℤ)
    (fun e i => (i,e)) (by rintro ⟨a,i⟩ ⟨b,j⟩ h'; simp only [Prod.mk.injEq] at h'; rcases h' with ⟨rfl,rfl⟩; rfl)
  exact hi.indepFun (show true ≠ false by decide)

lemma half_duration (e : Bool) (s t : Time) :
    intensity unitInterval.half e * (2*t - 2*s) = t - s := by
  have he : intensity unitInterval.half e * 2 = 1 := by
    have hhalf : (fraction unitInterval.half : ℝ) = 1/2 := rfl
    cases e
    · change (1 - fraction unitInterval.half) * 2 = 1
      apply NNReal.eq
      rw [NNReal.coe_mul,NNReal.coe_sub (fraction_le _),hhalf]
      norm_num
    · change fraction unitInterval.half * 2 = 1
      apply NNReal.eq
      rw [NNReal.coe_mul,hhalf]
      norm_num
  rw [← mul_tsub,← mul_assoc,he,one_mul]

end TetrominoDeposition.Cell
