/-
Le Chen. Local observations of one-cell scores on the line. Book, Chapter 14, physical clock.
-/
module

public import TetrominoDeposition.Cell.PatternMass

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {A K : Finset ℤ} {i j : ℤ} {p : Tag} {u t r θ : ℝ}

variable {M : Ω → Marks} {a b : Time}

abbrev tags (K : Finset ℤ) := K ×ˢ (Finset.univ : Finset Bool)

lemma tag_sum (α : unitInterval) (K : Finset ℤ) :
    ∑ p ∈ tags K, (intensity α p.2:ℝ) = K.card := by
  simp only [tags,Finset.sum_product,intensity_sum,Finset.sum_const,nsmul_eq_mul,mul_one]

def afterRecord (N : Ω → Counts) (M : Ω → Marks) (b : Time) :=
  resumeAt b ∘ recordOf N M

omit [IsProbabilityMeasure P] in
lemma after_meas (h : Inputs (cellLaw α) P N M) (b : Time) :
    Measurable (afterRecord N M b) := (resume_meas b).comp (record_meas h)

lemma quiet_mass (h : Inputs (cellLaw α) P N M) (K : Finset ℤ) (a b : Time) :
    P.real (afterRecord N M b ⁻¹' quietSet K a) = voidProb K a :=
  (fresh_mass h _ _ (quiet_meas _ _)).trans (zero_pattern h.1 _ _)

lemma single_mass (h : Inputs (cellLaw α) P N M) (hp : p ∈ tags K) (a b : Time) :
    P.real (afterRecord N M b ⁻¹' singleSet K a p) =
      voidProb K a * a * (intensity α p.2 : ℝ) := by
  have hi : p.1 ∈ K := (Finset.mem_product.mp hp).1
  rw [afterRecord,fresh_mass h _ _ (single_meas _ _ _)]
  have hm : MeasurableSet {m : Marks | m (p.1,0) = cell p.2} :=
    (measurable_pi_apply _ (measurableSet_singleton _))
  change P.real ((N ⁻¹' patternOn K a (spikeCount p.1)) ∩
    M ⁻¹' {m | m (p.1,0) = cell p.2}) = _
  rw [independent_test h.2.2.1 (pattern_meas _ _ _) hm,one_pattern h.1 hi,← cell_weight]
  have hM : Measurable (fun ω => M ω (p.1,0)) := h.2.1.eval
  have he : P.map (fun ω => M ω (p.1,0)) = cellLaw α := (h.2.2.2.2 _).map_eq
  rw [measureReal_def,measureReal_def (cellLaw α),← he,Measure.map_apply hM
    (measurableSet_singleton _)]
  rfl

end TetrominoDeposition.Cell
