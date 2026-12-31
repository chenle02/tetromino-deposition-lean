/-
Le Chen. Summing the gains over a deterministic time grid. Book, Chapters 13 and 14. For the
comparison of competing sources, Chapter 13 credits the Hexagon preprint contributed by Scott
Armstrong. -/
module

public import TetrominoDeposition.Cell.SidePairs

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {n : Counts} {s t T : Time} {j : ℤ} {r k : ℕ}

def noQuiet (N : Ω → Counts) (s t : Time) (j : ℤ) (side : Bool) (k : ℕ) :=
  ⋂ i ∈ Finset.range k, {ω | pairLoad (N ω) s t j side i ≠ 0}

lemma pair_positive (h : Clocks P N) (hst : s ≤ t) (j : ℤ) (side : Bool) (i : ℕ) :
    P.real {ω | pairLoad (N ω) s t j side i ≠ 0} =
      1 - Real.exp (-(2*((t-s:Time):ℝ))) := by
  have g := load_law h hst {sideSite j side i false,sideSite j side i true}
  rw [Finset.card_pair (two_sites j side i)] at g
  have he := g.measureReal_eq (p:=fun n => n ≠ 0) ((measurableSet_singleton 0).compl)
  refine he.trans ?_
  rw [show {n : ℕ | n ≠ 0} = ({0} : Set ℕ)ᶜ from rfl,
    measureReal_compl (measurableSet_singleton _),probReal_univ]
  simp [poissonMeasure_real_singleton]

lemma noQuiet_mass (h : Clocks P N) (hst : s ≤ t) (j : ℤ) (side : Bool) (k : ℕ) :
    P.real (noQuiet N s t j side k) = (1 - Real.exp (-(2*((t-s:Time):ℝ)))) ^ k := by
  have he : P (noQuiet N s t j side k) =
      ∏ i ∈ Finset.range k, P {ω | pairLoad (N ω) s t j side i ≠ 0} :=
    iIndepFun_iff_measure_inter_preimage_eq_mul.mp (pair_loads_indep h s t j side)
      (Finset.range k) (sets:=fun _ => {a | a ≠ 0}) fun _ _ => (to_countable _).measurableSet
  rw [measureReal_def,he,ENNReal.toReal_prod]
  simp only [← measureReal_def,pair_positive h hst,Finset.prod_const,Finset.card_range]

lemma noQuiet_bound (h : Clocks P N) (hst : s ≤ t) (hw : t-s ≤ 1)
    (j : ℤ) (side : Bool) (k : ℕ) :
    P.real (noQuiet N s t j side k) ≤ Real.exp (-Real.exp (-2) * k) := by
  have hl : ((t-s:Time):ℝ) ≤ 1 := by exact_mod_cast hw
  have he : Real.exp (-2) ≤ Real.exp (-(2*((t-s:Time):ℝ))) :=
    Real.exp_le_exp.mpr (by linarith)
  rw [noQuiet_mass h hst,mul_comm _ (k:ℝ),Real.exp_natCast_mul]
  apply pow_le_pow_left₀
  · exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by simp))
  · linarith [Real.add_one_le_exp (-Real.exp (-2))]

end Competition

end TetrominoDeposition.Cell
