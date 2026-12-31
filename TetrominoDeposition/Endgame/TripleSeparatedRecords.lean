/-
Le Chen. Two disjoint sets of site records. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.TripleSeparatedFields

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal

namespace TetrominoDeposition.Endgame.Triple.Separation

open Graphical

open Classical in
def retain (S : Set ℤ) (z : S → Site) (i : ℤ) : Site :=
  if h : i ∈ S then z ⟨i,h⟩ else default

def unpack (S : Set ℤ) (z : S → Site) : WindowRecord :=
  ((fun i => (retain S z i).1.1, fun p => (retain S z p.1).1.2 p.2),
    fun i => (retain S z i).2)

lemma unpack_meas (S : Set ℤ) : Measurable (unpack S) := by
  have h (i : ℤ) : Measurable (fun z => retain S z i) := by
    by_cases hi : i ∈ S
    · simpa only [retain, dite_eq_left hi] using
        (measurable_pi_apply (⟨i,hi⟩ : S) (X := fun _ => Site))
    · simp only [retain, dite_eq_right hi]
      exact measurable_const
  exact ((Measurable.of_eval fun i => (h i).fst.fst).prodMk
    (Measurable.of_eval fun p : ℤ × ℕ => (measurable_pi_apply p.2).comp (h p.1).fst.snd)).prodMk
    (Measurable.of_eval fun i => (h i).snd)

variable {Ω : Type*}

def record (S : Set ℤ) (data : LocalData Ω) (w : Ω × Profile ℝ) : WindowRecord :=
  unpack S (fun i => field data w i)

lemma record_at {S : Set ℤ} (data : LocalData Ω) (w : Ω × Profile ℝ)
    {i : ℤ} (hi : i ∈ S) :
    let z := record S data w
    data.N w.1 i = z.1.1 i ∧ (∀ j, data.A w.1 (i,j) = z.1.2 (i,j)) ∧
      z.2 i = bonds w.2 i := by
  simp [record, unpack, retain, hi, field, Cell.siteBits]

lemma record_split [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {data : LocalData Ω} {α : unitInterval} {ν : Gaussian.Law} [IsProbabilityMeasure ν]
    {D : ℝ≥0} (hc : MarkedClocks α P data.N data.A) (hw : Gaussian.Walk ν D)
    (S : Set ℤ) : IndepFun (record S data) (record Sᶜ data) (P.prod ν) :=
  (iIndepFun.indepFun_set S Sᶜ disjoint_compl_right
    (field_indep hc hw) (fun _ => (field_meas hc).eval)).comp (unpack_meas S) (unpack_meas Sᶜ)

end TetrominoDeposition.Endgame.Triple.Separation
