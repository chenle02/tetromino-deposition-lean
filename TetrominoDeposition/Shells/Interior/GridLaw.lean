/-
Le Chen. Product law of the signed mesh. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.GridBins
public import TetrominoDeposition.Cell.JointRows
public import TetrominoDeposition.Graphical.Inputs

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ Tag)
open Cell (RecordZ stored)
open Graphical (Counts Time)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Cell.Bits} {α : unitInterval} {a b : ℝ}

private lemma grid_indep (h : MarkedClocks α P N B) (hab : a < b) (n : ℕ) (J : Finset ℤ) :
    iIndepFun (fun c (w : Ω × Ω) =>
      grid a b n J (stored N B w.1,stored N B w.2) c) (P.prod P) := by
  let g := gridBins hab n J
  have m (f : Bool) := (g f).meas.comp (Cell.clocks_meas h)
  have ix := Graphical.pull_indep (measurePreserving_fst (ν := P) (μ := P))
    (fun _ => (m true).eval) ((g true).independent h)
  have iy := Graphical.pull_indep (measurePreserving_snd (ν := P) (μ := P))
    (fun _ => (m false).eval) ((g false).independent h)
  have hp := Cell.join_finite ((m true).comp measurable_fst)
    ((m false).comp measurable_snd) ix iy (indepFun_prod (m true) (m false))
  have hi := hp.comp (fun _ (p : ℕ × ℕ) => decide (0 < p.1 + p.2))
    (fun _ => measurable_of_countable _)
  simpa only [grid,gridCount,stored,comp_apply,comp_def,Cell.storeField,Int.toNat_natCast,
    Cell.Bins.counts,g,gridBins,ite_true,Bool.false_eq_true,ite_false] using! hi

/-- The bit law is a product even when a colour has intensity zero or the
mesh crosses the origin. -/
lemma grid_law (h : MarkedClocks α P N B) (hab : a < b) (n : ℕ) (J : Finset ℤ) :
    let Q := P.map (stored N B)
    let μ := Q.prod Q
    μ.map (grid a b n J) = Measure.pi (fun c => μ.map (fun X => grid a b n J X c)) := by
  have ms := Cell.stored_meas h
  have mf := ms.prodMap ms
  have mg := grid_meas a b n J
  dsimp only
  rw [Measure.map_prod_map P P ms ms,Measure.map_map mg mf]
  have e := (grid_indep h hab n J).map_fun_eq_pi_map fun c =>
    (mg.eval.comp mf).aemeasurable
  refine e.trans (congrArg Measure.pi (funext fun c => ?_))
  exact (Measure.map_map (mg.eval (a := c)) mf).symm

end TetrominoDeposition.Shells.Interior
