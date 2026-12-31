/-
Le Chen. Independent moving strips for one interval of marked clocks. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.RowParts
public import TetrominoDeposition.Cell.CrossPairs

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval}
  {T t s d l u h : Time} {i j k n : ℕ}
  {c ν a w x y : ℝ} {r v : Time} {o p q z : ℤ} {e : Mark}

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {f g : Film}
  {F G U V : Film → ℝ}
  {b : Bool} {W L : ℕ} {D : Ω → Counts × Marks}

lemma unify_cross (S : Set ℤ) (x y : Catalogue) :
    unifyRows S (bundleRows Sᶜ y,bundleRows S x) = takeRows S x y := by
  apply Prod.ext
  · funext i
    by_cases hi : i ∈ S <;> simp [unifyRows,bundleRows,wholeRow,takeRows,hi]
  funext z
  by_cases hi : z.1 ∈ S <;> simp [unifyRows,bundleRows,wholeRow,takeRows,hi]

lemma divide_mp {μ : Measure Catalogue} [IsProbabilityMeasure μ]
    (hi : iIndepFun wholeRow μ) (S : Set ℤ) :
    MeasurePreserving (divideRows S) μ
      ((μ.map (bundleRows Sᶜ)).prod (μ.map (bundleRows S))) := by
  have hh : IndepFun (bundleRows Sᶜ) (bundleRows S) μ :=
    hi.indepFun_set _ _ disjoint_compl_left whole_meas
  exact ⟨(bundle_meas Sᶜ).prodMk (bundle_meas S),hh.map_prod_eq_prod_map_map
    (bundle_meas Sᶜ).aemeasurable (bundle_meas S).aemeasurable⟩

lemma rows_preserving {μ : Measure Catalogue} [IsProbabilityMeasure μ]
    (hi : iIndepFun wholeRow μ) (S : Set ℤ) :
    MeasurePreserving (rowSwap S) (μ.prod μ) (μ.prod μ) := by
  have h₁ : IsProbabilityMeasure (μ.map (bundleRows Sᶜ)) :=
    (Measure.isProbabilityMeasure_map_iff (bundle_meas Sᶜ).aemeasurable).mpr inferInstance
  have h₂ : IsProbabilityMeasure (μ.map (bundleRows S)) :=
    (Measure.isProbabilityMeasure_map_iff (bundle_meas S).aemeasurable).mpr inferInstance
  have ha := divide_mp hi S
  have hb := mp_back ha (unify_meas S) (unify_divide S)
  have h := (hb.prod hb).comp ((cross_law _ _).comp (ha.prod ha))
  convert h using 1
  funext p
  exact Prod.ext (unify_cross S p.1 p.2).symm (unify_cross S p.2 p.1).symm

end Chord

end TetrominoDeposition.Cell
