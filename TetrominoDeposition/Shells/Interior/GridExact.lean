/-
Le Chen. Quiet meshes on the original sample space. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.GridRead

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

private lemma grid_face (h : MarkedClocks α P N B) (t : ℝ) :
    ∀ᵐ w ∂P.prod P, ∀ z : Tag, ¬ Launch (stored N B w.1,stored N B w.2) t z := by
  have hq := Selected.half_quiet_ae h (|t|).toNNReal
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hq,
    Measure.quasiMeasurePreserving_snd.ae hq] with w hx hy z
  by_cases hp : 0 < t
  · simpa only [Launch,ite_eq_left hp,Selected.HalfJump] using hx z
  · simpa only [Launch,ite_eq_right hp,Selected.HalfJump] using hy z

/-- One full measure set on the original product sample space suffices
for every mesh size and every finite site set. -/
lemma grid_exact (h : MarkedClocks α P N B) (hab : a < b) :
    let f := Prod.map (stored N B) (stored N B)
    ∀ᵐ w ∂P.prod P, ∀ n : ℕ, GridQuiet a b n (f w) ∧
      ∀ J : Finset ℤ, GridExact a b n J (f w) := by
  have hq := ae_all_iff.mpr fun n => ae_all_iff.mpr fun i =>
    grid_face h (gridEdge a b n i)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (Selected.good_half_ae h),
    Measure.quasiMeasurePreserving_snd.ae (Selected.good_half_ae h),hq] with w hx hy hw n
  exact ⟨hw n,grid_read hab hx hy (hw n)⟩

end TetrominoDeposition.Shells.Interior
