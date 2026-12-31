/-
Le Chen. The expected gain from increasing the separation by one. Book, Chapters 13 and 14.
As credited in Chapter 13, the idea of competing sources came from the Hexagon preprint on planar
first-passage percolation contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.FullPrice
public import TetrominoDeposition.Cell.PairedWordsClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

open scoped Topology

variable {n : Counts} {Y : Pair} {h : Profile ℝ} {p : Race}
  {i j y d : ℤ} {u a b r : ℝ} {t : Time} {B : Bits} {J : List Key}
  {Λ Γ : Finset ℤ} {w W : List Letter}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}
lemma contains_eventually (Λ : Finset ℤ) :
    ∀ᶠ q : ℕ in atTop, Λ ⊆ Finset.Ico (-q : ℤ) (-q + ((2*q+2 : ℕ) : ℤ) - 1) := by
  induction Λ using Finset.induction_on with
  | empty => exact Eventually.of_forall fun _ => Finset.empty_subset _
  | @insert i Λ _ ih =>
    filter_upwards [ih,eventually_ge_atTop i.natAbs] with q hg hq
    exact Finset.insert_subset (Finset.mem_Ico.mpr (by omega)) hg

lemma large_boxes (y : ℤ) (u b : ℝ) (t : Time) (hn : good n) (B : Bits) :
    ∀ᶠ q : ℕ in atTop,
      priced y u b (raw (-q : ℤ) (2*q+2) n B t) = fullPrice y u b t n B ∧
      priced y u b (keepOrdinary (supplied (-q : ℤ) (2*q+2) n B t)) = fullPrice y u b t n B := by
  obtain ⟨Λ,hΛ⟩ := eventually_atTop.1 (eventual_price hn B y u b t)
  filter_upwards [contains_eventually Λ] with q hq
  obtain ⟨⟨J,hJ,e⟩,⟨K,hK,f⟩⟩ := (pairedWords.{0} (-q : ℤ) (2*q+2) t).1 n hn.1 B
  rw [← e,← f]
  refine ⟨hΛ _ ?_ J hJ,hΛ _ hq K hK⟩
  intro i hi
  have h := Finset.mem_Ico.mp (hq hi)
  exact Finset.mem_Ico.mpr (by omega)

end Competition

end TetrominoDeposition.Cell
