/-
Le Chen. A gain at an integer tie, with a price interval for tilts. Book, Chapters 13 and 14.
For the comparison of competing sources, Chapter 13 credits the Hexagon preprint contributed by
Scott Armstrong. -/
module

public import TetrominoDeposition.Cell.DepthPrice

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

open scoped ENNReal Topology Classical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {n : Counts} {w : List Launch} {T : Time} {r m q : ℕ}
  {u b δ c M : ℝ} {i j y : ℤ} {e : Bool} {A D : List Letter}

def sourceRadius (T : Time) := ⌈21*(T:ℝ)⌉₊

lemma source_bound (hT : 2 ≤ T) : (sourceRadius T:ℝ) ≤ 22*(T:ℝ) := by
  have hx : 2 ≤ (T:ℝ) := by exact_mod_cast hT
  unfold sourceRadius
  linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 21*(T:ℝ))]

omit [MeasurableSpace Ω] in
lemma shallow_word {ω : Ω} (hT : 2 ≤ T) (hω : ω ∉ deepWord N T) :
    2*cellSearch (N ω) 0 T 0 + 1 ≤ sourceRadius T := by
  have ht : 2 ≤ (T:ℝ) := by exact_mod_cast hT
  have h : (cellSearch (N ω) 0 T 0:ℝ) ≤ 10*(T:ℝ) := le_of_not_gt hω
  have hu := Nat.le_ceil (21*(T:ℝ))
  unfold sourceRadius
  apply Nat.cast_le (α:=ℝ) |>.mp
  push_cast
  linarith

lemma tie_set (h : Clocks P N) (hT : 2 ≤ T) (m : ℕ) :
    ∃ G : Set Ω, MeasurableSet G ∧
      P.real Gᶜ ≤ P.real {ω | ¬smallWindows (N ω) T (sourceRadius T) m} + Real.exp (-(T:ℝ)) ∧
      ∀ ω ∈ G, smallWindows (N ω) T (sourceRadius T) m ∧
        2*cellSearch (N ω) 0 T 0 + 1 ≤ sourceRadius T := by
  let F := {ω | smallWindows (N ω) T (sourceRadius T) m}
  have hg : NullMeasurableSet (F ∩ (deepWord N T)ᶜ) P :=
    (small_meas h T _ _).nullMeasurableSet.inter (deep_meas h T).compl
  obtain ⟨G,hs,hm,he⟩ := hg.exists_measurable_subset_ae_eq
  refine ⟨G,hm,?_,fun ω hω => ⟨(hs hω).1,shallow_word hT (hs hω).2⟩⟩
  have hx : Gᶜ =ᵐ[P] Fᶜ ∪ deepWord N T := by
    filter_upwards [he] with ω hω
    simp only [mem_compl_iff,mem_union,hω,mem_inter_iff]
    tauto
  rw [measureReal_congr hx]
  exact (measureReal_union_le _ _).trans (add_le_add le_rfl (deep_price h T))

end Competition

end TetrominoDeposition.Cell
