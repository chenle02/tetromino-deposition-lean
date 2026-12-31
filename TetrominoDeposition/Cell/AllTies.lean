/-
Le Chen. A gain at an integer tie, with a price interval for tilts. Book, Chapters 13 and 14.
For the comparison of competing sources, Chapter 13 credits the Hexagon preprint contributed by
Scott Armstrong. -/
module

public import TetrominoDeposition.Cell.PaymentLimit
public import TetrominoDeposition.Cell.PriceMomentsClosure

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

lemma cover_atoms {F : Ω → ℝ} {A : Set Ω} {D : ℤ → ℝ} {v : ℝ}
    (hf : ∀ᵐ ω ∂P, ∃ a : ℤ, F ω = a) (hc : 0 ≤ c)
    (he : ∀ a : ℤ, c * P.real {ω | F ω = a ∧ ω ∈ A} ≤ D a)
    (hs : HasSum D v) : c * P.real A ≤ v := by
  let E := fun a : ℤ => {ω | F ω = a ∧ ω ∈ A}
  let K := fun I : Finset ℤ => ⋃ a ∈ I, E a
  have hm : Monotone K := by
    intro I J h ω hω
    obtain ⟨a,ha,g⟩ := mem_iUnion₂.mp hω
    exact mem_iUnion₂.mpr ⟨a,h ha,g⟩
  have hk : P.real A ≤ P.real (⋃ I, K I) := by
    apply real_event_le
    filter_upwards [hf] with ω hω g
    obtain ⟨a,h⟩ := hω
    exact mem_iUnion.mpr ⟨{a},mem_iUnion₂.mpr ⟨a,by simp,h,g⟩⟩
  have ht : Tendsto (fun I => P.real (K I)) atTop (𝓝 (P.real (⋃ I, K I))) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop (μ:=P) hm)
  refine (mul_le_mul_of_nonneg_left hk hc).trans
    (le_of_tendsto_of_tendsto' (tendsto_const_nhds.mul ht) hs fun I => ?_)
  refine (mul_le_mul_of_nonneg_left (measureReal_biUnion_finset_le I E) hc).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => he i

lemma sum_flat_ties (h : MarkedClocks α P N B) (T : Time) (hy : 1 ≤ y) (hc : 0 ≤ c)
    (A : Set Ω) (he : ∀ a : ℤ, c * P.real {ω | diffScore N B T y 0 ω = a ∧ ω ∈ A} ≤
      hinge P N B T (y+1) 0 a - hinge P N B T y 0 a) :
    c * P.real A ≤ flatMoment P N B T (y+1) 2 / 2 - flatMoment P N B T y 2 / 2 := by
  obtain ⟨hf,_,_,hs,_⟩ := priceMoments.2 α Ω P N B h T y hy
  rw [← sub_div]
  exact cover_atoms hf hc he hs

end Competition

end TetrominoDeposition.Cell
