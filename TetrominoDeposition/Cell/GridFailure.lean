/-
Le Chen. Summing the gains over a deterministic time grid. Book, Chapters 13 and 14. For the
comparison of competing sources, Chapter 13 credits the Hexagon preprint contributed by Scott
Armstrong. -/
module

public import TetrominoDeposition.Cell.ShelterTail
public import TetrominoDeposition.Cell.EqualSlices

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

def noShelter (N : Ω → Counts) (T : Time) (r k i : ℕ) :=
  ⋃ j ∈ Finset.Icc (-(r:ℤ)) (r:ℤ),
    {ω | ¬ sheltered (N ω) (sliceEnd T i) (sliceEnd T (i+1)) j (20*k)}

lemma noShelter_bound (h : Clocks P N) (hT : 2 ≤ T) (hk : 1 ≤ k)
    (r i : ℕ) (hi : i < ⌈(T:ℝ)⌉₊) :
    P.real (noShelter N T r k i) ≤ (2*r+1:ℝ) * (3 * Real.exp (-Real.exp (-2) * k)) := by
  obtain ⟨hs,_,he⟩ := slice_bounds hT hi
  have hw := he.le.trans (slice_width hT).2
  have eq : (Finset.Icc (-(r:ℤ)) (r:ℤ)).card = 2*r+1 := by rw [Int.card_Icc]; omega
  unfold noShelter
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  refine (Finset.sum_le_sum (fun j _ => shelter_tail h hs hw hk j)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,eq]
  push_cast
  exact le_rfl

lemma grid_failure (h : Clocks P N) (hT : 2 ≤ T) (hk : 1 ≤ k) (r : ℕ) :
    P.real {ω | ¬ smallWindows (N ω) T r (20*k)} ≤
      (⌈(T:ℝ)⌉₊:ℝ) * ((2*r+1:ℝ) * (3 * Real.exp (-Real.exp (-2) * k))) := by
  let F := noShelter N T r k
  have hu : {ω | ¬ smallWindows (N ω) T r (20*k)} ⊆ ⋃ i ∈ Finset.range ⌈(T:ℝ)⌉₊, F i := by
    intro ω hω
    by_contra hn
    apply hω
    intro i hi j hj
    by_contra hb
    exact hn (mem_biUnion (Finset.mem_range.mpr hi)
      (mem_biUnion (Finset.mem_Icc.mpr (abs_le.mp hj)) hb))
  refine ((measureReal_mono hu (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ _)).trans ?_
  refine (Finset.sum_le_sum fun i hi =>
    noShelter_bound h hT hk r i (Finset.mem_range.mp hi)).trans ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]

end Competition

end TetrominoDeposition.Cell
