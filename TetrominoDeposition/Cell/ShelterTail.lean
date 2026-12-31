/-
Le Chen. Summing the gains over a deterministic time grid. Book, Chapters 13 and 14. For the
comparison of competing sources, Chapter 13 credits the Hexagon preprint contributed by Scott
Armstrong. -/
module

public import TetrominoDeposition.Cell.ShelterBox
public import TetrominoDeposition.Cell.ScoreMGF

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

lemma shelter_tail (h : Clocks P N) (hst : s ≤ t) (hw : t-s ≤ 1) (hk : 1 ≤ k)
    (j : ℤ) :
    P.real {ω | ¬ sheltered (N ω) s t j (20*k)} ≤
      3 * Real.exp (-Real.exp (-2) * k) := by
  let U := noQuiet N s t j false k
  let V := noQuiet N s t j true k
  let W := {ω | 20*k < loadOn (N ω) s t (largeBlock j k)}
  have he : P.real {ω | ¬ sheltered (N ω) s t j (20*k)} ≤ P.real (U ∪ V ∪ W) := by
    apply real_event_le
    filter_upwards [regular_ae h] with ω hω
    intro bad
    by_contra hn
    have hu : ω ∉ U := fun ht => hn (Or.inl (Or.inl ht))
    have hv : ω ∉ V := fun ht => hn (Or.inl (Or.inr ht))
    have hw : ω ∉ W := fun ht => hn (Or.inr ht)
    obtain ⟨p,hp,g⟩ := pair_exists N s t j false hu
    obtain ⟨q,hq,f⟩ := pair_exists N s t j true hv
    exact bad (shelter_box hω hst hp hq g f (le_of_not_gt hw))
  refine he.trans ((measureReal_union_le _ _).trans ?_)
  have hh := load_tail h hst hw hk (largeBlock j k) (large_card j k).le
  have h₁ := noQuiet_bound h hst hw j false k
  have h₂ := noQuiet_bound h hst hw j true k
  have hs := (measureReal_union_le U V (μ:=P)).trans (add_le_add h₁ h₂)
  exact (add_le_add hs hh).trans_eq (by ring)

end Competition

end TetrominoDeposition.Cell
