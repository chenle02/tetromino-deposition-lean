/-
Le Chen. Independent moving strips for one interval of marked clocks. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.WindEvents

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

lemma wind_outside (hc : MarkedClocks α ρ frames flags)
    {v : SlideList} {K : Finset Time} {d : Time → ℤ}
    (he : ∀ r ∈ Ioc 0 l, r ∉ K → kickAt v r = d r) :
    ∀ᵐ f ∂ρ, ∀ r ∈ Ioc 0 l, ∀ (z : ℤ) (e : Mark),
      fired (windFilm v f) (z+d r) r e ↔ fired f z r e := by
  filter_upwards [fire_wind hc v,quiet_set hc K] with f hf hq
  intro r hr z e
  by_cases h : r ∈ K
  · specialize hq r h
    have hw := hf r hr.1 (z+d r-kickAt v r) e
    rw [sub_add_cancel] at hw
    exact hw.trans (iff_of_false (fun h => hq _ h.1) (fun h => hq _ h.1))
  rw [← he r hr h]
  exact hf r hr.1 z e

lemma integer_strip (i z : ℤ) (W : ℕ) (c ν : ℝ) (t : Time) :
    (z:ℝ)+c+ν*t ∈ Ico ((i:ℝ)*W) (((i:ℝ)+1)*W) ↔
        z+⌊c+ν*t⌋ ∈ Ico (i*(W:ℤ)) ((i+1)*(W:ℤ)) := by
  rw [add_assoc,mem_Ico,mem_Ico,← Int.floor_intCast_add,Int.le_floor,Int.floor_lt]
  norm_cast

end Chord

end TetrominoDeposition.Cell
