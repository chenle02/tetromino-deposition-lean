/-
Le Chen. Independent moving strips for one interval of marked clocks. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.SlidesBetween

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

lemma fit_relax {v : SlideList} {K : Finset Time} {d : Time → ℤ}
    (h : fits v t s d K) (r : Time) : fits v t s d (insert r K) := by
  exact ⟨h.1,h.2.1,fun a ha hk =>
    h.2.2 _ ha (fun he => hk (Finset.mem_insert_of_mem he))⟩

lemma fit_join {v w : SlideList} {K : Finset Time} {d : Time → ℤ}
    (hr : r ∈ Ioo t s) (hv : fits v t r d K) (hw : fits w r s d K) :
    fits (v ++ w) t s d (insert r K) := by
  refine ⟨?_,?_,?_⟩
  · intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact (hv.1 a ha).trans hr.2.le
    exact hw.1 a ha
  · intro a ha
    have hl : a ∉ Ioc t r := fun h => ha ⟨h.1,h.2.trans hr.2.le⟩
    have hu : a ∉ Ioc r s := fun h => ha ⟨hr.1.trans h.1,h.2⟩
    rw [kick_append,hv.2.1 a hl,hw.2.1 a hu,add_zero]
  intro a ha hk
  rw [Finset.mem_insert,not_or] at hk
  rcases lt_or_gt_of_ne hk.1 with he | he
  · rw [kick_append,hv.2.2 a ⟨ha.1,he⟩ hk.2,hw.2.1 a (fun h => he.asymm h.1),add_zero]
  rw [kick_append,hw.2.2 a ⟨he,ha.2⟩ hk.2,hv.2.1 a (fun h => he.not_ge h.2),zero_add]

end Chord

end TetrominoDeposition.Cell
