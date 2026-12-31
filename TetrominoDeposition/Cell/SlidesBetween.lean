/-
Le Chen. Independent moving strips for one interval of marked clocks. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.FiniteCrossings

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

/-- The support bound includes the upper end. The displacement
condition discards the two endpoints and all listed crossings. -/
def fits (v : SlideList) (t s : Time) (d : Time → ℤ) (K : Finset Time) :=
  endsBy v s ∧ (∀ r, r ∉ Ioc t s → kickAt v r = 0) ∧
  ∀ r ∈ Ioo t s, r ∉ K → kickAt v r = d r

lemma fit_constant {d : Time → ℤ} (ht : t ≤ s)
    (hk : ∀ r ∈ Ioo t s, d r = z) (K : Finset Time) :
    fits [(t,s-t,z)] t s d K := by
  have he := add_tsub_cancel_of_le ht
  refine ⟨?_,?_,?_⟩
  · intro a ha
    obtain rfl : a = (t,s-t,z) := List.mem_singleton.mp ha
    exact he.le
  · intro r hr
    rw [kickAt,kickAt,kick,he,ite_eq_right (show ¬ (t < r ∧ r ≤ s) from hr),add_zero]
  intro r hr _
  rw [kickAt,kickAt,kick,he,ite_eq_left ⟨hr.1,hr.2.le⟩,add_zero,hk r hr]

lemma fit_gap (ht : t ≤ s) (h : ∀ r ∈ Ioo t s, ¬ crosses c ν r) :
    ∃ v, fits v t s (fun r => ⌊c+ν*r⌋) ∅ := by
  rcases ht.eq_or_lt with he | he
  · subst s
    exact ⟨_,fit_constant (z := 0) le_rfl (by simp) _⟩
  obtain ⟨a,ha⟩ := nonempty_Ioo.mpr he
  exact ⟨_,fit_constant (z := ⌊c+ν*a⌋) ht (fun r hr =>
    le_antisymm (floor_on_gap h hr ha) (floor_on_gap h ha hr)) _⟩

end Chord

end TetrominoDeposition.Cell
