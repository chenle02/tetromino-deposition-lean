/-
Measurable cylinders and coordinate maps for the box-input space `Z → Time → ℕ × ℝ`
used by the A4 local tests (`UniformRange`, `UniformMotionCover`, `UniformSpatialSlope`).
The sigma-algebra on `Z → T → ℕ × ℝ` is the product one, so a set defined by countably
many conditions on coordinates `(z, t)` is measurable, and coordinatewise measurable maps
into pi spaces are measurable.
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import TetrominoDeposition.Mix.LocalTarget
public import TetrominoDeposition.Cell.FreshTarget

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped Classical

namespace TetrominoDeposition.Mix.SlopeRange

section Pi

variable {Z T : Type*}

lemma measurable_box_coord (z : Z) (t : T) : Measurable (fun g : Z → T → ℕ × ℝ => g z t) :=
  (measurable_pi_apply t).comp (measurable_pi_apply z)

lemma measurable_box_fst (z : Z) (t : T) : Measurable (fun g : Z → T → ℕ × ℝ => (g z t).1) :=
  (measurable_box_coord z t).fst

lemma measurable_box_snd (z : Z) (t : T) : Measurable (fun g : Z → T → ℕ × ℝ => (g z t).2) :=
  (measurable_box_coord z t).snd

lemma measurableSet_cyl_all {ι : Type*} [Countable ι] (z : ι → Z) (t : ι → T)
    (B : ι → Set (ℕ × ℝ)) (hB : ∀ i, MeasurableSet (B i)) :
    MeasurableSet {g : Z → T → ℕ × ℝ | ∀ i, g (z i) (t i) ∈ B i} := by
  have he : {g : Z → T → ℕ × ℝ | ∀ i, g (z i) (t i) ∈ B i} =
      ⋂ i, (fun g : Z → T → ℕ × ℝ => g (z i) (t i)) ⁻¹' B i := by
    ext g
    simp
  rw [he]
  exact MeasurableSet.iInter fun i => measurable_box_coord (z i) (t i) (hB i)

lemma measurableSet_cyl_ex {ι : Type*} [Countable ι] (z : ι → Z) (t : ι → T)
    (B : ι → Set (ℕ × ℝ)) (hB : ∀ i, MeasurableSet (B i)) :
    MeasurableSet {g : Z → T → ℕ × ℝ | ∃ i, g (z i) (t i) ∈ B i} := by
  have he : {g : Z → T → ℕ × ℝ | ∃ i, g (z i) (t i) ∈ B i} =
      ⋃ i, (fun g : Z → T → ℕ × ℝ => g (z i) (t i)) ⁻¹' B i := by
    ext g
    simp
  rw [he]
  exact MeasurableSet.iUnion fun i => measurable_box_coord (z i) (t i) (hB i)

lemma measurableSet_cyl_pair_all {ι : Type*} [Countable ι] (z : ι → Z) (t : ι → T)
    (S : ι → Set ℕ) (hS : ∀ i, MeasurableSet (S i))
    (U : ι → Set ℝ) (hU : ∀ i, MeasurableSet (U i)) :
    MeasurableSet {g : Z → T → ℕ × ℝ |
      ∀ i, (g (z i) (t i)).1 ∈ S i ∧ (g (z i) (t i)).2 ∈ U i} := by
  have h : {g : Z → T → ℕ × ℝ | ∀ i, (g (z i) (t i)).1 ∈ S i ∧ (g (z i) (t i)).2 ∈ U i} =
      ⋂ i, {g : Z → T → ℕ × ℝ | (g (z i) (t i)).1 ∈ S i ∧ (g (z i) (t i)).2 ∈ U i} := by
    ext g
    simp
  rw [h]
  exact MeasurableSet.iInter fun i =>
    (measurable_box_fst (z i) (t i) (hS i)).inter (measurable_box_snd (z i) (t i) (hU i))

end Pi

section BoxInput

open Graphical TetrominoDeposition.Mix
open scoped NNReal

lemma clampTime_of_mem {A B t : Time} (h1 : A ≤ t) (h2 : t ≤ B) : clampTime A B t = t := by
  unfold clampTime
  rw [max_eq_right h1, min_eq_left h2]

lemma boxInput_apply_of_mem {Ω : Type*} (N : Ω → Counts) (W : Ω → Noise)
    (Z : Set ℤ) {A B t : Time} (h1 : A ≤ t) (h2 : t ≤ B) (ω : Ω) (z : Z) :
    boxInput N W Z A B ω z t = (N ω z t - N ω z A, W ω z t - W ω z A) := by
  unfold boxInput
  rw [clampTime_of_mem h1 h2]

lemma count_diff_eq {n : Time → ℕ} (hn : Monotone n) {A s t : Time}
    (hAs : A ≤ s) (hst : s ≤ t) :
    (n t - n A) - (n s - n A) = n t - n s := by
  have h1 := hn hAs
  have h2 := hn hst
  omega

end BoxInput

section RegionMap

open Graphical Cell

lemma measurable_clock_coord (p : Tag) (t : Time) : Measurable (fun x : ClockField => x p t) :=
  (measurable_pi_apply t).comp (measurable_pi_apply p)

lemma measurable_region_map (A : Tag → Set Time) : Measurable (fun x : ClockField => region A x) := by
  rw [measurable_pi_iff]
  rintro ⟨p, s, t⟩
  by_cases h : s ≤ t ∧ Ioc s t ⊆ A p
  · have he : (fun x : ClockField => region A x (p, s, t)) =
        fun x : ClockField => x p t - x p s := by
      funext x; simp [region, h]
    rw [he]
    exact (measurable_clock_coord p t).sub (measurable_clock_coord p s)
  · simp [region, h]

def recClockCount (Z : Set ℤ) (g : Z → Time → ℕ × ℝ) (z : ℤ) (t : Time) : ℕ :=
  if h : z ∈ Z then (g ⟨z, h⟩ t).1 else 0

lemma measurable_recClockCount (Z : Set ℤ) (z : ℤ) (t : Time) :
    Measurable (fun g : Z → Time → ℕ × ℝ => recClockCount Z g z t) := by
  by_cases h : z ∈ Z
  · have he : (fun g : Z → Time → ℕ × ℝ => recClockCount Z g z t) =
        fun g : Z → Time → ℕ × ℝ => (g ⟨z, h⟩ t).1 := by
      funext g; simp [recClockCount, h]
    rw [he]
    exact measurable_box_fst (⟨z, h⟩ : Z) t
  · have he : (fun g : Z → Time → ℕ × ℝ => recClockCount Z g z t) =
        fun _ : Z → Time → ℕ × ℝ => (0 : ℕ) := by
      funext g; simp [recClockCount, h]
    rw [he]
    exact measurable_const

lemma measurable_recClock (Z : Set ℤ) :
    Measurable (fun g : Z → Time → ℕ × ℝ => fun z t => recClockCount Z g z t) := by
  rw [measurable_pi_iff]
  intro z
  rw [measurable_pi_iff]
  intro t
  exact measurable_recClockCount Z z t

lemma recClockCount_of_mem {Z : Set ℤ} {g : Z → Time → ℕ × ℝ} {z : ℤ} (hz : z ∈ Z) (t : Time) :
    recClockCount Z g z t = (g ⟨z, hz⟩ t).1 := by
  simp [recClockCount, hz]

end RegionMap

end TetrominoDeposition.Mix.SlopeRange
