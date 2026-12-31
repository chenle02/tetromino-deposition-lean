/-
Le Chen. A test of the sticky increments in a box is a local test
of the marked clocks in the same box. Here the clocks of the sticky layer are read from a field
of the marked clocks, so that they can also be read from a redrawn field.
-/
module

public import TetrominoDeposition.Mix.FailedTouchTarget
public import TetrominoDeposition.Mix.FailedLevels
public import TetrominoDeposition.Mix.MedianModel

@[expose] public section
noncomputable section

open MeasureTheory Function Set

namespace TetrominoDeposition.Mix

open Graphical (Counts Time)
open Ages (Diagram)
open Cell (ClockField Observation Tag clocksOf region field_paths)
open Cell.SpatialTest Cell.BoxRedraw

variable {S : Type*} [MeasurableSpace S] (X : Diagram S) {A B t : Time} {Z : Set ℤ}

/-- The E clocks of a field on the sticky clock. -/
def fieldE (x : ClockField) : Counts := fun i s => x (i,true) (X.physical s)

/-- The S noise of a field on the sticky clock. -/
def fieldS (x : ClockField) : Noise := fun i s =>
  X.d * x (i,false) (X.physical s) - X.drift * s

lemma fieldE_clocks (ω : S) : fieldE X (clocksOf X.N X.B ω) = eClocks X ω := rfl

lemma fieldS_clocks (ω : S) : fieldS X (clocksOf X.N X.B ω) = sNoise X ω := rfl

lemma phys_mono {s t : Time} (h : s ≤ t) : X.physical s ≤ X.physical t :=
  Real.toNNReal_le_toNNReal (div_le_div_of_nonneg_right (NNReal.coe_le_coe.2 h) X.pos.le)

/-- The sticky increments in the box from the counts of the marked clocks there. -/
def boxRead (Z : Set ℤ) (A B : Time) (o : Observation → ℕ) (z : Z) (t : Time) : ℕ × ℝ :=
  (o (((z:ℤ),true),X.physical A,X.physical (clampTime A B t)),
    X.d * o (((z:ℤ),false),X.physical A,X.physical (clampTime A B t)) -
      X.drift * ((clampTime A B t : ℝ) - A))

lemma boxRead_meas (Z : Set ℤ) (A B : Time) : Measurable (boxRead X Z A B) := by
  refine Measurable.of_eval fun z => Measurable.of_eval fun t => ?_
  unfold boxRead
  refine Measurable.prodMk (measurable_pi_apply _) ?_
  exact (((measurable_of_countable fun n : ℕ => (n:ℝ)).comp (measurable_pi_apply _)).const_mul
    _).sub measurable_const

/-- The fields of the marked clocks on which the test F of the box fails. -/
def boxTest (Z : Set ℤ) (A B : Time) (F : Set (Z → Time → ℕ × ℝ)) : Set ClockField :=
  region (strip Z (X.physical A) (X.physical B)) ⁻¹' (boxRead X Z A B ⁻¹' F)

/-- The test reads the marked clocks of the box only. -/
theorem boxTest_local {F : Set (Z → Time → ℕ × ℝ)} (hF : MeasurableSet F) :
    IsLocal (strip Z (X.physical A) (X.physical B)) (boxTest X Z A B F) :=
  ⟨_,boxRead_meas X Z A B hF,rfl⟩

lemma clamp_mem (hAB : A ≤ B) (t : Time) : A ≤ clampTime A B t ∧ clampTime A B t ≤ B :=
  ⟨le_min (le_max_left _ _) hAB,min_le_right _ _⟩

/-- On a field with good paths the counts of the box give the sticky increments. -/
lemma boxRead_field (hAB : A ≤ B) {x : ClockField} (hx : ∀ p, x p 0 = 0 ∧ Monotone (x p)) :
    boxRead X Z A B (region (strip Z (X.physical A) (X.physical B)) x) =
      boxInput (fieldE X) (fieldS X) Z A B x := by
  funext z t
  obtain ⟨h1,h2⟩ := clamp_mem hAB t
  have k1 := phys_mono X h1
  have k2 := phys_mono X h2
  unfold boxRead boxInput
  rw [region_strip (p := ((z:ℤ),true)) z.2 x le_rfl k1 k2,
    region_strip (p := ((z:ℤ),false)) z.2 x le_rfl k1 k2]
  refine Prod.ext rfl ?_
  simp only [fieldS]
  rw [Nat.cast_sub ((hx _).2 k1)]
  ring

/-- **A test on the sticky increments is a local test of the marked clocks.** -/
theorem box_local (Z : Set ℤ) (hAB : A ≤ B) : ∀ᵐ ω ∂X.law, ∀ F : Set (Z → Time → ℕ × ℝ),
    clocksOf X.N X.B ω ∈ boxTest X Z A B F ↔
      boxInput (eClocks X) (sNoise X) Z A B ω ∈ F := by
  filter_upwards [field_paths X.clocks] with ω hω F
  change boxRead X Z A B (region _ (clocksOf X.N X.B ω)) ∈ F ↔ _
  rw [boxRead_field X hAB hω]
  rfl

/-- The same for the tests of `FailedTouch`, at all sites at once. -/
theorem boxFails_local (R r : Time) : ∀ᵐ ω ∂X.law, ∀ (i : ℤ)
    (F : (i : ℤ) → Set (closeSites i R → Time → ℕ × ℝ)),
    clocksOf X.N X.B ω ∈ boxTest X (closeSites i R) (r - R) r (F i) ↔ ω ∈ boxFails X R r F i := by
  filter_upwards [ae_all_iff.2 fun i : ℤ => box_local X (closeSites i R) (tsub_le_self : r - R ≤ r)]
    with ω hω i F
  exact hω i (F i)

end TetrominoDeposition.Mix
