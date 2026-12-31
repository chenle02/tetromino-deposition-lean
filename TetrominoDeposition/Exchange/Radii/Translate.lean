/-
Le Chen. The translations to the cuts as maps of the clock space: they preserve the clock
law, and the translation back undoes them on the good set. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.Radii.Clean
public import TetrominoDeposition.Shells.AxisShiftTarget
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory Function Set

namespace TetrominoDeposition.Exchange.Radii

open Shells
open Cell (AxisZ)

variable {C : ℝ → ℤ → AxisZ → AxisZ} {A : ℝ} {μ : Measure Clock}

/-- The translation on regular clocks. -/
def shift (hC : Translates C) (a : ℝ) (d : ℤ) (X : Clock) : Clock :=
  ⟨C a d X, (hC a d X.1 X.2).1⟩

/-- Two translations with the clauses of `Shells.AxisShift` agree on regular clocks. -/
lemma shift_unique {C' : ℝ → ℤ → AxisZ → AxisZ} (hC : Translates C) (hC' : Translates C')
    (a : ℝ) (d : ℤ) (X : Clock) : C a d X = C' a d X :=
  Match.axis_ext (hC a d X.1 X.2).1 (hC' a d X.1 X.2).1 fun t ⟨i, e⟩ => by
    rw [(hC a d X.1 X.2).2, (hC' a d X.1 X.2).2]

lemma shift_meas (hC : Translates C)
    (hm : Measurable (fun w : ℝ × ℤ × AxisZ => C w.1 w.2.1 w.2.2)) :
    Measurable fun w : ℝ × ℤ × Clock => shift hC w.1 w.2.1 w.2.2 :=
  (hm.comp (measurable_fst.prodMk (measurable_snd.fst.prodMk
    (measurable_subtypeVal.comp measurable_snd.snd)))).subtype_mk

/-- The law of the clocks at a cut. -/
theorem shift_law {C' : ℝ → ℤ → AxisZ → AxisZ} (hC : Translates C) (hC' : Translates C')
    (hm : Measurable (fun w : ℝ × ℤ × AxisZ => C w.1 w.2.1 w.2.2)) (a : ℝ) (d : ℤ)
    (h : MeasurePreserving (C' a d) (μ.map Subtype.val) (μ.map Subtype.val)) :
    MeasurePreserving (shift hC a d) μ μ := by
  have hs : Measurable (shift hC a d) :=
    (shift_meas hC hm).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  refine ⟨hs, Measure.ext fun s hs' => ?_⟩
  obtain ⟨t, ht, rfl⟩ := hs'
  have hv : Measurable (Subtype.val : Clock → AxisZ) := measurable_subtypeVal
  have e : shift hC a d ⁻¹' (Subtype.val ⁻¹' t) =
      (Subtype.val : Clock → AxisZ) ⁻¹' (C' a d ⁻¹' t) := by
    ext X
    simp only [mem_preimage, shift, shift_unique hC hC' a d X]
  rw [Measure.map_apply hs (hv ht), e, ← Measure.map_apply hv (h.measurable ht),
    h.measure_preimage ht.nullMeasurableSet, Measure.map_apply hv ht]

/-- Both clocks at their own cuts. -/
def lens (hC : Translates C) (A : ℝ) (o : Cut × Cut) (X : Clock × Clock) : Clock × Clock :=
  (shift hC (o.1.1-A) o.1.2 X.1, shift hC (o.2.1-A) o.2.2 X.2)

/-- Both clocks from the coordinates at the cuts to the first coordinates. -/
def back (hC : Translates C) (A : ℝ) (o : Cut × Cut) (X : Clock × Clock) : Clock × Clock :=
  (shift hC (-(o.1.1-A)) (-o.1.2) X.1, shift hC (-(o.2.1-A)) (-o.2.2) X.2)

lemma lens_view (hC : Translates C) (z : Pairs) : values (lens hC A z.1 z.2) = view C A z := rfl

/-- Without a launch at the cut nothing is lost. -/
lemma shift_back (hC : Translates C) (a : ℝ) (d : ℤ) (X : Clock) (h : ∀ k, ¬ Launch X.1 a k) :
    shift hC (-a) (-d) (shift hC a d X) = X := by
  refine Subtype.ext (Match.axis_ext (shift hC (-a) (-d) (shift hC a d X)).2 X.2 ?_)
  rintro t ⟨i, e⟩
  have h1 := (hC (-a) (-d) (shift hC a d X).1 (shift hC a d X).2).2 t i e
  have h2 := (hC a d X.1 X.2).2 (t + -a) (i + -d) e
  rw [neg_add_cancel_right, neg_add_cancel_right] at h2
  refine h1.trans ⟨fun k => (h2.1 k.2).2, fun k => ⟨?_, h2.2 ⟨?_, k⟩⟩⟩
  · rintro rfl
    exact launch_zero X.2 _ k
  · intro h0
    have : t = a := by linarith
    exact h _ (this ▸ k)

theorem back_lens (hC : Translates C) {o : Cut × Cut} {X : Clock × Clock}
    (h : ∀ k, ¬ Launch X.1.1 (o.1.1-A) k ∧ ¬ Launch X.2.1 (o.2.1-A) k) :
    back hC A o (lens hC A o X) = X :=
  Prod.ext (shift_back hC _ _ _ fun k => (h k).1) (shift_back hC _ _ _ fun k => (h k).2)

end TetrominoDeposition.Exchange.Radii
