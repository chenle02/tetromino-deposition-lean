/-
Le Chen. All paths into one deterministic window are low. The probability
of this event does not depend on the interval of time or on the centre of the window.
-/
module

public import TetrominoDeposition.Mix.ShortfallTarget
public import TetrominoDeposition.Mix.PriceStart
public import TetrominoDeposition.Ages.SlabLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Mix

open Ages Graphical Cell
open Ages (Diagram)

variable {S : Type*} [MeasurableSpace S] (X : Diagram S)

/-- Every path on (e, e+s] into a site y with |y - z| ≤ R has a score of at most c - η |x - y|. -/
def weakOn (e s c η R : ℝ) (z : ℤ) : Set S :=
  {ω | ∀ (x y : ℤ) (q : ℝ), |(y:ℝ) - z| ≤ R → X.HasScore e s 0 x y ω q →
    q + η * |(x:ℝ) - y| ≤ c}

lemma shortfallOn_eq (e s A δ η D : ℝ) (z : ℤ) :
    shortfallOn X e s A δ η D z =
      weakOn X e s (s * X.speed 0 - δ * A) (η / A) (D * A ^ 2) z := by
  ext ω
  refine forall_congr' fun x => forall_congr' fun y => forall_congr' fun q =>
    imp_congr_right fun _ => imp_congr_right fun _ => ?_
  rw [show η * |(x:ℝ) - y| / A = η / A * |(x:ℝ) - y| by ring]
  constructor <;> intro h <;> linarith

/-- One measurable set of records, common to all intervals of length s and all centres. -/
lemma weak_record {s : ℝ} (hs : 0 ≤ s) (c η R : ℝ) : ∃ U : Set ClockField, MeasurableSet U ∧
    ∀ e : ℝ, 0 ≤ e → ∀ z : ℤ, weakOn X e s c η R z =ᵐ[X.law] X.shiftedRecord e s z ⁻¹' U := by
  obtain ⟨T, hm, hr⟩ := (kernel (X := X)).2.2.1 s hs
  refine ⟨{g | ∀ x y k : ℤ, |(y:ℝ)| ≤ R → T g x y k →
    X.d * k - X.drift * s + 0 * ((x:ℝ) - y) + η * |(x:ℝ) - y| ≤ c}, ?_, fun e he z => ?_⟩
  · simp only [ofPred_forall]
    refine MeasurableSet.iInter fun x => MeasurableSet.iInter fun y => MeasurableSet.iInter
      fun k => MeasurableSet.iInter fun _ => ?_
    exact (hm x y k).imp (MeasurableSet.const _)
  filter_upwards [hr e he z] with ω hω
  constructor
  · intro h x y k hy hk
    have := h (x+z) (y+z) _ (by push_cast; rwa [add_sub_cancel_right]) ⟨k, (hω x y k).1 hk, rfl⟩
    push_cast at this
    rwa [add_sub_add_right_eq_sub] at this
  · rintro h x y q hy ⟨k, hk, rfl⟩
    have := h (x-z) (y-z) k (by push_cast; exact hy) ((hω _ _ k).2 (by simpa using hk))
    push_cast at this
    rwa [sub_sub_sub_cancel_right] at this

/-- The event is null measurable, and its probability is that at (0, 0). -/
theorem weakOn_law {e s : ℝ} (he : 0 ≤ e) (hs : 0 ≤ s) (c η R : ℝ) (z : ℤ) :
    NullMeasurableSet (weakOn X e s c η R z) X.law ∧
      X.law.real (weakOn X e s c η R z) = X.law.real (weakOn X 0 s c η R 0) := by
  obtain ⟨U, hU, h⟩ := weak_record X hs c η R
  have h₁ := (kernel (X := X)).2.1 e he s hs z
  have h₂ := (kernel (X := X)).2.1 0 le_rfl s hs 0
  refine ⟨(h₁.aemeasurable_fst.nullMeasurable hU).congr (h e he z).symm, ?_⟩
  unfold Measure.real
  rw [measure_congr (h e he z), measure_congr (h 0 le_rfl 0)]
  exact congrArg ENNReal.toReal ((h₁.trans h₂.symm).measure_mem_eq hU)

end TetrominoDeposition.Mix
