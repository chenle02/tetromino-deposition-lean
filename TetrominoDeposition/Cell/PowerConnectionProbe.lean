/-
Le Chen. Detect a sufficiently high path by countably many probes. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.PowerConnectionTarget
public import TetrominoDeposition.Cell.ConnectionTest
public import TetrominoDeposition.Cell.Tilt
public import TetrominoDeposition.Cell.ScoreMGF
public import TetrominoDeposition.Cell.OneCellLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell.PowerConnection

open Graphical SpatialTest

variable {n : Counts} {t d b : Time} {y : ℤ} {v δ : ℝ}

/-- A favourable event on the catalogue of a restarted process.
The witness need not be a maximizer. -/
def offers (v δ : ℝ) (t : Time) (y : ℤ) : Set Catalogue :=
  {r | ∃ z q : ℤ, |(z : ℝ) - y| ≤ δ * t ∧ v * t - δ * t ≤ q ∧
    probe (initialWindow t) z y q r}

lemma offers_meas (v δ : ℝ) (t : Time) (y : ℤ) : MeasurableSet (offers v δ t y) := by
  apply test_exists
  intro z
  apply test_exists
  intro q
  exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter (probe_meas _ _ _ _))

lemma offers_of_motion (hn : good n) (M : Bits) (h : ¬ Traced.Strayed n M v t t y δ) :
    (n, marks M) ∈ offers v δ t y := by
  obtain ⟨z, q, hp, hq⟩ := winner hn (show (0 : Time) ≤ t from bot_le)
    (marks M) (initialLine 0) y
  have hzero := ((flow_evolves reads_real hn (marks M)).1 0 (initialLine 0)).1.1 0 le_rfl
  have no : ¬ (δ * (t : ℝ) < |(z : ℝ) - y| ∨ δ * (t : ℝ) < |(q : ℝ) - v * t|) := by
    intro bad
    apply h
    unfold Traced.Strayed
    dsimp only
    rw [tsub_self]
    exact ⟨z, q, hp, by rw [hzero, hq], bad⟩
  refine ⟨z, q, le_of_not_gt (fun e => no (.inl e)), ?_, ?_⟩
  · have e := (abs_le.mp (le_of_not_gt (fun e => no (.inr e)))).1
    linarith
  · exact (probe_iff hn).mpr ⟨q, ((passage_coe hn bot_le).mp hp).1, le_rfl⟩

/-- Shift one successful probe back to the original clocks. -/
lemma route_of_offer (hn : good n) (M : Bits) (hdb : d ≤ b)
    (h : resumeAt d (n, marks M) ∈ offers v δ (b - d) y) :
    ∃ (z q : ℤ) (cs : List ℤ), |(z : ℝ) - y| ≤ δ * ((b : ℝ) - d) ∧
      v * ((b : ℝ) - d) - δ * ((b : ℝ) - d) ≤ q ∧
      Route n (marks M) d y (Ioc d b) cs z q := by
  obtain ⟨z, q, hz, hq, hp⟩ := h
  have hr := resume_routes hn d (marks M)
  obtain ⟨p, ⟨cs, hs⟩, hqp⟩ := (probe_iff hr.1).mp hp
  have e := (hr.2 (initialWindow (b-d)) y cs z p).mp hs
  simp only [initialWindow, add_zero, add_tsub_cancel_of_le hdb] at e
  rw [NNReal.coe_sub hdb] at hz hq
  exact ⟨z, p, cs, hz, hq.trans (Int.cast_le.mpr hqp), e⟩

/-- Pass the outer bound at age t to one translated window. We shift
a measurable set of probes, so this step needs no measurability assertion
about the event defined through maximizing paths. -/
lemma no_offer {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits} (hc : MarkedClocks α P N M)
    (d : Time) {p : ℝ} (hp : 0 ≤ p)
    (hb : P {ω | Traced.Strayed (N ω) (M ω) v t t y δ} ≤ ENNReal.ofReal p) :
    P.real {ω | resumeAt d (N ω, marks (M ω)) ∉ offers v δ t y} ≤ p := by
  have shift : P.real {ω | resumeAt d (N ω, marks (M ω)) ∉ offers v δ t y} =
      P.real {ω | (N ω, marks (M ω)) ∉ offers v δ t y} :=
    congrArg ENNReal.toReal ((cut_inputs (cell_inputs hc) d).2.measure_mem_eq
      (offers_meas v δ t y).compl)
  rw [shift]
  refine (real_event_le (r := {ω | Traced.Strayed (N ω) (M ω) v t t y δ}) ?_).trans ?_
  · filter_upwards [(depth_and_good hc.1).2] with ω hn h
    by_contra e
    exact h (offers_of_motion hn (M ω) e)
  · exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans_eq (ENNReal.toReal_ofReal hp)

end TetrominoDeposition.Cell.PowerConnection
