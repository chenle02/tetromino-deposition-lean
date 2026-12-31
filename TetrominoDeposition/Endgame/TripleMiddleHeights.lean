/-
Le Chen. Read the first profile from the past and measure both gains. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.TripleMiddleRestart
public import TetrominoDeposition.Cell.RealReader

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter

namespace TetrominoDeposition.Endgame.Triple.AtCut

open Graphical

variable {Ω : Type*} {data : LocalData Ω}

/-- A single measurable function of the stopped clocks and the independent input. -/
lemma pinned_read (data : LocalData Ω) (n : ℕ) :
    ∃ h : (Counts × Marks) × Profile ℝ → Profile ℝ, Measurable h ∧
      ∀ w : Ω × Profile ℝ, pinnedHeight data n w = h (past data n w.1, w.2) := by
  choose read hm he using fun i : ℤ => Cell.real_flow_causal 0 (n : Time) i
  refine ⟨fun z i => read i z - read 0 z, Measurable.of_eval fun i => (hm i).sub (hm 0), ?_⟩
  intro w
  funext i
  simp only [pinnedHeight, height, he, past]

lemma profile_at_pin (row : Ω → Offers.Row) (n : ℕ) (w : Ω × Profile ℝ) (hp : w.2 0 = 0) :
    profile (localMiddle data row n w) = pinnedHeight data n w := by
  funext i
  simp only [profile, localMiddle, LocalData.gain, pinnedHeight, hp]
  ring

variable [MeasurableSpace Ω] {P : Measure Ω} {α : unitInterval}

lemma gain_meas (hc : MarkedClocks α P data.N data.A) (s : Time) (y : ℤ) :
    Measurable (data.gain s y) := by
  obtain ⟨read, hm, he⟩ := Cell.real_flow_causal 0 s y
  unfold LocalData.gain height
  simp only [he]
  have h := (measurable_stopped s).comp (input_meas hc)
  exact ((hm.comp ((h.comp measurable_fst).prodMk measurable_snd)).sub measurable_const).sub
    ((measurable_pi_apply y).comp measurable_snd)

lemma middle_meas (hc : MarkedClocks α P data.N data.A) {row : Ω → Offers.Row}
    (hr : Measurable row) (n : ℕ) : Measurable (localMiddle data row n) :=
  (hr.comp measurable_fst).prodMk (measurable_snd.prodMk
    ((Measurable.of_eval fun i => gain_meas hc n i).prodMk (gain_meas hc _ 0)))

end TetrominoDeposition.Endgame.Triple.AtCut
