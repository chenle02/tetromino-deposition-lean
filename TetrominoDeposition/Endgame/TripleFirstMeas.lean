/-
Le Chen. Measurability of the restricted heights and the cost after pinning. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.TripleFirstBounds
public import TetrominoDeposition.Endgame.TripleOffersSecond

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter

namespace TetrominoDeposition.Endgame.Triple.FirstInterval

open Graphical

abbrev Input := Offers.Rows × Profile ℝ
abbrev Sample := Input × Profile ℝ

lemma value_meas (k : ℕ) (j : ℤ) :
    Measurable (fun w : Input => Offers.best k (w.1 j) w.2) := by
  have h : Measurable (fun w : Input => (w.1 j, w.2)) :=
    ((measurable_pi_apply j).comp measurable_fst).prodMk measurable_snd
  exact (Offers.measurable_best k).comp h

lemma cost_meas (m k : ℕ) : Measurable (Offers.cost m k) := by
  let f (j : ℤ) (w : Sample) := w.2 j - Offers.best k (w.1.1 j) w.1.2
  have hm (j : ℤ) : Measurable (f j) :=
    ((measurable_pi_apply j).comp measurable_snd).sub ((value_meas k j).comp measurable_fst)
  exact Offers.finite_sup (show (Gaussian.radius m).Nonempty from ⟨0, Offers.zero_in m⟩)
    (fun i w => |f (0 + i) w - f 0 w|) (p := Measurable)
    (fun _ ha _ hb => ha.sup hb)
    (fun i _ => continuous_abs.measurable.comp ((hm (0 + i)).sub (hm 0)))

variable {Ω : Type*} {data : LocalData Ω}

def pair (data : LocalData Ω) (n : ℕ) (w : Ω × Profile ℝ) : Input :=
  (rows data n w.1, w.2)

def sample (data : LocalData Ω) (n : ℕ) (w : Ω × Profile ℝ) : Sample :=
  (pair data n w, pinnedHeight data n w)

variable [MeasurableSpace Ω] {P : Measure Ω} {θ : unitInterval}

lemma pair_meas (hc : MarkedClocks θ P data.N data.A) (n : ℕ) :
    Measurable (pair data n) :=
  ((rows_meas hc n).comp measurable_fst).prodMk measurable_snd

lemma sample_meas (hc : MarkedClocks θ P data.N data.A) (n : ℕ) :
    Measurable (sample data n) :=
  (pair_meas hc n).prodMk (pinned_meas hc n)

end TetrominoDeposition.Endgame.Triple.FirstInterval
