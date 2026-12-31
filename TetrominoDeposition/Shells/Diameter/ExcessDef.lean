/-
Le Chen. The excess of the displacement over the cost on one panel, and its measurable
reader. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Diameter.Panels
public import TetrominoDeposition.Shells.Diameter.SeeScore

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Diameter

open Cell (AxisZ)

/-- Some history on the panel starts in the bin [z, z + w) and has
|d|/(2w) - cost/b above u. -/
def Excess (b v w a t z u : ℝ) (X : AxisZ) : Prop :=
  ∃ p : History, panel a t X p ∧ (p.start:ℝ) ∈ Ico z (z + w) ∧
    u < |(p.displacement:ℝ)| / (2*w) - p.cost v / b

lemma panel_duration {a t : ℝ} {X : AxisZ} {p : History} (h : panel a t X p) :
    p.duration = t := by
  rw [History.duration, h.2.1, h.2.2]
  simp [time, before]

theorem excess_reader (b v w a t z u : ℝ) : ∃ A, Reads (Excess b v w a t z u) A := by
  have H : Visible (id : AxisZ → AxisZ) (fun X => ∃ p : History,
      p.Across (id X) none (before a) (before (a+t)) ∧ ((p.start:ℝ) ∈ Ico z (z + w) ∧
        u < |(p.finish:ℝ) - p.start| / (2*w) - (v*t - p.reward) / b)) := by
    refine Visible.path measurable_id fun p hp => Visible.of_meas ?_
    have hs : Measurable (fun X => ((p X).start:ℝ)) :=
      (measurable_of_countable (fun i : ℤ => (i:ℝ))).comp hp.start
    have hf : Measurable (fun X => ((p X).finish:ℝ)) :=
      (measurable_of_countable (fun i : ℤ => (i:ℝ))).comp hp.finish
    have hd : Measurable (fun X => |((p X).finish:ℝ) - (p X).start|) :=
      continuous_abs.measurable.comp (hf.sub hs)
    exact (hs measurableSet_Ico).inter (measurableSet_lt measurable_const
      ((hd.div_const _).sub ((measurable_const.sub hp.reward).div_const _)))
  obtain ⟨A, hA, h⟩ := H
  refine ⟨A, hA, fun X hX => (h X hX).trans ?_⟩
  refine exists_congr fun p => and_congr_right fun hp => and_congr_right fun _ => ?_
  have hd : p.duration = t := panel_duration hp
  simp only [History.displacement, History.cost, hd, Int.cast_sub]

end TetrominoDeposition.Shells.Diameter
