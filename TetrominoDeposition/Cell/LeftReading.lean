module

public import TetrominoDeposition.Cell.RightReading

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open scoped Topology

def openCount (x : Time → ℕ) (t : Time) :=
  ⨆ k, if CountingPath.d k < t then x (CountingPath.d k) else 0

lemma open_meas : Measurable (fun z : (Time → ℕ) × Time => openCount z.1 z.2) := by
  unfold openCount
  exact Measurable.iSup fun _ => Measurable.ite
    (measurableSet_lt measurable_const measurable_snd) measurable_fst.eval measurable_const

lemma open_read {x : Time → ℕ} (hz : x 0 = 0) (hm : Monotone x) (t : Time) :
    openCount x t = leftLim x t := by
  rcases (show 0 ≤ t from bot_le).eq_or_lt with e|h
  · subst t
    rw [leftLim_eq_of_isBot (show IsBot (0:Time) from fun _ => bot_le),hz]
    simp [openCount]
  let f := fun j => if CountingPath.d j < t then x (CountingPath.d j) else 0
  have hle (j : ℕ) : f j ≤ leftLim x t := by
    unfold f
    split
    · exact hm.le_leftLim ‹_›
    · exact Nat.zero_le _
  have hb : BddAbove (range f) := ⟨_, by rintro _ ⟨j,rfl⟩; exact hle j⟩
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,h⟩
  refine le_antisymm (ciSup_le hle) (le_of_tendsto (hm.tendsto_leftLim t) ?_)
  filter_upwards [self_mem_nhdsWithin] with u hu
  obtain ⟨j,hj,hjt⟩ := CountingPath.sample_between (show u < t from hu)
  exact (hm hj.le).trans ((show x (CountingPath.d j) = f j by simp [f,hjt]).trans_le (le_ciSup hb j))

end TetrominoDeposition.Cell
