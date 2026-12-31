module

public import TetrominoDeposition.Cell.Colour

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open scoped Topology

variable {n : Counts} {t : Time} {i : ℤ}

lemma stream_left (hn : regular n) (b : Bits) (e : Bool) (ht : 0 < t) :
    leftLim (stream e n b i) t = tally e (fun k => b (i,k)) (leftLim (n i) t) := by
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
  rw [stream_repr]
  exact leftLim_eq_of_tendsto
    ((continuous_of_discreteTopology.tendsto _).comp ((hn i).2.1.tendsto_leftLim t))

lemma stream_jump (hn : regular n) (b : Bits) (e : Bool) (hr : ring n i t) :
    stream e n b i t = leftLim (stream e n b i) t +
      if b (i, leftLim (n i) t) = e then 1 else 0 := by
  rw [stream_left hn b e hr.1, stream_repr, comp_apply, ((hn i).2.2.2.2 t hr).1, tally_step]

lemma stream_ring (hn : regular n) (b : Bits) (e : Bool) :
    ring (stream e n b) i t ↔ ring n i t ∧ b (i, leftLim (n i) t) = e := by
  constructor
  · rintro ⟨ht,hj⟩
    have hr : ring n i t := by
      refine ⟨ht, ?_⟩
      rw [stream_left hn b e ht, stream_repr, comp_apply] at hj
      exact lt_of_not_ge fun h => hj.not_ge (tally_mono e _ h)
    rw [stream_jump hn b e hr] at hj
    exact ⟨hr, by split at hj <;> first | assumption | omega⟩
  · rintro ⟨hr, he⟩
    exact ⟨hr.1, by rw [stream_jump hn b e hr, ite_eq_left he]; omega⟩

theorem decomposition : Decomposition := by
  intro n hn b
  refine ⟨fun i t => split_sum _ _ _, fun e => ⟨?_, fun _ _ => stream_ring hn b e⟩⟩
  intro i
  obtain ⟨h₀,hm,hc,hf,ht⟩ := hn i
  refine ⟨?_, (tally_mono e _).comp hm, hc.continuous_comp
      (g := tally e (fun k => b (i,k))) continuous_of_discreteTopology,
    fun t => (hf t).subset (fun u h => ⟨h.1, ((stream_ring hn b e).mp h.2).1⟩), ?_⟩
  · simp [stream_repr, h₀, tally, pick, splitCount, hits]
  · intro t hr
    obtain ⟨h,he⟩ := (stream_ring hn b e).mp hr
    refine ⟨by rw [stream_jump hn b e h, ite_eq_left he], ?_⟩
    intro j hj
    rw [stream_left hn b e hr.1, stream_repr, comp_apply, (ht t h).2 j hj]

end TetrominoDeposition.Cell
