/- Le Chen. A4. Clipped counts agree wherever the rectangle misses the insertion. Use arrival indices to compare increments, regardless of earlier insertions. -/
module

public import TetrominoDeposition.Sh.CutMass.Packed.Outcome
public import TetrominoDeposition.Sh.AnchorLawsProof
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped Classical

namespace TetrominoDeposition.Sh.Cuts.Parts.Supply.Packed

open Graphical Shells Anchor
open Shells.Variables (Scales)

open Addition (clip)
open Shells.Variables (radius)
open scoped ENNReal NNReal
open ProbabilityTheory Function

variable {n m : Counts} {T : Time} {d : Data} {z w : Point} {v K D W b h L r ξ : ℝ}
  {S : Scales} {F : Finset Point} {p : ℕ}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → Counts}

lemma clip_meas (T : Time) (z : Point) (r W : ℝ) : Measurable (clip T z r W) := by
  refine Measurable.of_eval fun i => Measurable.of_eval fun t => ?_
  unfold clip
  split <;> fun_prop

lemma increment_le {s t : Time} {i : ℤ} (hn : regular n) (hm : regular m)
    (h : ∀ u ∈ Ioc s t, ring n i u → ring m i u) :
    n i t - n i s ≤ m i t - m i s := by
  let f := fun j => leftLim (m i) (arrival n i t j)
  have hf (j : ℕ) (hj : j ∈ Finset.Ico (n i s) (n i t)) :
      f j ∈ Finset.Ico (m i s) (m i t) ∧ arrival m i t (f j) = arrival n i t j := by
    obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hj
    have ha := before_arrival hn hu hl
    have hb : arrival n i t j ≤ t := arrival_le (hn i).2.1 hu
    have hc := h _ ⟨ha,hb⟩ (arrival_spec hn hu).1
    obtain ⟨hv,he⟩ := arrival_of_ring hm hc hb
    exact ⟨Finset.mem_Ico.mpr ⟨(hm i).2.1.le_leftLim ha,hv⟩,he⟩
  rw [← Nat.card_Ico,← Nat.card_Ico]
  refine Finset.card_le_card_of_injOn f (fun j hj => (hf j hj).1) ?_
  intro j hj k hk he
  have hx := (hf j hj).2.symm.trans ((congrArg (arrival m i t) he).trans (hf k hk).2)
  exact (arrival_spec hn (Finset.mem_Ico.mp hj).2).2.symm.trans
    ((congrArg (leftLim (n i)) hx).trans (arrival_spec hn (Finset.mem_Ico.mp hk).2).2)

lemma clip_same (hn : regular n) (hm : regular m) (had : Addition.Adds d.T z b W n m)
    (hr : 0 < r) (hb : b ≤ r/2) (hw : Inside d r w) (hW : 0 ≤ W)
    (hx : ¬ Overlap r W z w) : clip d.T w r W m = clip d.T w r W n := by
  funext i t
  unfold clip
  split
  · rename_i hi₀
    refine le_antisymm (increment_le hm hn ?_) (increment_le hn hm fun u _ => had.1 i u)
    intro u hu he
    by_contra h
    obtain ⟨⟨hl,hu'⟩,hi'⟩ := had.2 i u he h
    obtain ⟨ha,hc⟩ := hw
    have hu₀ := hu.1
    have hu₁ := (le_min_iff.mp hu.2).2
    have hu₂ : (↑(d.T-(w.1+r).toNNReal : Time) : ℝ) < u := hu₀
    have hu₃ : (u:ℝ) ≤ (↑(d.T-w.1.toNNReal : Time) : ℝ) := hu₁
    rw [NNReal.coe_sub (Real.toNNReal_le_iff_le_coe.mpr (by linarith)),
      Real.coe_toNNReal _ (by linarith)] at hu₂ hu₃
    exact hx ⟨(d.T:ℝ)-u,(i:ℝ),⟨hl,by linarith⟩,by linarith,⟨by linarith,by linarith⟩,hi₀⟩
  · rfl

end TetrominoDeposition.Sh.Cuts.Parts.Supply.Packed
