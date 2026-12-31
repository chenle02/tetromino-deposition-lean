/-
Le Chen. Passing from speed per launch to speed per unit time. Book, Chapter 4.
-/
module

public import TetrominoDeposition.Ring.SpeedTarget
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Instances.NNReal.Lemmas

@[expose] public section
noncomputable section

open MeasureTheory Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring

open Graphical

variable {L : ℕ} [NeZero L] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {H : ℕ → Ω → Surface L} {γ : ℝ}

/-- Deterministic time n/L multiplies both the per-launch speed and the
mean absolute error by L. The rescaling identity also holds at n = 0. -/
lemma ColumnsLimit.rescale (h : ColumnsLimit P H (fun n => (n : ℝ)) γ) :
    let v := (L : ℝ) * γ
    ColumnsLimit P H (fun n => (n : ℝ) / L) v ∧
    ColumnsLimit P H (fun n => (n : ℝ)) (v / L) := by
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  have e (a b : ℝ) : a / (b / L) = (L : ℝ) * (a / b) := by
    rw [div_div_eq_mul_div, mul_comm a, mul_div_assoc]
  dsimp only
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · filter_upwards [h.1] with ω hw x
    simpa only [e] using (hw x).const_mul (L : ℝ)
  · intro x
    refine ⟨fun n => ?_, ?_⟩
    · simpa only [e] using ((h.2 x).1 n).const_mul (L : ℝ)
    · simpa only [e, ← mul_sub, abs_mul, integral_const_mul, mul_zero] using
        (h.2 x).2.const_mul |(L : ℝ)|
  · rw [mul_div_cancel_left₀ _ hL]
    exact h

/-- Positive limiting clock rate forces the count to infinity. Composition
on the common full event needs no independence of the clock and the heights. -/
lemma ColumnsLimit.clock_ae (h : ColumnsLimit P H (fun n => (n : ℝ)) γ)
    {K : Ω → Time → ℕ}
    (hk : ∀ᵐ ω ∂P, Tendsto (fun t : Time => (K ω t : ℝ) / t) atTop (𝓝 (L : ℝ))) :
    ∀ᵐ ω ∂P, ∀ x, Tendsto (fun t : Time => H (K ω t) ω x / t)
      atTop (𝓝 ((L : ℝ) * γ)) := by
  have hp : (0 : ℝ) < L := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne L))
  have ht : Tendsto (fun t : Time => (t : ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_id
  filter_upwards [h.1, hk] with ω hw hr x
  have hd : Tendsto (fun t => (K ω t : ℝ)) atTop atTop := ht.num hp hr
  have hK : Tendsto (K ω) atTop atTop := tendsto_natCast_atTop_iff.mp hd
  refine (hr.mul ((hw x).comp hK)).congr' ?_
  filter_upwards [hd.eventually (eventually_gt_atTop (0 : ℝ))] with t ht'
  have hn : (K ω t : ℝ) ≠ 0 := ne_of_gt ht'
  exact div_mul_div_cancel₀' hn (t : ℝ) (H (K ω t) ω x)

end TetrominoDeposition.Ring
