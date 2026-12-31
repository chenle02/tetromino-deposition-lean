/-
Le Chen. The conditional path test at fixed positive fraction. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.AgeTarget
public import TetrominoDeposition.Ages.BoxEstimate
public import TetrominoDeposition.Ages.LowPrefixChoice
public import TetrominoDeposition.Ages.LowStop
public import TetrominoDeposition.Ages.TailUnits
public import TetrominoDeposition.Ages.ChainCurvature
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages

open Graphical

universe v

open Diagram

/-- Conditional on the primitive line and score inputs. All parameters are fixed
before choosing a realization, the central tilt or a time and space scale. -/
theorem conditionalPathTest : ConditionalPathTest.{v} := by
  intro α _ a ha hi
  obtain ⟨h,c,C,_,hC,hs⟩ := hi
  obtain ⟨δ,hδ,N,hN,hd,hδN,hcost⟩ := crossBudget (crossSum_pos zero_lt_one)
  obtain ⟨A,hA,hexp,hpre⟩ := low_prefix_choice.{v}
  obtain ⟨D,hD,hdec⟩ := chainCost_decay
  have hn : 10 ≤ (N:ℝ) := by exact_mod_cast hN
  have hn' : 1 ≤ (N:ℝ) := by linarith only [hn]
  have hNp : 0 < (N:ℝ) := zero_lt_one.trans_le hn'
  have hap : 0 < A := by linarith only [hA]
  have hδ₄ := pow_pos hδ.1 4
  have he : δ^4/2 ∈ Ioo (0:ℝ) 1 := by
    have hle := pow_le_one₀ hδ.1.le hδ.2.le (n := 4)
    constructor <;> linarith only [hδ₄,hle]
  refine ⟨δ^4/2,D*N,(2*A*N)⁻¹,Real.exp 6,he,mul_pos hD hNp,by positivity,Real.exp_pos _,?_⟩
  intro Ω _ X hX u hu r hr l hl H hH ht
  obtain ⟨hk,hq,hb⟩ := hs Ω X hX
  have hr' := zero_lt_one.trans_le hr
  have hH' := zero_lt_one.trans_le hH
  obtain ⟨ξ,hz,hbox⟩ := box_estimate h hk hq hb ht ha.2 hu hl hr' hH hδ hd
    (by linarith only [hδ₄]) hN hδN hcost
  have hB : 0 < (N:ℝ)*H := mul_pos hNp hH'
  have hlow := low_bound h hk ht hH' hl.1 (le_mul_of_one_le_left hH'.le hn') hbox
    hA hexp (hpre X hk hl.1 hB hbox)
  rw [mul_assoc D]
  exact ⟨chain_curvature h hk hb hC hbox hr' hl hB hu hdec,ξ,hz,
    tail_units h hk hH' hl.1 (by linarith only [hA]) hn' hbox hlow⟩

end TetrominoDeposition.Ages
