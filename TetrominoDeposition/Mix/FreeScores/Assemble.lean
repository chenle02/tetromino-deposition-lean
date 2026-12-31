/-
Le Chen. L:mix-count-meetings: `UniformFreeScores` (E:mix-64) from joins
with probability at least 1/2. The scale at three times the age is at most √3 times the scale.
Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.FreeScores.Penalty
import TetrominoDeposition.Mix.Interior.Shape
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Mix.FreeScores

open Ages (Diagram)
open Cell (AxisZ)
open Shells Shells.Free

universe v

/-- The joins that E:mix-64 needs. With probability at least 1/2, all sites of the bin i at all
rational times of the band are joined to the first site of the bin, and from there to an age s
earlier, and likewise for the bin j and an age s later. Each join costs at most C A. The constant
and the first age are common to all fractions. -/
def HalfJoins.{w} : Prop :=
  ∃ C s₁ : ℝ, 1 ≤ s₁ ∧ ∀ (S : Type w) [MeasurableSpace S] (X : Diagram S) (s A : ℝ),
    s₁ ≤ s → IsScale X s A → ∀ (a : ℝ) (z i j : ℤ), ∃ F : Set AxisZ,
      Reads (Bridges (flat A) (speed₀ X) (C / X.d) a (s / X.α) z i j) F ∧
        1/2 ≤ (filmLaw X).real F

/-- The scale T at the age 3s against the scale A at the age s. -/
lemma triple {S : Type v} [MeasurableSpace S] {X : Diagram S} {s A T : ℝ} (hs : 0 < s)
    (hA : IsScale X s A) (hT : IsScale X (3*s) T) (h : T / A ≤ Real.sqrt (3*s/s)) :
    A ≤ T ∧ T ≤ 2 * A ∧ T ^ 2 ≤ 3 * A ^ 2 := by
  have hA₀ : 0 < A := zero_lt_one.trans_le hA.1
  have hT₀ : 0 < T := zero_lt_one.trans_le hT.1
  rw [mul_div_cancel_right₀ _ hs.ne',div_le_iff₀ hA₀] at h
  have h3 : T ^ 2 ≤ 3 * A ^ 2 := by
    have := pow_le_pow_left₀ hT₀.le h 2
    rwa [mul_pow,Real.sq_sqrt (by norm_num)] at this
  refine ⟨Interior.scale_grows hs.le (by linarith) hA hT,?_,h3⟩
  exact le_of_sq_le_sq (by nlinarith [sq_nonneg A]) (by positivity)

/-- E:mix-64 with common constants, from the scale, the displacement bound and the joins. -/
theorem free_of_joins (hs : UniformScale.{v}) (hr : UniformPowerRatio.{v})
    (hd : UniformDisplacement.{v}) (hj : HalfJoins.{v}) : UniformFreeScores.{v} := by
  obtain ⟨_,_,s₀,-,-,-,hs⟩ := hs
  obtain ⟨_,_,_,t₀,-,-,-,-,-,hr⟩ := hr
  obtain ⟨τ,K,hτ,hK,hpen⟩ := uniform_penalty hd
  obtain ⟨C,s₁,h1,hj⟩ := hj
  refine ⟨τ/2,τ/12,2 * Real.exp (τ*C) * K,max s₁ (max s₀ t₀),half_pos hτ,by positivity,
    by positivity,h1.trans (le_max_left _ _),fun S _ X s A hsA hA => ?_⟩
  obtain ⟨ha,hb⟩ := max_le_iff.1 hsA
  obtain ⟨hb,hc⟩ := max_le_iff.1 hb
  have hs₁ : 1 ≤ s := h1.trans ha
  have hs₀ : 0 < s := zero_lt_one.trans_le hs₁
  obtain ⟨T,hT,-⟩ := (hs S X (3*s) (by linarith)).1
  obtain ⟨g1,g2,g3⟩ := triple hs₀ hA hT (hr S X s (3*s) A T hc (by linarith) hA hT).2.2
  intro v a z i j
  refine free_scores X (div_pos hs₀ X.pos) (zero_lt_one.trans_le hA.1) g1 g2 g3 hτ ?_
    (fun a z i j => hj S X s A ha hA a z i j) a z i j
  rw [← mul_div_assoc]
  exact hpen S X (3*s) T (by linarith) hT

end TetrominoDeposition.Mix.FreeScores
