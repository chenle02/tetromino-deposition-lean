/-
Le Chen. Towards L:mix-a38: the fourth moment of the tilted score, from
the two bounds of L:mix-a33 at a tilt. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.TiltedPath
import TetrominoDeposition.Ages.SpeedInputSpread
import TetrominoDeposition.Cell.FilmSpeed
import TetrominoDeposition.Shells.HistoryJoin.Closure
import TetrominoDeposition.Shells.Tilted.Moment

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Mix.TiltedVariance

open Ages Graphical Cell
open Ages (Diagram)
open Shells.Tilted (fourth_tail)
open Shells.HistoryJoin (pull_bad)

universe v

lemma ready {S : Type*} [MeasurableSpace S] (X : Diagram S) :
    ∀ᵐ ω ∂X.law, good (X.N ω) ∧ exactDepth (X.N ω) := search_event (cell_inputs X.clocks).1

/-- The constant and the first age come before the fraction and the number m of intervals. -/
theorem tilted_fourth (hT : UniformCostTilted.{v}) {P : ℝ} (hP : 0 ≤ P) :
    ∃ H t₁ : ℝ, 0 < H ∧ 1 ≤ t₁ ∧
      ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (m : ℕ) (r A u : ℝ), 1 ≤ m → t₁ ≤ r →
        IsScale X r A → |u| ≤ P →
          let Z := fun ω => X.score 0 (m * r) (u / A) 0 ω - m * r * X.speed 0
          AEMeasurable Z X.law ∧ Integrable (fun ω => Z ω ^ 4) X.law ∧
            ∫ ω, Z ω ^ 4 ∂X.law ≤ H * (m * A) ^ 4 := by
  obtain ⟨U, V, t₁, hU, hV, ht₁, hT⟩ := hT P hP
  obtain ⟨G, hG, hf⟩ := fourth_tail.{v} (C := 2) (c := 1) two_pos one_pos
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = max U V := ⟨_, rfl⟩
  have hUK : U ≤ K := by rw [hK]; exact le_max_left _ _
  have hVK : V ≤ K := by rw [hK]; exact le_max_right _ _
  have hK₀ : 0 < K := by linarith
  refine ⟨G * (2 * K) ^ 4, t₁, by positivity, ht₁, fun S _ X m r A u hm hr hA hu => ?_⟩
  intro Z
  have hr₀ : 0 < r := by linarith
  have hA₀ : 0 < A := by linarith [hA.1]
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hm₀ : (0:ℝ) < m := by linarith
  have hZ : AEMeasurable Z X.law :=
    (SpeedInputProof.score_int X 0 (m * r) (u / A) 0).aestronglyMeasurable.aemeasurable.sub_const _
  obtain ⟨h₁, h₂⟩ := hf hZ (M := 2 * K * (m * A)) (by positivity) fun y hy => by
    have hb : (1:ℝ) ≤ m * y := one_le_mul_of_one_le_of_one_le hm' hy
    obtain ⟨h₃, h₄⟩ := hT S X r A 0 (m * y) m hr hA le_rfl hb hm'
    have h₅ := h₃ 1 0 le_rfl
    rw [Real.log_one, add_zero, mul_one] at h₅
    have h₆ := h₄ 0
    have h₇ : X.law.real {ω | 2 * K * (m * A) * y < |Z ω|} ≤
        X.law.real ((paysTilted X 0 r A 0 1 P U (m * y) m)ᶜ ∪
          (reachesTilted X 0 r A P V (m * y) m 0)ᶜ) := by
      refine pull_bad (.id X.law) ?_
      filter_upwards [ready X] with ω hω hbad
      by_contra hgood
      obtain ⟨hg₁, hg₂⟩ := not_or.1 hgood
      obtain ⟨hl, hup⟩ := score_between hω.1 hω.2 hr₀.le hA₀ hm₀.le hu (not_not.1 hg₁)
        (not_not.1 hg₂)
      have h₈ : (m:ℝ) + m * y ≤ 2 * (m * y) := by nlinarith
      have h₉ : ∀ c : ℝ, 0 ≤ c → c ≤ K → c * (m + m * y) * A ≤ 2 * K * (m * A) * y := by
        intro c hc hcK
        calc c * (m + m * y) * A ≤ K * (2 * (m * y)) * A := by gcongr
          _ = _ := by ring
      have h₁₀ : |Z ω| ≤ 2 * K * (m * A) * y :=
        abs_le.2 ⟨by linarith [h₉ V (by linarith) hVK], by linarith [h₉ U (by linarith) hUK]⟩
      exact absurd hbad (not_lt.2 h₁₀)
    refine h₇.trans ((measureReal_union_le _ _).trans ((add_le_add h₅ h₆).trans ?_))
    have h₁₁ : Real.exp (-(m * y)) ≤ Real.exp (-(1 * y)) :=
      Real.exp_le_exp.2 (by nlinarith)
    linarith
  exact ⟨hZ, h₁, h₂.trans_eq (by ring)⟩

end TetrominoDeposition.Mix.TiltedVariance
