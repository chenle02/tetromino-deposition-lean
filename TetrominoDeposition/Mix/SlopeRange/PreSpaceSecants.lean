/-
Choosing the `K`-secant slope sequences from `α` (and `b`) BEFORE the sample space and
diagram. The sticky speed `X.speed` depends only on `X.α` and the law of the marked line
(`velocity_same`), so secants obtained for one reference diagram at fraction `α` hold for
every diagram of the same `α`. This supplies `u, β` at the quantifier position required by
`UniformSpatialSlopeOne` and `UniformSpatialSlope` (tests `F` before `X`), and proves the
slopes-before-space fact for `KSecantsAll` directly.
-/
module

public import TetrominoDeposition.Mix.SlopeRange.KSecantBridge
public import TetrominoDeposition.Mix.KSecantsAllTarget
public import TetrominoDeposition.Cell.ComparisonLaw
public import TetrominoDeposition.Cell.Bits

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Mix

open Graphical Cell
open Cell.SpatialTest (secant)
open Ages (Diagram)

universe u

lemma speed_eq_of_alpha_eq {S₁ S₂ : Type u} [MeasurableSpace S₁] [MeasurableSpace S₂]
    {X : Diagram S₁} {Y : Diagram S₂} (hXY : X.α = Y.α) : X.speed = Y.speed := by
  have hYc : MarkedClocks (X.α) Y.law Y.N Y.B := by rw [hXY]; exact Y.clocks
  have hvel : velocity X.law X.N (marks ∘ X.B) = velocity Y.law Y.N (marks ∘ Y.B) :=
    SpatialTest.velocity_same X.clocks hYc
  have hd : X.d = Y.d := by
    unfold Diagram.d
    rw [hXY]
  have hdr : X.drift = Y.drift := by
    unfold Diagram.drift
    rw [hd, hXY]
  funext u
  simp only [Diagram.speed, hvel, hd, hdr]

lemma kSecantInput_pre_space (hK : KSecantInput.{v}) :
    ∃ P c : ℝ, 1 ≤ P ∧ 0 < c ∧
      ∀ α : unitInterval, 0 < (α : ℝ) → ∃ u β : ℕ → ℝ,
        ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S), X.α = α → ∀ j : ℕ,
          0 < u (j + 1) ∧ u (j + 1) < β j ∧ β j < u j ∧ u j ≤ 1 / 2 ∧
            c * (2 : ℝ) ^ (-(P * j)) ≤ min (β j - u (j + 1)) (u j - β j) *
              (secant X.speed (β j) (u j) - secant X.speed (u (j + 1)) (β j)) := by
  obtain ⟨P, c, hP, hc, h⟩ := kSecant_speed_sequences hK
  refine ⟨P, c, hP, hc, fun α hα => ?_⟩
  obtain ⟨Ω₀, _, Q, _, M₀, D₀, g₀⟩ := Cell.bits_exist.{v} α
  let X₀ : Diagram Ω₀ := ⟨α, hα, Q, inferInstance, M₀, D₀, g₀⟩
  obtain ⟨u, β, hu⟩ := h Ω₀ X₀
  refine ⟨u, β, fun S _ Y hYα j => ?_⟩
  have hsp : Y.speed = X₀.speed := speed_eq_of_alpha_eq (hYα.trans (rfl : X₀.α = α).symm)
  rw [hsp]
  exact hu j

lemma kSecantsAll_pre_space (hA : KSecantsAll.{v}) :
    ∃ P c : ℝ, 1 ≤ P ∧ 0 < c ∧
      ∀ α : unitInterval, 0 < (α : ℝ) → ∀ b ∈ Ioc (0 : ℝ) 1,
        ∃ u β : ℕ → ℝ, ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S), X.α = α → ∀ j : ℕ,
          0 < u (j + 1) ∧ u (j + 1) < β j ∧ β j < u j ∧ u j ≤ b / 2 ∧
            c * b ^ P * (2 : ℝ) ^ (-(P * j)) ≤ min (β j - u (j + 1)) (u j - β j) *
              (secant X.speed (β j) (u j) - secant X.speed (u (j + 1)) (β j)) := by
  obtain ⟨P, c, hP, hc, h⟩ := hA
  refine ⟨P, c, hP, hc, fun α hα b hb => ?_⟩
  obtain ⟨Ω₀, _, Q, _, M₀, D₀, g₀⟩ := Cell.bits_exist.{v} α
  let X₀ : Diagram Ω₀ := ⟨α, hα, Q, inferInstance, M₀, D₀, g₀⟩
  obtain ⟨u, β, hu⟩ := h Ω₀ X₀ b hb
  refine ⟨u, β, fun S _ Y hYα j => ?_⟩
  have hsp : Y.speed = X₀.speed := speed_eq_of_alpha_eq (hYα.trans (rfl : X₀.α = α).symm)
  rw [hsp]
  simpa only [secant, sub_sub_sub_cancel_right] using hu j

end TetrominoDeposition.Mix
