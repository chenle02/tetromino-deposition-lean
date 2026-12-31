/-
Le Chen. The strict clauses of P:power-strict at a fixed positive fraction, from `EdgeChord`,
with `AffineRays` as an explicit hypothesis. Book, Chapter
14.
-/
module

public import TetrominoDeposition.Speed.StrictFromRays
public import TetrominoDeposition.Speed.LipschitzFromReach
public import TetrominoDeposition.Ages.BandCurvature

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Speed

open Ages Cell

universe v

variable {Ω : Type v} [MeasurableSpace Ω]

lemma speed_even (X : Diagram Ω) (x : ℝ) : X.speed (-x) = X.speed x := by
  simp only [Diagram.speed, neg_div, cell_even X.clocks]

/-- g(u) ≥ |u|, from the velocity floor 1 − α + α|u| of `cellReach`. -/
lemma abs_le_speed (X : Diagram Ω) (x : ℝ) : |x| ≤ X.speed x := by
  have hd := d_pos X
  have hdd : X.d * X.d = (X.α : ℝ) := Real.mul_self_sqrt X.pos.le
  have hv := (cellReach.{v}.2 X.α X.pos Ω X.law X.N X.B X.clocks).2.2 (x / X.d)
  simp only [Diagram.speed, Diagram.drift]
  rw [abs_div, abs_of_pos hd, ← hdd] at hv
  rw [← hdd, le_sub_iff_add_le, le_div_iff₀ hd]
  have e : (1 - X.d * X.d) / (X.d * X.d) = (1 - X.d * X.d) / X.d / X.d := by
    rw [div_div]
  calc (|x| + X.d * ((1 - X.d * X.d) / (X.d * X.d))) * X.d
      = 1 - X.d * X.d + X.d * X.d * (|x| / X.d) := by field_simp; ring
    _ ≤ _ := hv

/-- The chord from 0 to d in sticky units, from `EdgeChord` at slope one. -/
lemma chord_of_edge (X : Diagram Ω) {ω : ℝ}
    (hω : velocity X.law X.N (marks ∘ X.B) 1 - velocity X.law X.N (marks ∘ X.B) 0 ≤
      (X.α : ℝ) * (1 - ω) * 1) :
    X.speed X.d - X.speed 0 ≤ (1 - ω) * X.d := by
  have hd := d_pos X
  have hdd : X.d * X.d = (X.α : ℝ) := Real.mul_self_sqrt X.pos.le
  simp only [Diagram.speed, sub_sub_sub_cancel_right, div_self hd.ne', zero_div]
  rw [← sub_div, div_le_iff₀ hd]
  have e : (X.α : ℝ) * (1 - ω) * 1 = (1 - ω) * X.d * X.d := by rw [← hdd]; ring
  linarith

/-- The strict clauses of `StrictNearZero` at one fraction, given affine rays. -/
theorem strict_clauses (α : unitInterval) (hα : 0 < (α : ℝ))
    (hr : AtFraction.{v} α (fun X => AffineRays X.speed)) (he : EdgeChord.{v}) :
    ∃ a : ℝ, 0 < a ∧
      AtFraction.{v} α (fun X => StrictConvexOn ℝ (Icc (-a) a) X.speed) ∧
      ∀ h : ℝ, 0 < h → h ≤ a → ∃ c : ℝ, 0 < c ∧
        AtFraction.{v} α (fun X => ∀ u : ℝ, |u| ≤ a - h → c ≤ X.curvature u h) := by
  obtain ⟨ω, hω0, hω1, hedge⟩ := he α (Subtype.coe_lt_coe.mp (by simpa using hα)) 1 one_pos
  set d := Real.sqrt α with hd
  have hd0 : 0 < d := Real.sqrt_pos.2 hα
  set a := ω * d / 4 with ha
  have ha0 : 0 < a := by positivity
  have hstrict : AtFraction.{v} α (fun X => StrictConvexOn ℝ (Icc (-a) a) X.speed) := by
    intro Ω _ X hX
    have hXd : X.d = d := by simp [Diagram.d, hX, hd]
    have hE : velocity X.law X.N (marks ∘ X.B) 1 - velocity X.law X.N (marks ∘ X.B) 0 ≤
        (X.α : ℝ) * (1 - ω) * 1 := by
      have := hedge Ω X.law X.N X.B (hX ▸ X.clocks)
      rw [hX]; exact this
    have hc := chord_of_edge X hE
    rw [hXd] at hc
    refine strict_of_rays (speed_convex X) (speed_even X) (abs_le_speed X) (hr Ω X hX)
      ha0.le (u₁ := d) (by rw [ha]; nlinarith) ?_
    rw [ha]; nlinarith
  refine ⟨a, ha0, hstrict, fun h hh hha => ?_⟩
  by_cases hex : ∃ (Ω : Type v) (_ : MeasurableSpace Ω) (X : Diagram Ω), X.α = α
  · obtain ⟨Ω₀, _, X₀, hX₀⟩ := hex
    obtain ⟨c, hc0, hc⟩ := curvature_margin (speed_cont X₀) (hstrict Ω₀ X₀ hX₀) hh hha
    refine ⟨c, hc0, fun Ω _ X hX u hu => ?_⟩
    have hs : X.speed = X₀.speed := Diagram.speed_same X X₀ (hX.trans hX₀.symm)
    simp only [Diagram.curvature, hs]
    exact hc u hu
  · exact ⟨1, one_pos, fun Ω _ X hX => (hex ⟨Ω, _, X, hX⟩).elim⟩

/-- `StrictNearZero` with the affine-ray clause as the only remaining input. -/
theorem strictNearZero_of_rays
    (hr : ∀ α : unitInterval, 0 < (α : ℝ) → AtFraction.{v} α (fun X => AffineRays X.speed)) :
    StrictNearZero.{v} :=
  fun α hα => ⟨hr α hα, strict_clauses α hα (hr α hα)⟩

end TetrominoDeposition.Speed
