/-
Le Chen. A2 (AffineEnds), part 5: the straight winner at slope u and the sticky to physical
conversions for AffineTails (slope u/d, ν' = να, h' = h/d, time T/α). Book, Chapter 14.
-/
module

public import TetrominoDeposition.Speed.RaysAssembly.Ends.Upper2
public import TetrominoDeposition.Speed.AgeRestart
public import TetrominoDeposition.Cell.ScoreReader
public import TetrominoDeposition.Cell.FirstWinner
public import TetrominoDeposition.Cell.ScoreFieldLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace TetrominoDeposition.Speed

open Graphical Cell Ages

namespace Rays.Ends

variable {Ω : Type*} [MeasurableSpace Ω] (X : Diagram Ω)

/-- The measurable reading of the score field at output 0 over the slab (0, T]. -/
def wread (u T : ℝ) (ω : Ω) : ℝ × ℤ :=
  readScores (recordOf X.N (marks ∘ X.B) ω) 0 (X.slab 0 T) .output (u / X.d)

/-- The least winning start of the straight winner at slope u. -/
def wstart (u T : ℝ) (ω : Ω) : ℤ := (wread X u T ω).2

lemma wread_measurable (u T : ℝ) : Measurable (wread X u T) := by
  have h : Measurable fun r : Counts × Marks =>
      readScores r 0 (X.slab 0 T) .output (u / X.d) :=
    (measurable_pi_apply _).comp ((measurable_pi_apply _).comp
      ((measurable_pi_apply _).comp ((measurable_pi_apply _).comp scores_meas)))
  exact h.comp (record_measurable X)

lemma wstart_measurable (u T : ℝ) : Measurable (wstart X u T) :=
  measurable_snd.comp (wread_measurable X u T)

lemma clocks_ae : ∀ᵐ ω ∂X.law, good (X.N ω) ∧ exactDepth (X.N ω) :=
  search_event X.clocks.1

/-- On good clocks the start is a winner of the score at output 0. -/
lemma winner {ω : Ω} (hn : good (X.N ω)) (hd : exactDepth (X.N ω)) (u T : ℝ) :
    X.HasScore 0 T u (wstart X u T ω) 0 ω (X.score 0 T u 0 ω) := by
  have hs := scores_eq hn hd (marks (X.B ω))
  have hw : wstart X u T ω = (scores (X.N ω) (marks (X.B ω)) 0 (X.slab 0 T) .output (u / X.d)).2 := by
    simp only [wstart, wread, recordOf, Function.comp_apply, hs]
  obtain ⟨k, hk, he⟩ := (least_winner (b := marks (X.B ω)) (w := X.slab 0 T)
    (z := 0) (side := .output) (u := u / X.d) hn hd).1
  set i := (scores (X.N ω) (marks (X.B ω)) 0 (X.slab 0 T) .output (u / X.d)).2
  have h0 : X.HasScore 0 T u (0 + i) 0 ω (X.score 0 T u 0 ω) := by
    refine ⟨k, hk, ?_⟩
    rw [Diagram.score, ← he, pay, ← offset_tilt .output 0]
    exact X.scaled_pay T u (0 + i) 0 k
  rw [hw, ← zero_add i]
  exact h0

lemma slab_initial (T : ℝ) : X.slab 0 T = initialWindow (X.physical T) :=
  Subtype.ext (by rw [slab_zero]; rfl)

lemma physical_coe {T : ℝ} (hT : 0 ≤ T) : (X.physical T : ℝ) = T / X.α :=
  Real.coe_toNNReal _ (div_nonneg hT X.pos.le)

lemma d_sq : X.d ^ 2 = X.α := Real.sq_sqrt X.pos.le

lemma d_le_one : X.d ≤ 1 := by
  have := X.α.2.2
  rw [Diagram.d]; exact Real.sqrt_le_one.mpr this

/-- The sticky centred score is d times the physical one at time T/α. -/
lemma centred_eq {T : ℝ} (hT : 0 ≤ T) (u ν' : ℝ) (ω : Ω) :
    X.score 0 T u 0 ω - T * X.speed u =
      X.d * affineScore X.law X.N X.B (u / X.d) ν' 0 0 (X.physical T) ω := by
  have hd := X.d_pos
  have hα : (X.α : ℝ) = X.d ^ 2 := (d_sq X).symm
  simp only [Diagram.score, Diagram.speed, affineScore, scoreFromZero, add_zero, mul_zero,
    slab_initial, physical_coe X hT, Function.comp_apply]
  rw [hα]
  field_simp
  ring

/-- The same identity along the winner's passage weight k. -/
lemma winner_centred {T : ℝ} (hT : 0 ≤ T) {u S : ℝ} {k x : ℤ}
    (hS : S = X.d * k - X.drift * T + u * ((x : ℝ) - 0)) :
    (k : ℝ) + u / X.d * ((x : ℝ) - 0) - ((X.physical T : ℝ) - 0) *
        velocity X.law X.N (marks ∘ X.B) (u / X.d) = (S - T * X.speed u) / X.d := by
  have hd := X.d_pos
  have hα : (X.α : ℝ) = X.d ^ 2 := (d_sq X).symm
  rw [physical_coe X hT, hS]
  simp only [Diagram.speed]
  rw [hα]
  field_simp
  ring

/-- A piece of slope ν in sticky units gives the physical piece of slope να
on [u/d − h/d, u/d + h/d]. -/
lemma velocity_affine {l r u ν h : ℝ} (hp : Piece X l r u ν h) (θ : ℝ) (hθ : |θ| ≤ h / X.d) :
    velocity X.law X.N (marks ∘ X.B) (u / X.d + θ) =
      velocity X.law X.N (marks ∘ X.B) (u / X.d) + ν * X.α * θ := by
  have hd := X.d_pos
  have hdθ : |X.d * θ| ≤ h := by
    rw [abs_mul, abs_of_pos hd]; exact (le_div_iff₀' hd).1 hθ
  have he : u + X.d * θ ∈ Set.Icc l r := by
    have := abs_le.1 hdθ
    constructor <;> linarith [hp.left, hp.right]
  have hl := hp.line _ he
  simp only [Diagram.speed] at hl
  have hq : (u + X.d * θ) / X.d = u / X.d + θ := by field_simp
  rw [hq] at hl
  have hα : (X.α : ℝ) = X.d ^ 2 := (d_sq X).symm
  rw [hα]
  generalize velocity X.law X.N (marks ∘ X.B) (u / X.d + θ) = A at hl ⊢
  generalize velocity X.law X.N (marks ∘ X.B) (u / X.d) = B at hl ⊢
  field_simp at hl
  linear_combination hl

end Rays.Ends

end TetrominoDeposition.Speed
