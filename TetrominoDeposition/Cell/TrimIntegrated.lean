/-
Le Chen. Clipping, averaging translated children and testing the parent. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.TrimPoint

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval}
  {T t s d l u h : Time} {i j k n : ℕ}
  {a w x y m z q p c A B C S R H Y π D₀ : ℝ}

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {f g : Film}
  {F G U V : Film → ℝ}
  {b : Bool} {W L : ℕ} {D : Ω → Counts × Marks}

omit [IsProbabilityMeasure P] in
lemma trim_integral {X Y : Ω → ℝ} (hx : MemLp X 2 P) (hy : MemLp Y 2 P)
    (hb : 0 ≤ B) (R : Ω → ℝ) (hr : MemLp R 2 P)
    (he : ∀ ω, R ω = X ω-trimScore B (X ω))
    (ht : (∫ ω, R ω*Y ω ∂P) = ∫ ω, R ω*X ω ∂P) :
    (∫ ω, R ω^2 ∂P) ≤ ∫ ω in {ω | B < |Y ω|}, Y ω^2 ∂P := by
  let E := {ω | B < |Y ω|}
  have hm : NullMeasurableSet E P := nullMeasurableSet_lt aemeasurable_const
    (by simpa only [Real.norm_eq_abs] using hy.aemeasurable.norm)
  have h₁ : Integrable (fun ω => 2*(R ω*Y ω)) P :=
    (hr.integrable_mul hy).const_mul 2
  have h₂ : Integrable (fun ω => 2*(R ω*X ω)) P :=
    (hr.integrable_mul hx).const_mul 2
  have h₃ := hy.integrable_sq.indicator₀ hm
  have h := integral_mono (hr.integrable_sq.add h₁) (h₂.add h₃) (by
    intro ω
    simp only [Pi.add_apply,he,Set.indicator,E,mem_ofPred_eq]
    exact trim_residual hb _ _)
  simp only [Pi.add_apply] at h
  rw [integral_add hr.integrable_sq h₁,integral_add h₂ h₃,integral_const_mul,
    integral_const_mul,integral_indicator₀ hm,ht] at h
  unfold E at h
  linarith only [h]

end Chord

end TetrominoDeposition.Cell
