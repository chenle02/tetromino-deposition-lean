/-
Le Chen. Clipping, averaging translated children and testing the parent. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.FamilyCost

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
lemma sum_trim_price {X : Ω → ℝ} {U Z : ℕ → ℕ → Ω → ℝ}
    (hr : 0 < R) (hd : 0 < D₀) (hπ : 0 < π) (hn : (j:ℝ)*n ≤ R)
    (hx : MemLp X 2 P) (he : (∫ ω, X ω^2 ∂P) ≤ D₀*S^2*π)
    (hu : ∀ i < j, ∀ k < n, MemLp (U i k) 2 P ∧ MemLp (Z i k) 2 P ∧
      (∫ ω, (U i k ω-Z i k ω)^2 ∂P) ≤ D₀*R^(-(8000:ℝ))*S^2*π) :
    across j n (fun i k => |pairing P X (U i k)-pairing P X (Z i k)|) ≤
      8*D₀*R^(-(3999:ℝ))*S^2*π := by
  rw [show -(3999:ℝ) = 1+(-4000:ℝ) by norm_num]
  apply sum_clip_price hr hd hπ hn
  intro i hi k hk
  obtain ⟨h₁,h₂,h₃⟩ := hu i hi k hk
  rw [← pairing_sub_right hx h₁ h₂,show (2:ℝ)*(-4000) = -8000 by norm_num]
  exact pairing_bound hx (h₁.sub h₂) he
    (h₃.trans (enlarge_clip hr hπ (by linarith : D₀ ≤ 64*D₀) _))

end Chord

end TetrominoDeposition.Cell
