/-
Le Chen. Clipping, averaging translated children and testing the parent. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.IndicatorCost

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

variable {F₀ : Ω → ℝ} {Y₀ : Ω × Ω → ℝ}

lemma missed_energy (hy : IdentDistrib Y₀ F₀ (P.prod P) P) (hh : H < z/q)
    (hr : 0 < R) (hp : 0 < π) (hd : 1 ≤ D₀) (hb : 0 < B) (hs : B ≤ 2*S)
    (hg : (P.prod P).real (gapEvent F₀ Y₀ H) ≤ R^(-(10000:ℝ))*π)
    {V : Ω → ℝ} (hv : MemLp V 2 P) (hV : ∀ ω, |V ω| ≤ 2*B)
    (b : Bool) (m : ℝ) :
    let E := missedFlag P F₀ Y₀ b m z q
    MemLp (E.indicator V) 2 P ∧
      (∫ ω, E.indicator V ω^2 ∂P) ≤ 64*D₀*R^(-(10000:ℝ))*S^2*π := by
  intro E
  obtain ⟨he,hc⟩ := masked_energy hv hV (flag_meas hy b m z q).1
  have hm : P.real E ≤ 2*(R^(-(10000:ℝ))*π) := by
    exact (le_add_of_nonneg_right measureReal_nonneg).trans
      ((flag_mass hy b m hh).trans (mul_le_mul_of_nonneg_left hg (by norm_num)))
  have ht : 0 < S := by linarith
  refine ⟨he,hc.trans ?_⟩
  calc
    _ ≤ 2*(R^(-(10000:ℝ))*π)*(2*(2*S))^2 := by gcongr
    _ = 32*R^(-(10000:ℝ))*S^2*π := by ring
    _ ≤ _ := enlarge_clip hr hp (by linarith) _

end Chord

end TetrominoDeposition.Cell
