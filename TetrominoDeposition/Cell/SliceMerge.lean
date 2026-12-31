/-
Le Chen. Ranges on a regular partition of a maximizing path. Book, Chapter 14. Fixed positive
fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.SegmentPay

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {H : TailParameters}
  {n : Counts} {b : ℝ} {t u l s d : Time} {x y z : ℤ}
  {v : ℝ → ℝ} {a w h X p e E c D q r V g θ T ξ B C L R ν Z A U Y : ℝ}

variable {m : Marks} {i j k : ℤ} {f : Finset ℝ} {F J : ℝ} {t₀ t₁ t₂ : Time}

lemma merge_slice (h₀ : t₀ ≤ t₁) (h₁ : t₁ ≤ t₂)
    (hE : 0 ≤ E) (he : e ≤ 7/8*E)
    (h : segmentPay n m v d ν Z w (112*E) t₀ t₂)
    (hl : SlicePay n m v d ν Z w e t₀ t₁)
    (hr : SlicePay n m v d ν Z w e t₁ t₂) :
    SlicePay n m v d ν Z w E t₀ t₂ := by
  refine ⟨h,?_,?_,?_⟩
  · intro u hu
    rcases le_total u t₁ with hs|hs
    · exact (hl.front u ⟨hu.1,hs⟩).raise (by linarith)
    exact segmentPay.merge h₀ hs hl.whole (hr.front u ⟨hs,hu.2⟩) (by linarith)
  · intro u hu
    rcases le_total t₁ u with hs|hs
    · exact (hr.back u ⟨hs,hu.2⟩).raise (by linarith)
    exact segmentPay.merge hs h₁ (hl.back u ⟨hu.1,hs⟩) hr.whole (by linarith)
  intro u l hu hul hlt
  rcases le_total t₁ u with h₂|h₂
  · exact (hr.inner u l h₂ hul hlt).raise (by linarith)
  rcases le_total l t₁ with h₃|h₃
  · exact (hl.inner u l hu hul h₃).raise (by linarith)
  exact segmentPay.merge h₂ h₃ (hl.back u ⟨hu,h₂⟩) (hr.front l ⟨h₃,hlt⟩) (by linarith)

end Chord

end TetrominoDeposition.Cell
