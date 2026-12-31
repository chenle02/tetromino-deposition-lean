/-
Le Chen. One maximizing path and avoidance of moving strips. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.AvoidStripsTarget
public import TetrominoDeposition.Cell.IndexMeas

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

variable {F : ℤ → Set Time} {n : Counts} {b : Bits} {T s t r : Time}
  {y c : ℤ} {top : Bool} {l : List ℤ} {u : ℝ} {X Y : Counts × Bits}

lemma strip_interval (T a b : Time) (ν : ℝ) (W : ℕ) (i y : ℤ) :
    OrdConnected (stripTimes T a b ν W i y) := by
  refine ⟨fun s hs t ht r hr => ?_⟩
  refine ⟨⟨hs.1.1.trans_le hr.1,hr.2.trans ht.1.2⟩,?_⟩
  rcases le_total 0 ν with h|h
  · have hm : Monotone (fun z => relativeSite T ν z y) := by
      intro p q hp
      exact sub_le_sub_left (mul_le_mul_of_nonneg_left (sub_le_sub_left
        (show (p:ℝ) ≤ q from hp) _) h) _
    exact ⟨hs.2.1.trans (hm hr.1),(hm hr.2).trans_lt ht.2.2⟩
  have hm : Antitone (fun z => relativeSite T ν z y) := by
    intro p q hp
    exact sub_le_sub_left (mul_le_mul_of_nonpos_left (sub_le_sub_left
      (show (p:ℝ) ≤ q from hp) _) h) _
  exact ⟨ht.2.1.trans (hm hr.2),(hm hr.1).trans_lt hs.2.2⟩

lemma span_hit (hf : OrdConnected (F y)) :
    ¬ clearSpan F y s t ↔
      s ≤ t ∧ (∃ a ∈ F y, a ≤ t) ∧ (∃ b ∈ F y, s ≤ b) := by
  constructor
  · intro h
    unfold clearSpan at h
    push Not at h
    obtain ⟨r,hr,h⟩ := h
    exact ⟨hr.1.trans hr.2,⟨r,h,hr.2⟩,r,h,hr.1⟩
  rintro ⟨hst,⟨a,ha,hat⟩,b,hb,hsb⟩ h
  rcases le_total s a with hs|hs
  · exact h a ⟨hs,hat⟩ ha
  exact h s ⟨le_rfl,hst⟩ (hf.out ha hb ⟨hs,hsb⟩)

end Chord

end TetrominoDeposition.Cell
