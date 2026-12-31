/-
Le Chen. The score envelope, both scales and truncated moments. Book, Chapter 14. Physical
units at fixed positive α.
-/
module

public import TetrominoDeposition.Cell.RootOrder

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped Topology

variable {v : ℝ → ℝ} {a s t w x y z r ε δ τ q k c : ℝ} {P : TailParameters}
  {F : ℝ → ℝ}

lemma root_exists (hf : Controlled F ε) (hr : 1 ≤ r) :
    1 ≤ rootAt F r ∧ rootAt F r = r * F (rootAt F r) := by
  let S := {x : ℝ | 1 ≤ x ∧ x ≤ r*F x}
  have hp := zero_lt_one.trans_le hr
  have hs : 1 ∈ S := ⟨le_rfl,one_le_mul_of_one_le_of_one_le hr (hf.lower 1 one_pos)⟩
  let b := (r*F 1)^(1/(1-ε))
  have hb : 1 ≤ b ∧ r*F 1*b^ε = b := grow_root_factor hf.sublinear hs.2
  have hu : r*F b ≤ b := by
    have he := hf.growth 1 b one_pos hb.1
    rw [mul_one] at he
    linarith [mul_le_mul_of_nonneg_left he hp.le,hb.2]
  have hB : BddAbove S := ⟨b,fun _ hx => root_test hf hp
    (zero_lt_one.trans_le hx.1) hx.2 (zero_lt_one.trans_le hb.1) hu⟩
  have h₁ : 1 ≤ rootAt F r := le_csSup hB hs
  have h₂ : rootAt F r ≤ r * F (rootAt F r) := by
    refine csSup_le (s:=S) ⟨1,hs⟩ fun x hx => hx.2.trans ?_
    exact mul_le_mul_of_nonneg_left
      (hf.mono x _ (zero_lt_one.trans_le hx.1) (le_csSup hB hx)) hp.le
  refine ⟨h₁,le_antisymm h₂ (le_csSup hB ?_)⟩
  exact ⟨h₁.trans h₂,mul_le_mul_of_nonneg_left
    (hf.mono _ _ (zero_lt_one.trans_le h₁) h₂) hp.le⟩

lemma root_unique (hf : Controlled F ε) (hr : 1 ≤ r)
    (hx : 0 < x) (he : x = r*F x) : x = rootAt F r := by
  obtain ⟨h₁,h₂⟩ := root_exists hf hr
  have hp := zero_lt_one.trans_le hr
  have hq := zero_lt_one.trans_le h₁
  exact le_antisymm (root_test hf hp hx he.le hq h₂.ge) (root_test hf hp hq h₂.le hx he.ge)

end Chord

end TetrominoDeposition.Cell
