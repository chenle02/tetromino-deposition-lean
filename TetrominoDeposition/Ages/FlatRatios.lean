/-
Le Chen. Ratios of all three flat scales from the horizon theorem. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.RatioHalf
public import TetrominoDeposition.Ages.RatioWidth
public import TetrominoDeposition.Ages.AgeTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

variable {a c C u T t r p z γ M L θ cap H k K B P D ξ l R m A : ℝ} {n : ℕ}

lemma FlatThrough.mono (hf : X.FlatThrough K) (hK : 0 < K) (hL : K ≤ L) :
    X.FlatThrough L := by
  intro t ht p hp
  obtain ⟨hi,hb,hv⟩ := hf t ht p hp
  have hn := (integral_nonneg fun _ => le_max_right _ _).trans hb
  have hle := mul_le_mul_of_nonneg_right hL (nonneg_of_mul_nonneg_right hn hK)
  exact ⟨hi,hb.trans hle,hv.trans (pow_le_pow_left₀ hn hle _)⟩

theorem flat_ratios {α : unitInterval} (hi : AgeInput.{v} α a γ) (ha : 0 < a)
    (hc : 0 < cap) (hall : AllHorizons.{v} α a cap) :
    ∃ ζ A b B : ℝ, 0 < ζ ∧ 1 < A ∧ 0 < b ∧ 0 < B ∧
      AtFraction.{v} α fun X => X.FlatRatios cap ζ A b B := by
  obtain ⟨h,c,C,_,_,hs⟩ := hi.1
  obtain ⟨M,_,_,_,hv⟩ := hi.2
  obtain ⟨k,K,hk,hK,hh⟩ := hall (1/8) (by constructor <;> norm_num)
  let L := max 1 (tailMomentConstant k (2*K)*K)
  have hL : 1 ≤ L := le_max_left _ _
  have hL' := zero_lt_one.trans_le hL
  obtain ⟨R,hR,hhalf⟩ := ratio_half.{v} hL ha c C
  obtain ⟨ζ,A,b,B,hζ,hA,hb,hB,hf⟩ := ratio_width.{v}
    (le_add_of_nonneg_right (by positivity) : 1 ≤ 1+4*L) hR hc ha c C M γ
  refine ⟨ζ,A,b,B,hζ,hA,hb,hB,?_⟩
  intro Ω _ X hx
  obtain ⟨hker,_,hs'⟩ := hs Ω X hx
  have ht : X.FlatThrough L := (flat_through h hker hs' ha hk (hh Ω X hx)).mono
    (mul_pos (tailMomentConstant_pos _ _) hK) (le_max_right _ _)
  exact hf hs' (hv Ω X hx).2.1 (ratio_linear h hker hs' ha hL' ht) (hhalf h hker hs' ht)

end Diagram

end TetrominoDeposition.Ages
