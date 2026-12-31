/-
Le Chen. Stationary bounds and path range with common constants. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.StationaryRange
public import TetrominoDeposition.Ages.StationaryThrough
public import TetrominoDeposition.Ages.AgeTarget
import Mathlib.Tactic.Linarith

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

variable {ν : Measure (Profile ℝ)} {ω : Ω} {i : ℤ} {q : ℝ}

variable {W b ζ τ Z V J U : ℝ} {x y : ℤ}

theorem stationary_bounds {α : unitInterval}
    (hi : AgeInput.{v} α a γ) (ha : 0 < a) (hcap : 0 < cap)
    (hall : AllHorizons.{v} α a cap) (hz : 0 < ζ) (hb : 0 < b) (hL : 0 < L)
    (hf : AtFraction.{v} α fun X => X.FlatRatios cap ζ R b L)
    (hflat : FlatInput.{v} α) :
    ∃ d D : ℝ, 0 < d ∧ 0 < D ∧ ∀ {e E : ℝ}, e ≤ d → D ≤ E →
      AtFraction.{v} α fun X => X.StationaryBounds cap e E := by
  obtain ⟨h,c,C,_,_,hs⟩ := hi.1
  obtain ⟨M,_,_,_,hv⟩ := hi.2
  obtain ⟨_,_,_,_,hi'⟩ := hflat
  obtain ⟨k,K,hc,hK,hh⟩ := hall (1/8) (by constructor <;> norm_num)
  obtain ⟨d,D,hd,hD,hr⟩ := stationary_range.{v} hc hK hb hL ha hcap hz c C γ M R
  let V := currentFactor k K
  have hV : 0 < V := currentFactor_pos k hK
  refine ⟨d,max D (max (2+K) (max V (V*K))),hd,hD.trans_le (le_max_left _ _),?_⟩
  intro e E he hE Ω _ X hx
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hE
  obtain ⟨h₃,h₄⟩ := max_le_iff.mp h₂
  obtain ⟨h₅,h₆⟩ := max_le_iff.mp h₄
  obtain ⟨hk,_,hs'⟩ := hs Ω X hx
  obtain ⟨_,hv',hg⟩ := hv Ω X hx
  have hh' := hh Ω X hx
  have hu : |(0:ℝ)| ≤ a := by simpa only [abs_zero] using ha.le
  refine ⟨hr h hk hs' hv' hh' (hf Ω X hx) he h₁,?_⟩
  intro ν hl
  have ht' := (hi' Ω X hx).1.2 ν hl
  have hm {t : ℝ} (ht : 1 ≤ t) := stationary_through h hk hs' hg ha hc hK hh' hl ht' ht
  constructor
  · intro p hp
    have ht := ((hh' 0 hu).1 1 le_rfl).2.1
    rw [Real.sqrt_one,mul_one] at ht
    exact ((hm le_rfl).2.1 p ⟨hp.1,hp.2.le⟩).trans
      ((mul_le_mul_of_nonneg_left ht hV.le).trans h₆)
  intro t ht
  have hB := envelope_pos (θ := 1/8) hs' hu ht
  have hH : 0 < X.slope 0 (1/8) cap t :=
    cutoff_pos hv' hcap (zero_lt_one.trans_le ht) hB 0
  obtain ⟨hs₁,hs₂,hs₃⟩ := hm ht
  exact ⟨fun i => (hs₁ i).trans (mul_le_mul_of_nonneg_right h₃ (by positivity)),
    (hs₂ t ⟨zero_le_one.trans ht,le_rfl⟩).trans (mul_le_mul_of_nonneg_right h₅ hB.le),
    hs₃.trans (mul_le_mul_of_nonneg_right (by linarith only [h₃]) hH.le)⟩

end Diagram

end TetrominoDeposition.Ages
