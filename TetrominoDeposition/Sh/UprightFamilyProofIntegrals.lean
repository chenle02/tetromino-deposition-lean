/-
Le Chen. BAR3 normalized family. One factor of four for the price differential and one for the
density, P:sh-bar-price, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightFamilyProofGains
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Upright.FamilyProof

open Graphical Bar

variable (n : Counts) (r H : Time) (l : Ordered.Offers)

open scoped Pointwise

lemma rescale_integral {S T : Set ℝ} {f g : ℝ → ℝ}
    (hs : ∀ b, 4*b ∈ S ↔ b ∈ T) (hf : ∀ b, f (4*b) = 4 * g b) :
    (∫ b in S, f b) / 16 = ∫ b in T, g b := by
  have hS : (4 : ℝ) • T = S := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact (hs x).mpr hx
    · intro hy
      have h : 4 * (y / 4) = y := by ring
      exact ⟨y/4,(hs _).mp (h.symm ▸ hy),h⟩
  have h := Measure.setIntegral_comp_smul_of_pos volume f T (by norm_num : (0:ℝ) < 4)
  rw [hS,Module.finrank_self,pow_one] at h
  simp only [smul_eq_mul,hf,integral_const_mul] at h
  linarith

theorem priceUnits : PriceUnits := by
  intro n _ r H _ l o
  refine ⟨delta n r H l,fun b => ⟨price_iff n r H l o b, fun _ =>
    ⟨density n r H l o b, fun L _ => clipped n r H l o b L⟩⟩,?_,?_⟩
  · exact rescale_integral (price_iff n r H l o) (density n r H l o)
  · intro L _
    exact rescale_integral (price_iff n r H l o) (fun b => clipped n r H l o b L)

end TetrominoDeposition.Sh.Upright.FamilyProof
