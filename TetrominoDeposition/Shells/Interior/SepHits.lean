/-
Le Chen. Uniform small probability of hitting a prescribed interval. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.SepSingle
public import TetrominoDeposition.Shells.Interior.SepWidth

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Interior

open Diameter (Data power_width_pos)
open MeasureTheory Filter

lemma sep_small (N : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ h : ℝ, 0 < h ∧ (N : ℝ)*h ≤ δ := by
  have hp : 0 < (N : ℝ)+1 := by positivity
  refine ⟨δ/(N+1),div_pos hδ hp,?_⟩
  rw [← mul_div_assoc,div_le_iff₀ hp]
  linarith only [hδ]

lemma sep_hits {Ω : Type*} [MeasurableSpace Ω] (D : Data Ω)
    (hs : SpatialLaw D.μ) (hc : Cover D.μ D.S) {K δ : ℝ} (hK : 1 ≤ K) (hδ : 0 < δ) :
    ∃ h b₀ : ℝ, 0 < h ∧ 0 < b₀ ∧
      ∀ᶠ t : ℝ in atTop, ∀ b ∈ Ioc (0:ℝ) b₀, ∀ a : ℝ, ∀ y z : ℤ, ∀ A,
        Reads (sepHit a t y (K*D.W t) (b*D.B t) (h*D.W t) z) A → D.μ.real A ≤ δ := by
  obtain ⟨M,hM⟩ := hc (K+1) (by linarith) _ (half_pos hδ)
  obtain ⟨u,hu,hbound⟩ := sep_small M (half_pos hδ)
  have hh : 0 < u/9 := by positivity
  obtain ⟨b₀,hb,h⟩ := hM (u/9) hh
  refine ⟨u/9,b₀,hh,hb,?_⟩
  filter_upwards [h,sep_width D.physical hh,eventually_gt_atTop 0]
    with t ht hw ht₀ b hb' a y z A ha
  obtain ⟨E,he,hμ⟩ := ht b hb' a y
  rw [add_mul,one_mul] at he
  refine (sep_single D hs (power_width_pos D.physical ht₀) hw he ha).trans ?_
  linarith only [hμ,hbound]

end TetrominoDeposition.Shells.Interior
