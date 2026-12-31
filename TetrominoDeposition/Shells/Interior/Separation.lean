/-
Le Chen. Separation of the midpoint sets of two independent copies. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.SepProduct
public import TetrominoDeposition.Shells.Interior.SepSection
public import TetrominoDeposition.Shells.Interior.SepHits

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Interior

open Diameter (Data)
open MeasureTheory Filter

lemma separation {Ω : Type*} [MeasurableSpace Ω] (D : Data Ω)
    (hs : SpatialLaw D.μ) (hc : Cover D.μ D.S) : Separation D.μ D.S := by
  intro K hK δ hδ
  obtain ⟨M,hM⟩ := hc K hK _ (half_pos hδ)
  obtain ⟨η,hη,he⟩ := sep_small M (half_pos hδ)
  obtain ⟨h,b₀,hh,hb₀,h₂⟩ := sep_hits D hs hc hK hη
  obtain ⟨b₁,hb₁,h₁⟩ := hM h hh
  let b := min b₀ b₁
  have hb : 0 < b := lt_min hb₀ hb₁
  refine ⟨h,b,hh,hb,?_⟩
  filter_upwards [h₁,h₂] with t ht₁ ht₂ a y
  obtain ⟨E,hE,hu⟩ := ht₁ b ⟨hb,min_le_right _ _⟩ a y
  obtain ⟨A,hA,_⟩ := near_reads a t y (K*D.W t) (b*D.B t) (h*D.W t)
  refine ⟨A,hA,le_trans (sep_product D hA.1 hE.1
    (mul_nonneg (Nat.cast_nonneg M) hη.le) ?_) ((add_le_add hu he).trans_eq (add_halves δ))⟩
  intro X hX hx
  have hv := not_not.mp (mt (hE.2 _ hX).mpr hx)
  exact sep_section D hA (ht₂ b ⟨hb,min_le_left _ _⟩ a y) hX hv

end TetrominoDeposition.Shells.Interior
