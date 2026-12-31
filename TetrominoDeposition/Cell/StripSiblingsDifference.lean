/-
Le Chen. Sibling invariance of differences on the original film. Book, Chapter 14
L:power-median.
-/
module

public import TetrominoDeposition.Cell.StripSiblingsRows

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace StripSiblings

variable {α : unitInterval} {ρ : Measure Film} [IsProbabilityMeasure ρ]
  {a b l : Time} {v u : SlideList} {Z : Counts × Bits → ℝ}
  {W : ℕ} {B : ℝ}

lemma sibling (hc : MarkedClocks α ρ frames flags) (sep : a+l ≤ b ∨ b+l ≤ a)
    (hv : endsBy v l) (hW : 0 < W) (hB : 0 ≤ B) (hm : Measurable Z)
    (hb : ∀ᵐ f ∂ρ, |Z (frames f,flags f)| ≤ 2*B)
    (hz : unchanged ρ (refreshChild b l u) (fun f => Z (frames f,flags f)))
    (L : ℕ) (i : ℤ) :
    unchanged ρ (refreshChild b l u) (filmDiff ρ a l v W L Z i) := by
  let D := filmDiff ρ a l v W L Z i
  let X := refreshChild a l v
  let Y := refreshChild b l u
  have hX := insertFirst_mp (refreshChild_mp hc a l v)
  have hY := refreshChild_mp hc b l u
  obtain ⟨hd,he,_⟩ := (stripReadback a l v hv α ρ hc W L B Z hW hB hm hb).2.2 i
  have ht : MeasurableSet {p : Film × Film | D (Y p.1 p.2) = D p.1} :=
    measurableSet_eq_fun (hd.comp hY.measurable) (hd.comp measurable_fst)
  refine film_test hX ht ?_
  apply (Measure.ae_prod_iff_ae_ae (ht.preimage hX.measurable)).mpr
  filter_upwards [sections hc sep hz v] with p hp
  have hU (f : Film) : Measurable (Z ∘ readChild a l v f) :=
    (hm.comp (readChild_meas a l v)).comp measurable_prodMk_left
  filter_upwards [diff_eq hc W L i (hU (Y p.1 p.2)) (hU p.1) hp] with g hg
  change D (refreshChild b l u (refreshChild a l v p.1 g) p.2) = D (X p.1 g)
  rw [← commute sep]
  exact (he (Y p.1 p.2) g).trans (hg.trans (he p.1 g).symm)

end StripSiblings

end TetrominoDeposition.Cell
