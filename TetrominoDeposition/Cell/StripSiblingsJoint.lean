/-
Le Chen. The same film works for all children and all strips. Book, Chapter 14 L:power-median.
-/
module

public import TetrominoDeposition.Cell.StripSiblingsSingle
public import TetrominoDeposition.Cell.StripSiblingsDifference

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace StripSiblings

variable {α : unitInterval} {ρ : Measure Film} [IsProbabilityMeasure ρ]
  {n W : ℕ} {t s l : Time} {B : ℝ} {Φ : Catalogue → ℝ}

lemma joint (hc : MarkedClocks α ρ frames flags) (t : Time) (hs : (n:Time)*l = s)
    (hW : 0 < W) (hB : 0 ≤ B) (hΦ : MemLp (Φ ∘ tape) 2 ρ) (L : ℕ)
    (v : Fin n → SlideList) (Z : Fin n → Counts × Bits → ℝ)
    (hv : ∀ k, endsBy (v k) l) :
    let h := fun k : Fin n => (k.val:Time)*l
    let a := fun k => t+h k
    let X := fun k => refreshChild (a k) l (v k)
    let D := fun k => filmDiff ρ (a k) l (v k) W L (Z k)
    (∀ k, Measurable (Z k) ∧ (∀ᵐ f ∂ρ,
      Z k (frames f,flags f) = clippedChild ρ tape Φ t s (h k) l B (tape f) ∧
      |Z k (frames f,flags f)| ≤ 2*B)) →
    ∀ᵐ p ∂ρ.prod (sample ρ n), ∀ k i,
      D k i (insertChildren X p) = D k i (X k p.1 (p.2 k)) := by
  intro h a X D hz
  have hh (k : Fin n) : h k + l ≤ s := (StripVisits.endpoint k l).trans_eq hs
  have hx (k : Fin n) : MeasurePreserving (uncurry (X k)) (ρ.prod ρ) ρ :=
    refreshChild_mp hc _ _ _
  have comm : ∀ i j, i ≠ j → ∀ f g r, X i (X j f r) g = X j (X i f g) r :=
    fun i j hij => commute (apart hij t l) _ _
  refine ae_all_iff.mpr fun k => ae_all_iff.mpr fun i => single X hx comm k ?_
  intro j hkj
  have he : a j + l ≤ t+s := by
    rw [show a j = t + h j from rfl, add_assoc]
    exact add_le_add_right (hh j) _
  have hsep := apart hkj t l
  obtain ⟨hm,hz'⟩ := hz k
  have hclip := clip hc hΦ (hh k) (show t ≤ a j from le_self_add) he hsep
    (v j) (Z := Z k) (hz'.mono fun _ hf => hf.1)
  exact sibling hc hsep (hv k) hW hB hm (hz'.mono fun _ hf => hf.2) hclip L i

end StripSiblings

end TetrominoDeposition.Cell
