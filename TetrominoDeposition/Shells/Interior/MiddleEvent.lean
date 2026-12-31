/-
Le Chen. Sum the disjoint observations before charging any other failures. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.Interior.MiddlePair
public import TetrominoDeposition.Shells.Interior.ExteriorSum

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ)
open Variables (Scales)
open Diameter (slab)

open Diameter (Data)

variable {Ω : Type*} [MeasurableSpace Ω] {s l b h δ a t u U v V : ℝ}
  {J : Set ℤ} {k : ℕ}

lemma MiddleCuts.event (g : MiddleCuts a t u U v V s l) (D : Data Ω)
    (hn : Narrow D.μ s l b h (δ/(2*(k:ℝ)*k)) J)
    (hk : 0 < k) (hδ : 0 < δ) (hh : 0 < h) (hj : J.Finite)
    (speed d y w : ℝ) :
    ∃ E, MeasurableSet E ∧ D.μ.real E ≤ δ ∧
      ∀ X, Cutting X → FiniteSearch X → RegularAxis X →
        Light u U speed d J X k → Light v V speed d J X k →
        (∀ p, Own a t y w b X p → OnBands u U v V speed d J X p) →
        X ∉ E → Covered (2*k*k) h (Mid a t y w b X) := by
  obtain ⟨L,hl,h₁,h₂⟩ := g.early.cells hj speed d k
  obtain ⟨R,hr,h₃,h₄⟩ := g.late.cells hj speed d k
  choose E he hb hw using g.pair D hn hk hδ hh speed d y w
  have hs := g.start.trans (g.first.trans g.gap)
  have ht := g.gap'.trans (g.last.trans g.stop)
  have h := exterior_test D hs (g.pre.trans g.post) ht hδ.le L R E hl hr
    (fun i j => ⟨he i j,hb i j⟩)
  refine ⟨_,MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j =>
    (((hl.1 i).1.inter (hr.1 j).1).inter (he i j).1),h,?_⟩
  intro X hc hf hx hL hR hp ho
  obtain ⟨i,hi⟩ := h₂ X hx hc hf hL
  obtain ⟨j,hj⟩ := h₄ X hx hc hf hR
  exact hw i j X hc hf hx (h₁ X hx i hi) (h₃ X hx j hj) hp
    (fun hh => ho (mem_iUnion₂.mpr ⟨i,j,⟨hi,hj⟩,hh⟩))

end TetrominoDeposition.Shells.Interior
