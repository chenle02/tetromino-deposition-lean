/-
Le Chen. Conditional estimate for a pair of observations and their two covers. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.MiddleBad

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

lemma MiddleCuts.pair (g : MiddleCuts a t u U v V s l) (D : Data Ω)
    (hn : Narrow D.μ s l b h (δ/(2*(k:ℝ)*k)) J)
    (hk : 0 < k) (hδ : 0 < δ) (hh : 0 < h)
    (speed d y w : ℝ) (L R : BandData) :
    ∃ E, LocalSet s (s+l) E ∧ D.μ.real E ≤ δ ∧
      ∀ X, Cutting X → FiniteSearch X → RegularAxis X →
        Match u U speed d id (fun _ => before s) J k L X →
        Match v V speed d (fun _ => after (s+l)) id J k R X →
        (∀ p, Own a t y w b X p → OnBands u U v V speed d J X p) →
        X ∉ E → Covered (2*k*k) h (Mid a t y w b X) := by
  by_cases hfit : L.1.Fits u U J k ∧ R.1.Fits v V J k
  · obtain ⟨E,he,hd,hw⟩ := middle_weight D hn hk hδ hh hfit.1 hfit.2 a t y w
    refine ⟨E,he,hd,fun X hx hf hr hl hh' hp ho => hw X hr ho ?_⟩
    rintro z ⟨p,hp',rfl⟩
    exact g.serves hx hf hl hh' hp' (hp _ hp')
  · refine ⟨∅,⟨MeasurableSet.empty,fun _ _ _ _ _ => rfl⟩,?_,?_⟩
    · simpa using hδ.le
    · intro _ _ _ _ hl hr
      exact (hfit ⟨hl.1,hr.1⟩).elim

end TetrominoDeposition.Shells.Interior
