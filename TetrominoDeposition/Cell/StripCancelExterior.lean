/-
Le Chen. Exterior cancellation and the cost of one strip visit. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripCancelTarget
public import TetrominoDeposition.Cell.AvoidStripsClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {μ : Measure Catalogue} [IsProbabilityMeasure μ]
  {G V J m : Catalogue → ℝ} {S : Set ℤ} {E : Set Catalogue} {B : ℝ}
  {W : ℕ} {i : ℤ} {R : Catalogue → Counts × Bits}
  {T : Time} {F : ℤ → Set Time} {side : Bool} {u c z q : ℝ}

lemma strip_avoid_meas (hr : Measurable R) (hf : ∀ y, OrdConnected (F y))
    (hm : Measurable m) (B : ℝ) (T : Time) (u : ℝ) (side : Bool) (c z q : ℝ) :
    Measurable (fun x => avoidRamp u side c z q (m x - B) (avoidBest T u F (R x))) :=
  (avoid_ramp_meas hf T u side c z q).comp (hr.prodMk (hm.sub measurable_const))

lemma strip_avoid_same (hi : iIndepFun wholeRow μ) (hm : seesRows S m)
    (hr : ∀ᵐ x ∂μ, good (R x).1 ∧ exactDepth (R x).1)
    (he : ∀ᵐ p ∂μ.prod μ, sameExterior T F (R p.1) (R (takeRows S p.1 p.2)))
    (B u : ℝ) (side : Bool) (c z q : ℝ) :
    let J := fun x => avoidRamp u side c z q (m x - B) (avoidBest T u F (R x))
    ∀ᵐ p ∂μ.prod μ, J (takeRows S p.1 p.2) = J p.1 := by
  intro J
  have hp : MeasurePreserving Prod.fst (μ.prod μ) μ := measurePreserving_fst
  filter_upwards [he,hp.quasiMeasurePreserving.ae hr,
    (select_mp hi S).quasiMeasurePreserving.ae hr] with p h hx hy
  have ht := avoid_best_same hx.1 hy.1 h u
  unfold selectRows at ht
  dsimp only [J]
  rw [hm p.1 p.2,← ht]

end Chord

end TetrominoDeposition.Cell
