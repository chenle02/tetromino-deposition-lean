/-
Le Chen. Apply the Poisson separation estimate on an auxiliary space.
-/
module

public import TetrominoDeposition.Ring.FinalCount.Change
public import TetrominoDeposition.Ring.FinalCount.Suffix
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function
open scoped NNReal

namespace TetrominoDeposition.Ring.FinalCount

open Graphical

attribute [local instance] Lift.wordSpace Lift.wordSingleton

variable {S : Type u} [MeasurableSpace S] {Q : Measure S} [IsProbabilityMeasure Q]
  {L : ℕ} [NeZero L] {α : unitInterval} {Z : S → Stream L}

/-- The hypothesis on the short word is exactly the application of
Apart at one duration. It applies on the caller's product with ℕ. -/
def Separate {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (W : Ω → List (Letter L))
    (bound gain : ℝ) : Prop :=
  ∀ (U : Type u) [MeasurableSpace U] (R : Measure U) [IsProbabilityMeasure R]
    (w : U → List (Letter L)) (h : U → Surface L), IdentDistrib w W R P →
    AEMeasurable h R → IndepFun h w R →
      let G := fun ω => peak (h ω) - low (h ω)
      Integrable G R → (∫ ω, G ω ∂R) ≤ bound →
        let H := fun ω => run (w ω) (h ω)
        ∀ x y : ZMod L, L ≤ 3 * min (y-x).val (x-y).val →
          let D := fun ω => |H ω x - H ω y|
          Integrable D R ∧ gain ≤ ∫ ω, D ω ∂R

lemma transfer {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {W : Ω → List (Letter L)}
    {r : Time} (hl : 3 ≤ L) (hp : PoissonEstimates.prefixLaw α P W r)
    {D b g : ℝ} (hc : Charges.{u} D) (hs : Separate P W b g)
    (hz : IID Q (letterLaw L (Cell.cellLaw α)) Z) (j m : ℕ) (hr : (r:ℝ) = (m:ℝ)/L)
    (hG : let G := fun ξ => peak (height (Z ξ) j) - low (height (Z ξ) j)
      Integrable G Q ∧ (∫ ξ, G ξ ∂Q) ≤ b)
    (x y : ZMod L) (far : L ≤ 3 * min (y-x).val (x-y).val) :
    g ≤ (∫ ξ, |height (Z ξ) (j+m) x - height (Z ξ) (j+m) y| ∂Q)
      + 2 * (D * Real.sqrt ((r:ℝ) / L)) := by
  let R := Q.prod (poissonMeasure m)
  let U := fun ω : S × ℕ => Z ω.1
  let J := @Prod.snd S ℕ
  let w := fun ω => suffix j (U ω) (J ω)
  let h := fun ω => height (U ω) j
  have proj : HasLaw Prod.fst Q R := measurePreserving_fst.hasLaw
  obtain ⟨hu, hm, hj, hi⟩ := fresh hz m
  obtain ⟨mh, iw⟩ := independent hu hm hi j
  have step := hs (S × ℕ) R w h (shifted hu hm hi j m hj r hr hp)
    mh.aemeasurable iw (proj.integrable_comp hG.1)
    ((proj.integral_comp hG.1.aestronglyMeasurable).le.trans hG.2) x y far
  let V := fun ω => height (U ω) (j+J ω)
  have eq : (fun ω => run (w ω) (h ω)) = V := funext fun _ => run_suffix _ _ _
  rw [eq] at step
  have ih := gap_integrable hz (j+m) x y
  have hrestore := restore (H := fun ω => height (U ω) (j+m)) (V := V) x y
    (proj.integrable_comp ih) step.1 (hc α L hl (S × ℕ) R U hu j m J hm hj hi)
  rw [hr, ← proj.integral_comp ih.aestronglyMeasurable]
  exact step.2.trans hrestore

end TetrominoDeposition.Ring.FinalCount
