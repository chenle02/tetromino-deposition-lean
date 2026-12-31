/-
Le Chen. A local minimum with a uniform mean and exponential envelope. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Selected.DeficitAverage
public import TetrominoDeposition.Shells.Selected.DeficitReader
public import TetrominoDeposition.Shells.Selected.DeficitRange
public import TetrominoDeposition.Shells.Selected.DeficitTail
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Selected

open Cell (AxisZ)
open Diameter (slab panel Region)

variable {Ω : Type*} [MeasurableSpace Ω] {R : Measure Ω} [IsProbabilityMeasure R]
  {f : Ω → AxisZ} {a t v B c C τ ρ U K : ℝ} {J : Set ℤ}
  {G : ℤ → AxisZ → ℝ} {Z : AxisZ → ℝ} {i : ℤ}

lemma deficit_local (mf : Measurable f) (hB : 0 < B) (hc : 0 < c) (hC : 0 < C)
    (hτ : 0 < τ) (hρ : 0 < ρ) (hJ : Short J (deficit_radius c C*B^2)) (hi : i ∈ J)
    (ho : Oscillation (R.map f) G C)
    (hg : ∀ j, Measurable (G j) ∧ (Region.mk a (a+t) univ).Local (G j) ∧
      Integrable (G j) (R.map f))
    (hx : ∀ᵐ ω ∂R, ∀ j, Greatest (slab a t (f ω)) j (G j (f ω)) ∧
      Greatest (panel a t (f ω)) j (G j (f ω)))
    (hd : c*B ≤ v*t - (∫ X, G i X ∂R.map f))
    (he : Integrable (fun X => Real.exp (τ*|G i X-v*t|/B)) (R.map f))
    (hu : (∫ X, Real.exp (τ*|G i X-v*t|/B) ∂R.map f) ≤ U)
    (mz : Measurable Z) (hz : Integrable (fun X => Real.exp (ρ*Z X)) (R.map f))
    (hk : (∫ X, Real.exp (ρ*Z X) ∂R.map f) ≤ K)
    (hp : ∀ᵐ ω ∂R, 0 ≤ Z (f ω) ∧ ∀ p, panel a t (f ω) p →
      (p.start:ℝ) ∈ Ico ((i:ℝ)-B^2/2) ((i:ℝ)-B^2/2+B^2) →
      |(p.displacement:ℝ)|/(2*B^2) - Z (f ω) ≤ p.cost v/B) :
    ∃ L : AxisZ → ℝ, Measurable L ∧ (Region.mk a (a+t) univ).Local L ∧
      (∀ᵐ ω ∂R, LeastCost (fun p => slab a t (f ω) p ∧ p.start ∈ J) v ↑(L (f ω))) ∧
      Integrable (fun X => L X/B) (R.map f) ∧ c/2 ≤ (∫ X, L X/B ∂R.map f) ∧
      Integrable (fun X => Real.exp (min τ ρ*|L X/B|)) (R.map f) ∧
      (∫ X, Real.exp (min τ ρ*|L X/B|) ∂R.map f) ≤ U+K := by
  have : IsProbabilityMeasure (R.map f) :=
    (Measure.isProbabilityMeasure_map_iff mf.aemeasurable).mpr inferInstance
  obtain ⟨Q,mQ,hQ,iQ,q⟩ := deficit_reader hJ (fun j => (hg j).1) (fun j => (hg j).2.1)
    (fun j => (hg j).2.2)
  refine ⟨fun X => v*t-Q X,measurable_const.sub mQ,?_,?_,
    ((integrable_const _).sub iQ).div_const _,?_,?_⟩
  · intro X Y hX hY e
    exact congrArg (fun x => v*t-x) (hQ X Y hX hY e)
  · filter_upwards [hx] with ω hω
    exact deficit_least (fun j => (hω j).1) (q _).1 (q _).2 v
  · exact deficit_average hc hC hB ho hJ hi (hg i).2.2 iQ (fun X => (q X).1) hd
  · refine deficit_tail hB hτ hρ mQ (fun X => (q X).2 i hi) ?_ he hu hz hk
    rw [ae_map_iff mf.aemeasurable (measurableSet_le (by fun_prop) mz)]
    filter_upwards [hx,hp] with ω hω hp'
    exact deficit_bin hB hJ hi (fun j => (hω j).2) (q _).1 hp'.2

end TetrominoDeposition.Shells.Selected
