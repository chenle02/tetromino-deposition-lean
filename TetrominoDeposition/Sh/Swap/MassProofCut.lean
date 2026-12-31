/- Le Chen. J3, Chapter 20. -/
module

public import TetrominoDeposition.Sh.Swap.MassProofData

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Function
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.Swap

open Graphical Shells Anchor Exchange
open Shells.Variables (Scales radius side)

universe u

namespace Restore

/-- Pointwise partition on a ring-free layer. The witness is needed only
outside the spatial window when the original weight is strictly positive.
The time endpoints may be charged to either of the two end intervals. -/
lemma compare_cut {Ω : Type*} {ω : Ω} {E : Set Ω} {d : Cuts.Data} {m : Counts}
    {C P L ρ : ℝ} {o : Cut}
    (hw : ω ∈ E → d.WitnessEvent m C P) (hc : C * d.T ≤ d.n ^ (4:ℝ))
    (ho : o.1 ∈ Ioo 0 (d.T:ℝ)) (hf : ∀ i, ¬ring m i (d.T - o.1.toNNReal))
    (hy : 0 ≤ Vacancy.Y m d.T d.A d.right o)
    (hx : Vacancy.capped m d.T d.A d.right o L ∈
      Icc 0 (Vacancy.X m d.T d.A d.right o)) :
    let X := fun q => Vacancy.capped m d.T d.A d.right q L
    let Y := fun q => Vacancy.Y m d.T d.A d.right q
    let U := bulk d.n d.T ρ
    d.weight m o - (U.indicator X o + U.indicator Y o) ≤
      {q : Cut | q.1 ≤ d.n ^ (1-ρ/8)}.indicator (d.weight m) o +
      {q : Cut | (d.T:ℝ)/2 ≤ q.1}.indicator (d.weight m) o +
      d.removed m L o + Eᶜ.indicator (fun _ => d.weight m o) ω := by
  intro X Y U
  have hw₀ : 0 ≤ d.weight m o := add_nonneg (hx.1.trans hx.2) hy
  have hl : 0 ≤ d.removed m L o := sub_nonneg.mpr hx.2
  have he : 0 ≤ {q : Cut | q.1 ≤ d.n ^ (1-ρ/8)}.indicator (d.weight m) o :=
    by unfold Set.indicator; split <;> first | exact hw₀ | exact le_rfl
  have ht : 0 ≤ {q : Cut | (d.T:ℝ)/2 ≤ q.1}.indicator (d.weight m) o :=
    by unfold Set.indicator; split <;> first | exact hw₀ | exact le_rfl
  have hb : 0 ≤ Eᶜ.indicator (fun _ => d.weight m o) ω :=
    by unfold Set.indicator; split <;> first | exact hw₀ | exact le_rfl
  by_cases h : o ∈ U
  · rw [indicator_of_mem h, indicator_of_mem h]
    have heq : d.weight m o - (X o + Y o) = d.removed m L o := by
      unfold Cuts.Data.weight Cuts.Data.removed X Y
      ring
    rw [heq]
    linarith
  rw [indicator_of_notMem h,indicator_of_notMem h]
  by_cases hω : ω ∈ E
  · by_cases hpos : 0 < d.weight m o
    · have hz := (witness_site (hw hω) (o := o) ⟨ho,hf,hpos⟩).trans hc
      rcases le_total o.1 (d.n^(1-ρ/8)) with h₁|h₁
      · rw [indicator_of_mem (show o ∈ {q : Cut | q.1 ≤ d.n ^ (1-ρ/8)} from h₁)]
        linarith
      have h₂ : (d.T:ℝ)/2 ≤ o.1 := le_of_not_ge fun h₂ => h ⟨h₁,h₂,hz⟩
      rw [indicator_of_mem (show o ∈ {q : Cut | (d.T:ℝ)/2 ≤ q.1} from h₂)]
      linarith
    · linarith
  rw [indicator_of_mem (show ω ∈ Eᶜ from hω)]
  linarith

end Restore

end TetrominoDeposition.Sh.Swap
