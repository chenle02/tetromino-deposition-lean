/-
Le Chen. Comparison from one successful draw in the original environment. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.Count.LawRotate
public import TetrominoDeposition.Shells.Count.LawDensity
public import TetrominoDeposition.Shells.Common.DrawGood

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Count

open Cell (AxisZ)

open Insertion (Seeds uniforms)

variable {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure AxisZ}
  {ν : Measure Y} [IsProbabilityMeasure ν]

/-- A successful change with conditional probability at least one half
costs a factor of two in addition to the output density. -/
lemma law_change {f : Ω → AxisZ} {out : AxisZ × Seeds Unit → AxisZ}
    {A T A' : Set (AxisZ × Y)} {H : Set AxisZ} {g g' : AxisZ × Y → ℝ≥0∞} {K : ℝ≥0∞}
    (hf : MeasurePreserving f P μ) (ho : Measurable out)
    (ma : MeasurableSet A) (mt : MeasurableSet T) (ma' : MeasurableSet A')
    (mh : MeasurableSet H) (mg : Measurable g) (mg' : Measurable g')
    (hdens : ∀ q : AxisZ × Y → ℝ≥0∞, Measurable q →
      (∫⁻ w, q (Prod.map out id w) ∂(μ.prod (uniforms Unit)).prod ν) ≤
        K * ∫⁻ w, q w ∂μ.prod ν)
    (hT : ∀ᵐ w ∂P.prod ν, (f w.1,w.2) ∈ T)
    (hsuccess : ∀ᵐ w ∂P.prod ν, (f w.1,w.2) ∈ A →
      1/2 ≤ (uniforms Unit).real {s | out (f w.1,s) ∈ H})
    (hgood : ∀ᵐ w ∂(P.prod (uniforms Unit)).prod ν,
      (f w.1.1,w.2) ∈ A → out (f w.1.1,w.1.2) ∈ H → (out (f w.1.1,w.1.2),w.2) ∈ T →
      (out (f w.1.1,w.1.2),w.2) ∈ A' ∧ g (f w.1.1,w.2) ≤ g' (out (f w.1.1,w.1.2),w.2)) :
    (∫⁻ w, A.indicator g w ∂μ.prod ν) ≤ (2*K) * ∫⁻ w, A'.indicator g' w ∂μ.prod ν := by
  let a (w : Ω × Y) := A.indicator g (f w.1,w.2)
  let b (w : (Ω × Seeds Unit) × Y) := A'.indicator g' (out (f w.1.1,w.1.2),w.2)
  let U (x : Ω) := {s | out (f x,s) ∈ H}
  have mb : Measurable b := (mg'.indicator ma').comp
    ((ho.comp (hf.measurable.prodMap measurable_id)).prodMap measurable_id)
  have mu (x : Ω) : MeasurableSet (U x) := mh.preimage (ho.comp measurable_prodMk_left)
  have ha (w : Ω × Y) (hw : a w ≠ 0) : (f w.1,w.2) ∈ A :=
    by_contra fun hn => hw (Set.indicator_of_notMem hn g)
  have ht := law_transfer hf ho mt hdens hT
  have h₁ : (∫⁻ w, a w ∂P.prod ν) ≤
      2 * ∫⁻ w, b w ∂(P.prod (uniforms Unit)).prod ν := by
    apply law_compare mb U mu
    · exact hsuccess.mono fun w hw h => hw (ha w h)
    filter_upwards [hgood,ht] with w hw htw h₀ hs
    have h := ha (w.1.1,w.2) h₀
    obtain ⟨h',hle⟩ := hw h hs htw
    unfold a b
    rw [Set.indicator_of_mem h, Set.indicator_of_mem h']
    exact hle
  rw [← (hf.prod (MeasurePreserving.id ν)).lintegral_comp (mg.indicator ma),mul_assoc]
  exact h₁.trans (mul_le_mul_of_nonneg_left
    (law_density hf ho hdens _ (mg'.indicator ma')) bot_le)

end TetrominoDeposition.Shells.Count
