/- Le Chen. Square V.3. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.AnchorCylinder.Pieces
public import TetrominoDeposition.Graphical.Depth

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Function
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.AnchorCylinder
open Graphical Shells Anchor Exchange Cuts Refill AnchorTestCount
open Shells.Variables (Scales)
universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {f : Ω → ℝ≥0∞} {Q : Box} {σ w τ : ℝ} {k : ℕ}

/-- The full-strip exit exception is paid only once. The other half
of the budget is shared among the two offers and k time pieces. -/
lemma split_budget (hk : 0 < k) (hτ : 0 < τ) (L : ℝ≥0∞) :
    ENNReal.ofReal (τ/2) * L +
      (∑ _x : Bool × Fin k, ENNReal.ofReal (τ/(4*k)) * L) = ENNReal.ofReal τ * L := by
  have h : (0:ℝ) < k := by exact_mod_cast hk
  have hp : 0 ≤ τ/(4*k) := by positivity
  rw [← Finset.sum_mul,← add_mul,← ENNReal.ofReal_sum_of_nonneg (fun _ _ => hp),
    ← ENNReal.ofReal_add (by positivity) (Finset.sum_nonneg fun _ _ => hp)]
  have he : τ/2 + (∑ _x : Bool × Fin k, τ/(4*k)) = τ := by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
      Fintype.card_bool,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
    field_simp
    ring
  rw [he]

omit [IsProbabilityMeasure P] in
lemma exception_bound (hk : 0 < k) (hτ : 0 < τ)
    {U : Set Ω} {E : Bool × Fin k → Set Ω}
    (hu : P U ≤ ENNReal.ofReal (τ/2)) (he : ∀ x, P (E x) ≤ ENNReal.ofReal (τ/(4*k))) :
    P (U ∪ ⋃ x, E x) ≤ ENNReal.ofReal τ := by
  refine (measure_union_le _ _).trans ((add_le_add hu
    ((measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun x _ => he x))).trans ?_)
  exact le_of_eq (by simpa only [mul_one] using split_budget hk hτ 1)

/-- Apply the lower redraw test to success. Only the section at a
fixed exterior needs a measurable set of fresh samples. This also
works for an exterior weight of infinite integral. -/
lemma redraw_bound (hτ : 0 < τ) (hN : Clocks P N) (hR : Redraw P N)
    {F : Set Counts} (hF : MeasurableSet F)
    (hs : ∀ᵐ ω ∂P, ∃ H : Set Ω, MeasurableSet H ∧ P H ≤ ENNReal.ofReal τ ∧
      ∀ y ∉ H, ∃ m ∈ Fᶜ, Q.Filled (N ω) (N y) m)
    (hf : Measurable f) (ho : Off N (region Q) f) :
    (∫⁻ ω, f ω * hit N F ω ∂P) ≤ ENNReal.ofReal τ * ∫⁻ ω, f ω ∂P := by
  by_cases ht : (∫⁻ ω, f ω ∂P) = ⊤
  · rw [ht,ENNReal.mul_top (ENNReal.ofReal_pos.mpr hτ).ne']
    exact le_top
  obtain ⟨k,_,_,hi,hl⟩ := hR Q _ hF.compl
  have ha : (∫⁻ ω, f ω * hit N F ω ∂P) + (∫⁻ ω, f ω * hit N Fᶜ ω ∂P) =
      ∫⁻ ω, f ω ∂P := by
    have hm : Measurable (hit N F) := (measurable_const.indicator hF).comp hN.1
    rw [← lintegral_add_left (show Measurable (fun ω => f ω * hit N F ω) from hf.mul hm)]
    refine lintegral_congr fun ω => ?_
    by_cases h : N ω ∈ F <;> simp [hit,h]
  have hc : (∫⁻ ω, f ω * hit N Fᶜ ω ∂P) ≠ ⊤ := by
    intro h
    rw [h,add_top] at ha
    exact ht ha.symm
  apply ENNReal.le_of_add_le_add_right hc
  rw [ha,← hi f hf ho,← lintegral_const_mul _ hf,
    ← lintegral_add_left (show Measurable (fun ω => ENNReal.ofReal τ * f ω) from measurable_const.mul hf)]
  apply lintegral_mono_ae
  filter_upwards [hs,hl] with ω hω hlow
  obtain ⟨H,hH,he,hh⟩ := hω
  have hu : 1 ≤ ENNReal.ofReal τ + k ω := by
    rw [← measure_univ (μ := P),← measure_add_measure_compl hH]
    exact add_le_add he (hlow _ hH.compl hh)
  simpa only [mul_add,mul_one,mul_comm (f ω) (ENNReal.ofReal τ)] using mul_le_mul_right hu (f ω)

end TetrominoDeposition.Sh.AnchorCylinder
