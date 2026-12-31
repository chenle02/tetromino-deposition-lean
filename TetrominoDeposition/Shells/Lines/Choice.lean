/-
Le Chen. The uniform choice of a collection from a finite list. When good samples have
probability at least 1/2 and each of them has a successful collection in the list, the
independent choice succeeds with probability at least 1/(2 card L). Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Lines.Actual

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Shells.Lines

variable {U β : Type*} [MeasurableSpace U] [MeasurableSpace β] [MeasurableSingletonClass β]

/-- The uniform law on a finite nonempty list. -/
def drawn (L : Finset β) : Measure β := (L.card:ℝ≥0∞)⁻¹ • ∑ J ∈ L, Measure.dirac J

omit [MeasurableSingletonClass β] in
theorem drawn_apply (L : Finset β) {E : Set β} (hE : MeasurableSet E) :
    drawn L E = (L.card:ℝ≥0∞)⁻¹*∑ J ∈ L, E.indicator 1 J := by
  simp [drawn,Measure.dirac_apply' _ hE]

omit [MeasurableSingletonClass β] in
theorem drawn_prob {L : Finset β} (hL : L.Nonempty) :
    IsProbabilityMeasure (drawn L) := by
  constructor
  rw [drawn_apply L MeasurableSet.univ]
  have h₀ : (L.card:ℝ≥0∞) ≠ 0 := by exact_mod_cast hL.card_pos.ne'
  simpa using ENNReal.inv_mul_cancel h₀ (ENNReal.natCast_ne_top _)

theorem drawn_mem {L : Finset β} : ∀ᵐ J ∂drawn L, J ∈ L := by
  have hm : MeasurableSet {J | J ∈ L}ᶜ := L.finite_toSet.measurableSet.compl
  rw [ae_iff]
  change drawn L {J | J ∈ L}ᶜ = 0
  rw [drawn_apply L hm,Finset.sum_eq_zero,mul_zero]
  intro J hJ
  simp [hJ]

omit [MeasurableSingletonClass β] in
theorem drawn_single {L : Finset β} {J : β} (hJ : J ∈ L) {E : Set β} (hE : MeasurableSet E)
    (h : J ∈ E) : (L.card:ℝ≥0∞)⁻¹ ≤ drawn L E := by
  rw [drawn_apply L hE]
  have : (1:ℝ≥0∞) ≤ ∑ J ∈ L, E.indicator 1 J := by
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) hJ)
    simp [h]
  exact (mul_one _).symm.le.trans (mul_le_mul_right this _)

omit [MeasurableSingletonClass β] in
/-- The success probability of the choice. -/
theorem choice_success {ρ : Measure U} [IsProbabilityMeasure ρ] {L : Finset β}
    (hL : L.Nonempty) {A : Set (U × β)} (hA : MeasurableSet A) {B : Set U}
    (hB : MeasurableSet B) {r : ℝ≥0∞} (hr : r ≤ ρ B) (h : ∀ x ∈ B, ∃ J ∈ L, (x,J) ∈ A) :
    r*(L.card:ℝ≥0∞)⁻¹ ≤ (ρ.prod (drawn L)) A := by
  have := drawn_prob hL
  rw [Measure.prod_apply hA]
  calc r*(L.card:ℝ≥0∞)⁻¹ ≤ (L.card:ℝ≥0∞)⁻¹*ρ B := by
        rw [mul_comm]; exact mul_le_mul_right hr _
    _ = ∫⁻ x, B.indicator (fun _ => (L.card:ℝ≥0∞)⁻¹) x ∂ρ := (lintegral_indicator_const hB _).symm
    _ ≤ ∫⁻ x, drawn L (Prod.mk x ⁻¹' A) ∂ρ := by
        refine lintegral_mono fun x => ?_
        by_cases hx : x ∈ B
        · obtain ⟨J,hJ,hm⟩ := h x hx
          rw [indicator_of_mem hx]
          exact drawn_single hJ (measurable_prodMk_left hA) hm
        · rw [indicator_of_notMem hx]
          exact zero_le

end TetrominoDeposition.Shells.Lines
