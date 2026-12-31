/-
Le Chen. P:sh-chord A4c. Cancel all exterior covariance before integrating. Book, Chapters 14
and 20. Adapted from Cell/RetainedStripsClosure and StripTruncationSection.
-/
module

public import TetrominoDeposition.Sh.Chord.MedianIteration.Division.Energy
public import TetrominoDeposition.Cell.RetainedChange
public import TetrominoDeposition.Cell.VisibleDiff

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Link

open Graphical Cell
open Cell.Chord (wholeRow retainedRows stripDiff shifts takeRows pairing select_mp throughStrip
  through_mono rowBand retained_tel row_mem band_meas residual_bound band_energy retained_sum
  retained_change retained_subset retained_left retained_zero retained_cost stripDiff_meas)

namespace Marked

variable {μ : Measure Mark} {ρ : Measure Film} [IsProbabilityMeasure ρ]

namespace Truncation

lemma restricted (μ : Measure Catalogue) [IsProbabilityMeasure μ]
    (hi : iIndepFun wholeRow μ) :
    ∀ (W K : ℕ) (B : ℝ) (V G : Counts × Marks → ℝ),
      0 < W → 0 ≤ B → Measurable V → (∀ᵐ x ∂μ, |V x| ≤ 2*B) →
      (∫ x, V x ∂μ) = 0 → Measurable G → MemLp G 2 μ →
      let S := retainedRows W K
      let D := stripDiff μ W V
      let H := fun x => V x - ∑ i ∈ shifts K, D i x
      let G' := fun p : (Counts × Marks) × (Counts × Marks) =>
        G (takeRows S p.1 p.2)
      let Δ := G ∘ Prod.fst - G'
      let e := pairing μ G V - ∑ i ∈ shifts K, pairing μ G (D i)
      MemLp Δ 2 (μ.prod μ) ∧ MemLp H 2 μ ∧
      (∀ i ∉ shifts K, pairing (μ.prod μ) G' (D i ∘ Prod.fst) = 0) ∧
      (∫ x, H x ^ 2 ∂μ) ≤ (∫ x, V x ^ 2 ∂μ) ∧
      e = pairing (μ.prod μ) Δ (H ∘ Prod.fst) ∧
      |e|^2 ≤ (∫ p, Δ p ^ 2 ∂μ.prod μ) * (∫ x, V x ^ 2 ∂μ) := by
  intro W K B V G _hw _hb hv hb hz _hg hg S D H G' Δ e
  have hf : MeasurePreserving Prod.fst (μ.prod μ) μ := measurePreserving_fst
  have hΔ : MemLp Δ 2 (μ.prod μ) :=
    (hg.comp_measurePreserving hf).sub (hg.comp_measurePreserving (select_mp hi S))
  let A := throughStrip W K
  let C := throughStrip W (-(K:ℤ)-1)
  have hca : C ⊆ A := through_mono W (by omega)
  have ht : H = V - rowBand μ A C V := by
    rw [show rowBand μ A C V = _ from (retained_tel μ V W K).symm]
    rfl
  have hu : MemLp H 2 μ := by
    rw [ht]
    exact row_mem (hv.sub (band_meas μ A C hv)) (residual_bound hi A C hb)
  have hr : (∫ x, H x^2 ∂μ) ≤ ∫ x, V x^2 ∂μ := by
    rw [ht]
    exact band_energy hi hca hv hb
  have he : e = pairing (μ.prod μ) Δ (H ∘ Prod.fst) := by
    unfold e D
    rw [ht,retained_sum hi W K hv hb hg]
    exact retained_change hi (retained_subset W K) (retained_left W K) hv hb hz hg
  refine ⟨hΔ,hu,fun _ ho => retained_zero hi hg hv hb W ho,hr,he,?_⟩
  rw [he]
  exact retained_cost hΔ hu hr

variable {X : Film → Film → Film} {w G U : Film → ℝ} {D : ℤ → Film → ℝ}
  {A V : Catalogue → ℝ} {B : ℝ} {W : ℕ}

lemma slice (hc : Inputs μ ρ frames flags)
    (hW : 0 < W) (hB : 0 ≤ B) (K : ℕ) (f : Film)
    (hm : Measurable A) (hg : MemLp A 2 (ρ.map tape))
    (hv : Measurable V) (hb : ∀ᵐ x ∂ρ.map tape, |V x| ≤ 2*B)
    (hz : (∫ x, V x ∂ρ.map tape) = 0)
    (hw : 0 ≤ w f ∧ w f ≤ 1) (ew : ∀ᵐ g ∂ρ, w (X f g) = w f)
    (eg : ∀ g, G (X f g) = A (tape g))
    (ev : ∀ g, U (X f g) = V (tape g))
    (ed : ∀ i g, D i (X f g) = stripDiff (ρ.map tape) W V i (tape g)) :
    |fresh ρ X (term G w U) f -
      ∑ i ∈ shifts K, fresh ρ X (term G w (D i)) f|^2 ≤
        (∫ p, change X (retainedRows W K) G (f,p) ^ 2 ∂ρ.prod ρ) *
          fresh ρ X (fun g => U g ^ 2) f := by
  let μ := ρ.map tape
  have ht : MeasurePreserving tape ρ μ := ⟨tape_meas,rfl⟩
  have hμ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff tape_meas.aemeasurable).mpr inferInstance
  have hr := restricted μ (film_rows_indep hc)
  obtain ⟨_,_,_,_,_,bound⟩ := hr W K B V A hW hB hv hb hz hm hg
  have hp (i : ℤ) := read_pair ht hm (stripDiff_meas μ W hv i) f eg ew (ed i)
  rw [read_pair ht hm hv f eg ew ev, read_change ht hm _ f eg,
    read_square ht hv f ev]
  simp_rw [hp]
  rw [← Finset.mul_sum, ← mul_sub, abs_mul, abs_of_nonneg hw.1]
  exact (pow_le_pow_left₀ (mul_nonneg hw.1 (abs_nonneg _))
    (mul_le_of_le_one_left (abs_nonneg _) hw.2) 2).trans bound

end Truncation

end Marked

end TetrominoDeposition.Sh.Link
