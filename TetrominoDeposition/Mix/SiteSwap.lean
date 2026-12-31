/-
Le Chen. Units B3 and B4 of plan (c): the change of law at a fixed site, with a weight. The
clocks in one of finitely many boxes are drawn again. If at every point some box raises the
weight f to g with chance at least ε, then ε times the mean of f is at most the number of
boxes times the mean of g. Book, Chapter 19, L:mix-count, the first case.
-/
module

public import TetrominoDeposition.Mix.CutSwapLaw
public import TetrominoDeposition.Mix.BoxField

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Mix

open Graphical (Counts Time good)
open Ages (Diagram)
open Cell (ClockField clocksOf clocks_meas)

universe v
variable {S : Type v} [MeasurableSpace S] (X : Diagram S)

/-- The redrawn field reads as the replaced clocks and noise. -/
lemma swap_field_reads (Z : Set ℤ) {A B : Time} (h : A ≤ B) : ∀ᵐ p ∂(X.law.prod X.law),
    fieldE X (swapField X Z A B p) = swapCounts Z A B (eClocks X p.1) (eClocks X p.2) ∧
      fieldS X (swapField X Z A B p) = swapNoise Z A B (sNoise X p.1) (sNoise X p.2) := by
  filter_upwards [swap_reads X Z h, swap_real X Z h] with p hp hr
  have e : clocksOf (swapDiagram X Z h).N (swapDiagram X Z h).B p = swapField X Z A B p := hr.2
  have h1 := fieldE_clocks (X := swapDiagram X Z h) p
  have h2 := fieldS_clocks (X := swapDiagram X Z h) p
  rw [e] at h1 h2
  exact ⟨h1.trans hp.1,h2.trans hp.2⟩

/-- **The change of law at a fixed site.** One measurable function H of the old clocks, with mean at
most the number of boxes times the mean of g, is at least ε t at every point where some box raises
g to t with chance at least ε. -/
theorem site_swap {ι : Type*} (C : Finset ι) (Z : ι → Set ℤ) (A B : ι → Time)
    {g : ClockField → ℝ≥0∞} (hg : Measurable g) : ∃ H : S → ℝ≥0∞, Measurable H ∧
      ∫⁻ ω, H ω ∂X.law ≤ C.card * ∫⁻ ω, g (clocksOf X.N X.B ω) ∂X.law ∧
      ∀ ω, ∀ c ∈ C, A c ≤ B c → ∀ ε t : ℝ≥0∞,
        ε ≤ X.law {ω' | t ≤ g (swapField X (Z c) (A c) (B c) (ω,ω'))} → ε * t ≤ H ω := by
  classical
  let C' := C.filter fun c => A c ≤ B c
  let G : ι → S × S → ℝ≥0∞ := fun c p => g (swapField X (Z c) (A c) (B c) p)
  have mG : ∀ c, Measurable (G c) := fun c => hg.comp (swapField_meas X _ _ _)
  have mint : ∀ c, Measurable fun ω => ∫⁻ ω', G c (ω,ω') ∂X.law := fun c =>
    (mG c).lintegral_prod_right'
  have each : ∀ c ∈ C', ∫⁻ ω, ∫⁻ ω', G c (ω,ω') ∂X.law ∂X.law =
      ∫⁻ ω, g (clocksOf X.N X.B ω) ∂X.law := by
    intro c hc
    rw [← lintegral_prod _ (mG c).aemeasurable]
    change ∫⁻ p, g (swapField X (Z c) (A c) (B c) p) ∂(X.law.prod X.law) = _
    rw [← lintegral_map hg (swapField_meas X _ _ _), swapField_law X _ (Finset.mem_filter.1 hc).2,
      lintegral_map hg (clocks_meas X.clocks)]
  refine ⟨fun ω => ∑ c ∈ C', ∫⁻ ω', G c (ω,ω') ∂X.law,
    Finset.measurable_fun_sum _ fun c _ => mint c,?_,?_⟩
  · rw [lintegral_finsetSum _ fun c _ => mint c, Finset.sum_congr rfl each, Finset.sum_const,
      nsmul_eq_mul]
    exact mul_le_mul_left (Nat.cast_le.2 (Finset.card_filter_le _ _)) _
  · intro ω c hc h1 ε t h2
    calc ε * t ≤ X.law {ω' | t ≤ G c (ω,ω')} * t := mul_le_mul_left h2 _
      _ = t * X.law {ω' | t ≤ G c (ω,ω')} := mul_comm _ _
      _ ≤ ∫⁻ ω', G c (ω,ω') ∂X.law :=
        mul_meas_ge_le_lintegral ((mG c).comp measurable_prodMk_left) _
      _ ≤ _ := Finset.single_le_sum (f := fun c => ∫⁻ ω', G c (ω,ω') ∂X.law)
        (fun _ _ => zero_le) (Finset.mem_filter.2 ⟨hc,h1⟩)

/-- For an event E, which need not be measurable. -/
theorem event_swap {ι : Type*} (C : Finset ι) (Z : ι → Set ℤ) (A B : ι → Time) {ε : ℝ≥0∞}
    {E : Set S} {g : ClockField → ℝ≥0∞} (hg : Measurable g)
    (hE : ∀ᵐ ω ∂X.law, ω ∈ E → ∃ c ∈ C, A c ≤ B c ∧
      ε ≤ X.law {ω' | 1 ≤ g (swapField X (Z c) (A c) (B c) (ω,ω'))}) :
    ε * X.law E ≤ C.card * ∫⁻ ω, g (clocksOf X.N X.B ω) ∂X.law := by
  obtain ⟨H,mH,h1,h2⟩ := site_swap X C Z A B hg
  refine le_trans ?_ ((mul_meas_ge_le_lintegral mH ε).trans h1)
  refine mul_le_mul_right (measure_mono_ae ?_) _
  filter_upwards [hE] with ω hω h
  obtain ⟨c,hc,k1,k2⟩ := hω h
  have := h2 ω c hc k1 ε 1 k2
  rwa [mul_one] at this

end TetrominoDeposition.Mix
