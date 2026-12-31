/-
Le Chen. Retaining the central strips with a fixed exterior. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripTruncationPair

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace StripTruncation

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {α : unitInterval}
  {X : Film → Film → Film} {w G U : Film → ℝ} {D : ℤ → Film → ℝ}
  {A V : Catalogue → ℝ} {B : ℝ} {W : ℕ}

lemma slice (hc : MarkedClocks α ρ frames flags)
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
  have hr := retainedStrips.{0}.1 α Film ρ frames flags hc
  have he : (fun g => (frames g, marks (flags g))) = tape := record_tape
  dsimp only at hr
  rw [he] at hr
  obtain ⟨_,_,_,_,_,bound⟩ := hr W K B V A hW hB hv hb hz hm hg
  have hp (i : ℤ) := read_pair ht hm (stripDiff_meas μ W hv i) f eg ew (ed i)
  rw [read_pair ht hm hv f eg ew ev, read_change ht hm _ f eg,
    read_square ht hv f ev]
  simp_rw [hp]
  rw [← Finset.mul_sum, ← mul_sub, abs_mul, abs_of_nonneg hw.1]
  exact (pow_le_pow_left₀ (mul_nonneg hw.1 (abs_nonneg _))
    (mul_le_of_le_one_left (abs_nonneg _) hw.2) 2).trans bound

end StripTruncation

end TetrominoDeposition.Cell
