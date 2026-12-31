/-
Le Chen. T:goe-flat, step 6: the candidate field, up to the composition. The one
subsequence, the limit on all boxes and every property of the field except the composition are
proved here; the composition is the hypothesis of the last theorem. Book, L:goe-compact,
Chapter 18.
-/
module

public import TetrominoDeposition.Goe.CandidateTarget
import TetrominoDeposition.Goe.CandidateExtract
import TetrominoDeposition.Goe.CandidateSymmetry
import TetrominoDeposition.Goe.CandidateSlabs
import TetrominoDeposition.Goe.CandidateStrip
import TetrominoDeposition.Goe.CompactClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Goe

/-- 1 ≤ h_n ≤ 2 for every n > 0. -/
lemma dyadicTime_mem {n : ℝ} (hn : 0 < n) : dyadicTime n ∈ Icc (1 : ℝ) 2 := by
  have e : (2 : ℝ) ^ Real.logb 2 n = n := Real.rpow_logb two_pos (by norm_num) hn
  have a : n ≤ (2 : ℝ) ^ ⌈Real.logb 2 n⌉ := by
    rw [← Real.rpow_intCast]
    nth_rw 1 [← e]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (Int.le_ceil _)
  have b : (2 : ℝ) ^ ⌈Real.logb 2 n⌉ ≤ 2 * n := by
    rw [← Real.rpow_intCast]
    nth_rw 2 [← e]
    calc (2 : ℝ) ^ ((⌈Real.logb 2 n⌉ : ℤ) : ℝ) ≤ 2 ^ (1 + Real.logb 2 n) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two
            (by linarith [Int.ceil_lt_add_one (Real.logb 2 n)])
      _ = 2 * 2 ^ Real.logb 2 n := by rw [Real.rpow_add two_pos, Real.rpow_one]
  exact ⟨(one_le_div hn).2 a, (div_le_iff₀ hn).2 b⟩

variable {T Ω : Type} [MeasurableSpace T] [MeasurableSpace Ω] {μ : Measure T}
  [IsProbabilityMeasure μ] {α : unitInterval} {N : T → ℤ → ℝ≥0 → ℕ} {A : T → ℤ × ℕ → Bool}
  {v : ℝ → ℝ} {n : ℕ → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] {K : Ω → Field}

/-- A limit of the rewards has every property of a candidate field, once it composes. -/
theorem candidate_field (hα : 0 < (α : ℝ)) (hv : Mix.PhysicalSpeed.{0} α v)
    (hm : MarkedClocks α μ N A) (hn : ∀ m, 0 < n m) (hl : Tendsto n atTop atTop)
    (mK : Measurable K) (off : ∀ ω s x t y, t ≤ s → K ω s x t y = 0)
    (cont : ∀ ω, ContinuousOn (fun p : (ℝ × ℝ) × ℝ × ℝ => K ω p.1.1 p.1.2 p.2.1 p.2.2)
      {p | p.1.1 < p.2.1})
    (H : LatticeLimit μ N A (v 0) n P K)
    (comp : ∀ s r t : ℝ, s < r → r < t → ∀ᵐ ω ∂P, ∀ x y : ℝ,
      IsGreatest (range fun w => K ω s x r w + K ω r w t y) (K ω s x t y)) :
    CandidateField P K where
  measurable := mK
  off := off
  continuous := cont
  translation := field_translation hα hm hl H mK off
  reflection := field_reflection hα hm hl H mK off
  slabs := field_slabs hα hm hn hl H mK off
  composition := comp
  strip := (field_strips hα hv hm hl H cont).1
  strip_input := (field_strips hα hv hm hl H cont).2

/-- **The target from the composition.** The hypothesis is the composition of every limit
field, and nothing else. -/
theorem candidate_of_composition
    (comp : ∀ α : unitInterval, 0 < (α : ℝ) → ∀ v : ℝ → ℝ, Mix.PhysicalSpeed.{0} α v →
      ∀ (T : Type) [MeasurableSpace T] (μ : Measure T) [IsProbabilityMeasure μ]
        (N : T → ℤ → ℝ≥0 → ℕ) (A : T → ℤ × ℕ → Bool), MarkedClocks α μ N A →
      ∀ n : ℕ → ℝ, (∀ m, 0 < n m) → Tendsto n atTop atTop →
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (K : Ω → Field),
        Measurable K → (∀ ω s x t y, t ≤ s → K ω s x t y = 0) → (∀ ω, ContinuousOn
          (fun p : (ℝ × ℝ) × ℝ × ℝ => K ω p.1.1 p.1.2 p.2.1 p.2.2) {p | p.1.1 < p.2.1}) →
        LatticeLimit μ N A (v 0) n P K →
        ∀ s r t : ℝ, s < r → r < t → ∀ᵐ ω ∂P, ∀ x y : ℝ,
          IsGreatest (range fun w => K ω s x r w + K ω r w t y) (K ω s x t y)) :
    CandidateTarget := by
  intro α hα v hv T _ μ _ N A hm n hn hl
  obtain ⟨h, hh, φ, hφ, lim⟩ := isCompact_Icc.tendsto_subseq fun m => dyadicTime_mem (hn m)
  obtain ⟨ψ, hψ, Ω, _, P, _, K, mK, off, cont, H⟩ :=
    limit_exists (compactTarget.{0} α hα v hv T μ N A hm) (fun m => hn (φ m))
      (hl.comp hφ.tendsto_atTop)
  have hl' : Tendsto (n ∘ (φ ∘ ψ)) atTop atTop := hl.comp (hφ.comp hψ).tendsto_atTop
  exact ⟨φ ∘ ψ, hφ.comp hψ, ⟨h, hh, lim.comp hψ.tendsto_atTop⟩, Ω, _, P, _, K,
    candidate_field hα hv hm (fun m => hn _) hl' mK off cont H
      (comp α hα v hv T μ N A hm _ (fun m => hn _) hl' Ω P K mK off cont H), H⟩

end TetrominoDeposition.Goe
