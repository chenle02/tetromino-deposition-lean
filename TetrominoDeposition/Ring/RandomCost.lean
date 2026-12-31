/-
Le Chen. Mean cost of replacing an independent Poisson count by its mean. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.IndexCost
public import TetrominoDeposition.Ring.PoissonMoments
public import TetrominoDeposition.Ring.StepDistance
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter

namespace TetrominoDeposition.Ring

variable {S : Type*} [MeasurableSpace S] {P : Measure S}

lemma monotone_abs_mean (Y : ℕ → S → ℝ) (hi : ∀ k, Integrable (Y k) P)
    (hy : ∀ᵐ ω ∂P, Monotone (fun k => Y k ω)) (a b : ℕ) :
    (∫ ω, |Y a ω - Y b ω| ∂P) = |(∫ ω, Y a ω ∂P) - (∫ ω, Y b ω ∂P)| := by
  rw [← integral_sub (hi a) (hi b)]
  rcases le_total b a with h | h
  · have hh : ∀ᵐ ω ∂P, 0 ≤ Y a ω - Y b ω :=
      hy.mono fun _ hω => sub_nonneg.mpr (hω h)
    rw [abs_of_nonneg (integral_nonneg_of_ae (f := fun ω => Y a ω - Y b ω) hh)]
    exact integral_congr_ae (hh.mono fun _ hw => abs_of_nonneg hw)
  · have hh : ∀ᵐ ω ∂P, Y a ω - Y b ω ≤ 0 :=
      hy.mono fun _ hω => sub_nonpos.mpr (hω h)
    rw [abs_of_nonpos (integral_nonpos_of_ae (f := fun ω => Y a ω - Y b ω) hh), ← integral_neg]
    exact integral_congr_ae (hh.mono fun _ hw => abs_of_nonpos hw)

variable [IsProbabilityMeasure P]

lemma poisson_deviation {n : ℕ} {N : S → ℕ} (hm : Measurable N)
    (hn : HasLaw N (poissonMeasure n) P) :
    Integrable (fun ω => |(n : ℝ) - N ω|) P ∧
      (∫ ω, |(n : ℝ) - N ω| ∂P) ≤ Real.sqrt n := by
  let D (ω : S) := |(n : ℝ) - N ω|
  have hN := poisson_memLp hm hn
  have hD : MemLp D 2 P := by
    simpa only [D, Pi.sub_apply, Real.norm_eq_abs] using
      ((memLp_const (n : ℝ)).sub hN).norm
  have h2 : (∫ ω, D ω ^ 2 ∂P) = (n : ℝ) := by
    have hvar := poisson_variance hm hn
    rw [variance_eq_integral hN.aemeasurable, poisson_mean hm hn, NNReal.coe_natCast] at hvar
    refine (integral_congr_ae ?_).trans hvar
    filter_upwards with ω
    change |(n : ℝ) - N ω| ^ 2 = ((N ω : ℝ) - n) ^ 2
    rw [abs_sub_comm, sq_abs]
  have hpos := variance_nonneg D P
  rw [variance_eq_sub hD] at hpos
  change 0 ≤ (∫ ω, D ω ^ 2 ∂P) - (∫ ω, D ω ∂P) ^ 2 at hpos
  rw [h2] at hpos
  exact ⟨hD.integrable one_le_two, Real.le_sqrt_of_sq_le (sub_nonneg.mp hpos)⟩

lemma random_cost {L : ℕ} [NeZero L] {C : ℝ} (hC : 0 < C) (Y : ℕ → S → ℝ)
    (hi : ∀ k, Integrable (Y k) P) (hy : ∀ᵐ ω ∂P, Monotone (fun k => Y k ω))
    (hs : ∀ j, 1 / (L : ℝ) ≤ (∫ ω, Y (j+1) ω ∂P) - (∫ ω, Y j ω ∂P) ∧
      (∫ ω, Y (j+1) ω ∂P) - (∫ ω, Y j ω ∂P) ≤ C / (L : ℝ))
    (j n : ℕ) (N : S → ℕ) (hm : Measurable N) (hn : HasLaw N (poissonMeasure n) P)
    (ind : ∀ k, IndepFun N (fun ω => |Y (j+n) ω - Y (j+k) ω|) P) :
    let E := fun ω => |Y (j+n) ω - Y (j+N ω) ω|
    Integrable E P ∧ (∫ ω, E ω ∂P) ≤ C * Real.sqrt (((n : ℝ) / L) / L) := by
  intro E
  let W (k : ℕ) (ω : S) := |Y (j+n) ω - Y (j+k) ω|
  let M (k : ℕ) := C / (L : ℝ) * |(n : ℝ) - k|
  have hW (k : ℕ) : Integrable (W k) P := ((hi (j+n)).sub (hi (j+k))).abs
  have hb (k : ℕ) : (∫ ω, W k ω ∂P) ≤ M k := by
    unfold W M
    rw [monotone_abs_mean Y hi hy]
    simpa only [Nat.cast_add, add_sub_add_left_eq_sub] using
      (step_dist (L := L) (C := C) (f := fun i => ∫ ω, Y i ω ∂P) hs (j+n) (j+k)).2
  obtain ⟨hN, hdev⟩ := poisson_deviation (n := n) hm hn
  have hM : Integrable (M ∘ N) P := hN.const_mul (C / (L : ℝ))
  obtain ⟨hE, hbound⟩ := independent_index_cost W M hW (fun _ _ => abs_nonneg _) hm ind hb hM
  refine ⟨hE, hbound.trans ?_⟩
  unfold M
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hdev (div_nonneg hC.le (Nat.cast_nonneg L))).trans_eq ?_
  rw [div_div, Real.sqrt_div (Nat.cast_nonneg n), Real.sqrt_mul_self (Nat.cast_nonneg L)]
  ring

end TetrominoDeposition.Ring
