/-
Le Chen. The cost of changing all bonds in an integer interval. G03, Chapter 16.
-/
module

public import TetrominoDeposition.Gaussian.MixedTransferClosure.Offers

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter

namespace TetrominoDeposition.Gaussian.Transfer

open Graphical Cell

def jump (X Y : Profile ℝ) (i : ℤ) : ℝ :=
  |(X (i+1) - X i) - (Y (i+1) - Y i)|

/-- The 2m bonds have left ends −m,…,−1 and 0,…,m−1. -/
def variation (m : ℕ) (X Y : Profile ℝ) : ℝ :=
  ∑ j ∈ Finset.range m, (jump X Y j + jump X Y (-(j : ℤ)-1))

lemma variation_nonneg (m : ℕ) (X Y : Profile ℝ) : 0 ≤ variation m X Y :=
  Finset.sum_nonneg fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)

lemma variation_bound {m : ℕ} (X Y : Profile ℝ) {i : ℤ} (hi : i ∈ radius m) :
    |(X i - X 0) - (Y i - Y 0)| ≤ variation m X Y := by
  obtain ⟨hl, hr⟩ := Finset.mem_Icc.mp hi
  let g := fun i : ℤ => (X i - X 0) - (Y i - Y 0)
  have step (j : ℤ) : |g (j+1) - g j| = jump X Y j := by
    unfold g jump
    congr 1
    ring
  have telescope (n : ℕ) : |g n| ≤ variation n X Y ∧ |g (-(n : ℤ))| ≤ variation n X Y := by
    induction n with
    | zero => simp [variation, g]
    | succ n ih =>
      have h := abs_sub_abs_le_abs_sub (g (n+1)) (g n)
      rw [step] at h
      have h' := abs_sub_abs_le_abs_sub (g (-((n : ℤ)+1))) (g (-n))
      have hn := step (-(n : ℤ)-1)
      rw [show -(n : ℤ)-1+1 = -n by omega,
        abs_sub_comm (g (-(n : ℤ))) (g (-n-1))] at hn
      rw [show -((n : ℤ)+1) = -n-1 by omega, hn] at h'
      rw [show variation (n+1) X Y = variation n X Y +
        (jump X Y n + jump X Y (-(n : ℤ)-1)) by exact Finset.sum_range_succ _ n,
        Nat.cast_succ, show -((n : ℤ)+1) = -n-1 by omega]
      have h0 : 0 ≤ jump X Y n := abs_nonneg _
      have h1 : 0 ≤ jump X Y (-n-1) := abs_nonneg _
      exact ⟨by linarith only [ih.1, h, h1], by linarith only [ih.2, h', h0]⟩
  change |g i| ≤ _
  refine le_trans (b := variation i.natAbs X Y) ?_ ?_
  · rcases le_total 0 i with h|h
    · simpa only [show (i.natAbs : ℤ) = i by omega] using (telescope i.natAbs).1
    · simpa only [show -(i.natAbs : ℤ) = i by omega] using (telescope i.natAbs).2
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      fun _ _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → Profile ℝ}

/-- Each expected error is paid once per bond. No independence is needed. -/
lemma variation_cost (m : ℕ) {A : ℝ}
    (h : ∀ i, Integrable (fun ω => jump (X ω) (Y ω) i) P ∧
      (∫ ω, jump (X ω) (Y ω) i ∂P) ≤ A) :
    Integrable (fun ω => variation m (X ω) (Y ω)) P ∧
      (∫ ω, variation m (X ω) (Y ω) ∂P) ≤ m * (A + A) := by
  let f := fun (j : ℕ) (ω : Ω) => jump (X ω) (Y ω) j + jump (X ω) (Y ω) (-j-1)
  have hint (j : ℕ) (_ : j ∈ Finset.range m) : Integrable (f j) P :=
    (h _).1.add (h _).1
  refine ⟨integrable_finsetSum _ hint, (integral_finsetSum _ hint).trans_le ?_⟩
  calc
    _ ≤ ∑ _j ∈ Finset.range m, (A + A) := by
      refine Finset.sum_le_sum fun j _ => ?_
      dsimp only [f]
      rw [integral_add (h _).1 (h _).1]
      exact add_le_add (h _).2 (h _).2
    _ = _ := by simp [mul_add]

end TetrominoDeposition.Gaussian.Transfer
