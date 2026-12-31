/-
Le Chen. The list of comparisons for the local cover, without probability: raising the slope,
telescoping the bonds, and the chain down to the first scale. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.LocalTests
public import TetrominoDeposition.Cell.CompareFlow

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Cell

open Graphical

namespace SpatialTest

variable {n : Counts} {b : Bits} {t l : Time} {i : ℤ} {u u' : ℝ}

/-- Increasing the starting slope increases the gradients. -/
lemma slope_mono (hn : good n) (b : Bits) (t l : Time) (h : u ≤ u') (i : ℤ) :
    slopeAt n b t l u i ≤ slopeAt n b t l u' i := by
  have hm : Monotone (initialLine u' - initialLine u) := by
    intro x y hxy
    simp only [Pi.sub_apply, initialLine]
    have : (x:ℝ) ≤ y := by exact_mod_cast hxy
    nlinarith
  have g := flow_order hn hm (marks b) (tsub_le_self : t-l ≤ t) (show i ≤ i+1 by omega)
  simp only [Pi.sub_apply] at g
  simp only [slopeAt, run]
  linarith

/-- The bonds between i and i+k add up. -/
lemma slope_sum (n : Counts) (b : Bits) (t l : Time) (u : ℝ) (i : ℤ) (k : ℕ) :
    ∑ m ∈ Finset.range k, slopeAt n b t l u (i+m) = run n b t l u (i+k) - run n b t l u i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, slopeAt]
    push_cast
    rw [add_assoc]
    ring

/-- The increment is a score difference plus the slope. -/
lemma run_eq (hn : good n) (b : Bits) (t l : Time) (u : ℝ) (z : ℤ) :
    run n b t l u z = lineScore n (marks b) z ⟨(t-l,t),tsub_le_self⟩ .output u + u*z := by
  have := run_score hn (marks b) (tsub_le_self : t-l ≤ t) z u
  simp only [run]
  linarith

/-- The run of full age from slope zero is the flat height. -/
lemma run_flat (hn : good n) (b : Bits) (t : Time) (z : ℤ) :
    run n b t t 0 z = IncrementSupply.rest n (marks b) t z := by
  have h := affine_height hn (marks b) t z 0
  rw [zero_mul, sub_zero] at h
  rw [run, tsub_self]
  exact h

/-- The chain from a late level down to the first, for the upper tail. -/
lemma chain_up {a : ℕ → Time} {σ : ℕ → ℝ}
    (h : ∀ j, slopeAt n b t (a (j+1)) (σ (j+1)) i ≤ slopeAt n b t (a j) (σ j) i) (J : ℕ) :
    slopeAt n b t (a J) (σ J) i ≤ slopeAt n b t (a 0) (σ 0) i := by
  induction J with
  | zero => exact le_rfl
  | succ J ih => exact (h J).trans ih

lemma chain_down {a : ℕ → Time} {σ : ℕ → ℝ}
    (h : ∀ j, slopeAt n b t (a j) (σ j) i ≤ slopeAt n b t (a (j+1)) (σ (j+1)) i) (J : ℕ) :
    slopeAt n b t (a 0) (σ 0) i ≤ slopeAt n b t (a J) (σ J) i := by
  induction J with
  | zero => exact le_rfl
  | succ J ih => exact ih.trans (h J)

/-- Book, Chapter 15. If every bond passes the comparisons at all levels and the two straight
scores at the first scale are within r of a common number, the flat height difference over k
bonds is at most u₀ k + 2r in absolute value. -/
theorem flat_difference (hn : good n) (b : Bits) (t : Time) (i : ℤ) (k : ℕ)
    {a : ℕ → Time} {σ : ℕ → ℝ} (hσ : ∀ j, 0 ≤ σ j) {J : ℕ} (hJ : a J = t)
    (up : ∀ j, ∀ m < k, slopeAt n b t (a (j+1)) (σ (j+1)) (i+m) ≤ slopeAt n b t (a j) (σ j) (i+m))
    (dn : ∀ j, ∀ m < k, slopeAt n b t (a j) (-σ j) (i+m) ≤
      slopeAt n b t (a (j+1)) (-σ (j+1)) (i+m))
    {μ μ' r : ℝ}
    (s₁ : ∀ z ∈ ({i,i+k} : Finset ℤ),
      |lineScore n (marks b) z ⟨(t-a 0,t),tsub_le_self⟩ .output (σ 0) - μ| ≤ r)
    (s₂ : ∀ z ∈ ({i,i+k} : Finset ℤ),
      |lineScore n (marks b) z ⟨(t-a 0,t),tsub_le_self⟩ .output (-σ 0) - μ'| ≤ r) :
    |IncrementSupply.rest n (marks b) t (i+k) - IncrementSupply.rest n (marks b) t i| ≤
      σ 0 * k + 2*r := by
  have hi : i ∈ ({i,i+k} : Finset ℤ) := by simp
  have hk : i+k ∈ ({i,i+k} : Finset ℤ) := by simp
  rw [← run_flat hn, ← run_flat hn, ← slope_sum]
  have upper : ∑ m ∈ Finset.range k, slopeAt n b t t 0 (i+m) ≤
      run n b t (a 0) (σ 0) (i+k) - run n b t (a 0) (σ 0) i := by
    rw [← slope_sum]
    refine Finset.sum_le_sum fun m hm => ?_
    have h₁ := slope_mono hn b t t (hσ J) (i+m)
    rw [← hJ] at h₁ ⊢
    rw [hJ] at h₁
    have h₂ := chain_up (i:=i+m) (fun j => up j m (Finset.mem_range.1 hm)) J
    rw [hJ] at h₂ ⊢
    exact h₁.trans h₂
  have lower : run n b t (a 0) (-σ 0) (i+k) - run n b t (a 0) (-σ 0) i ≤
      ∑ m ∈ Finset.range k, slopeAt n b t t 0 (i+m) := by
    rw [← slope_sum]
    refine Finset.sum_le_sum fun m hm => ?_
    have h₁ := slope_mono hn b t t (neg_nonpos.2 (hσ J)) (i+m)
    have h₂ := chain_down (σ:=fun j => -σ j) (i:=i+m)
      (fun j => dn j m (Finset.mem_range.1 hm)) J
    rw [hJ] at h₂
    exact h₂.trans h₁
  rw [run_eq hn, run_eq hn] at upper lower
  have a₁ := abs_le.1 (s₁ _ hi)
  have a₂ := abs_le.1 (s₁ _ hk)
  have a₃ := abs_le.1 (s₂ _ hi)
  have a₄ := abs_le.1 (s₂ _ hk)
  push_cast at upper lower
  rw [abs_le]
  constructor <;> nlinarith [hσ 0]

end SpatialTest

end TetrominoDeposition.Cell
