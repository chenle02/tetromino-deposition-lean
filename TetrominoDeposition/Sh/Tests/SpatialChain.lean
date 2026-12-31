/-
Le Chen. Telescope the square gradients. Adapted from Cell/CoverChain using the paid-path
switch.
-/
module

public import TetrominoDeposition.Sh.Tests.AgeOrder

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.AnchorTest

open Graphical
open Cell (Window initialWindow moveWindow)

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

open Cell Cell.SpatialTest

variable {n : Counts} {t : Time} {i : ℤ}

def line (n : Counts) (t l : Time) (a : ℝ) : Profile ℝ :=
  Sh.run 1 n full (t-l) (initialLine a) t

lemma bond_sum (n : Counts) (t l : Time) (u : ℝ) (i : ℤ) (k : ℕ) :
    ∑ m ∈ Finset.range k, bond n t l u (i+m) = line n t l u (i+k) - line n t l u i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    change _ + (line n t l u (i+k+1) - line n t l u (i+k)) = _
    push_cast
    rw [add_assoc]
    ring

/-- The increment is a score difference plus the slope. -/
lemma line_eq (t l : Time) (u : ℝ) (z : ℤ) :
    line n t l u z = straight n (t-l) t u z + u*z := by
  simp only [line,straight,sub_add_cancel]

/-- The run of full age from slope zero is the flat height. -/
lemma run_flat (hn : good n) (t : Time) (z : ℤ) :
    line n t t 0 z = free n t z := by
  have he := straight_eq hn (bot_le : (0 : Time) ≤ t) z 0
  simp only [straight,zero_mul,sub_zero] at he
  rw [line,tsub_self]
  exact he

/-- The chain from a late level down to the first, for the upper tail. -/
lemma chain_up {a : ℕ → Time} {σ : ℕ → ℝ}
    (h : ∀ j, bond n t (a (j+1)) (σ (j+1)) i ≤ bond n t (a j) (σ j) i) (J : ℕ) :
    bond n t (a J) (σ J) i ≤ bond n t (a 0) (σ 0) i := by
  induction J with
  | zero => exact le_rfl
  | succ J ih => exact (h J).trans ih

lemma chain_down {a : ℕ → Time} {σ : ℕ → ℝ}
    (h : ∀ j, bond n t (a j) (σ j) i ≤ bond n t (a (j+1)) (σ (j+1)) i) (J : ℕ) :
    bond n t (a 0) (σ 0) i ≤ bond n t (a J) (σ J) i := by
  induction J with
  | zero => exact le_rfl
  | succ J ih => exact ih.trans (h J)

/-- Book, Chapter 15. If every bond passes the comparisons at all levels and the two straight
scores at the first scale are within r of a common number, the flat height difference over k
bonds is at most u₀ k + 2r in absolute value. -/
theorem flat_difference (hn : good n) (t : Time) (i : ℤ) (k : ℕ)
    {a : ℕ → Time} {σ : ℕ → ℝ} (hσ : ∀ j, 0 ≤ σ j) {J : ℕ} (hJ : a J = t)
    (up : ∀ j, ∀ m < k, bond n t (a (j+1)) (σ (j+1)) (i+m) ≤ bond n t (a j) (σ j) (i+m))
    (dn : ∀ j, ∀ m < k, bond n t (a j) (-σ j) (i+m) ≤
      bond n t (a (j+1)) (-σ (j+1)) (i+m))
    {μ μ' r : ℝ}
    (s₁ : ∀ z ∈ ({i,i+k} : Finset ℤ),
      |straight n (t-a 0) t (σ 0) z - μ| ≤ r)
    (s₂ : ∀ z ∈ ({i,i+k} : Finset ℤ),
      |straight n (t-a 0) t (-σ 0) z - μ'| ≤ r) :
    |free n t (i+k) - free n t i| ≤
      σ 0 * k + 2*r := by
  have hi : i ∈ ({i,i+k} : Finset ℤ) := by simp
  have hk : i+k ∈ ({i,i+k} : Finset ℤ) := by simp
  rw [← run_flat hn, ← run_flat hn, ← bond_sum]
  have upper : ∑ m ∈ Finset.range k, bond n t t 0 (i+m) ≤
      line n t (a 0) (σ 0) (i+k) - line n t (a 0) (σ 0) i := by
    rw [← bond_sum]
    refine Finset.sum_le_sum fun m hm => ?_
    have h₁ := bond_mono hn t t (i+m) (hσ J)
    rw [← hJ] at h₁ ⊢
    rw [hJ] at h₁
    have h₂ := chain_up (i:=i+m) (fun j => up j m (Finset.mem_range.1 hm)) J
    rw [hJ] at h₂ ⊢
    exact h₁.trans h₂
  have lower : line n t (a 0) (-σ 0) (i+k) - line n t (a 0) (-σ 0) i ≤
      ∑ m ∈ Finset.range k, bond n t t 0 (i+m) := by
    rw [← bond_sum]
    refine Finset.sum_le_sum fun m hm => ?_
    have h₁ := bond_mono hn t t (i+m) (neg_nonpos.2 (hσ J))
    have h₂ := chain_down (σ:=fun j => -σ j) (i:=i+m)
      (fun j => dn j m (Finset.mem_range.1 hm)) J
    rw [hJ] at h₂
    exact h₂.trans h₁
  rw [line_eq, line_eq] at upper lower
  have a₁ := abs_le.1 (s₁ _ hi)
  have a₂ := abs_le.1 (s₁ _ hk)
  have a₃ := abs_le.1 (s₂ _ hi)
  have a₄ := abs_le.1 (s₂ _ hk)
  push_cast at upper lower
  rw [abs_le]
  constructor <;> nlinarith [hσ 0]

end TetrominoDeposition.Sh.AnchorTest
