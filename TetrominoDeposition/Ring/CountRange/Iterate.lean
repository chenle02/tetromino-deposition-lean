/-
Le Chen. The block recursion indexed by the count. Book, Chapter 17.
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Ring.CountRange

/-- The count version of `contract_iterate`: a bound on the first m+1
counts and a contraction over each block of m launches give a bound for
every count. The constant is chosen before the scale and the space. -/
lemma count_iterate.{u} {q M H : ℝ} (hq : 1 ≤ q) (hM : 0 < M) (hH : 0 < H) :
    ∃ K : ℝ, 0 < K ∧ ∀ A : ℝ, 0 < A → ∀ m : ℕ, 0 < m →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (X : ℕ → Ω → ℝ),
      let e := ENNReal.ofReal q
      (∀ r : ℕ, r ≤ m → MemLp (X r) e P ∧ lpNorm (X r) e P ≤ M*A) →
      (∀ j : ℕ, MemLp (X j) e P → MemLp (X (j+m)) e P ∧ lpNorm (X (j+m)) e P ≤
          (1/4 : ℝ) ^ (1/q) * lpNorm (X j) e P + 2*H*A + M*A) →
      ∀ j : ℕ, MemLp (X j) e P ∧ lpNorm (X j) e P ≤ K*A := by
  let c := (1/4 : ℝ) ^ (1/q)
  have hc : 0 ≤ c := Real.rpow_nonneg (by norm_num) _
  have hc' : c < 1 := Real.rpow_lt_one (by norm_num) (by norm_num)
    (one_div_pos.mpr (zero_lt_one.trans_le hq))
  let K := (2*H + M) / (1-c)
  have hK : 0 < K := div_pos (add_pos (mul_pos two_pos hH) hM) (sub_pos.mpr hc')
  have hsum : c*K + 2*H + M = K := by
    have eq : K * (1-c) = 2*H + M := div_mul_cancel₀ _ (sub_pos.mpr hc').ne'
    linarith only [eq]
  have hMK : M ≤ K := by linarith only [hsum, hH, mul_nonneg hc hK.le]
  refine ⟨K, hK, ?_⟩
  intro A hA m hm Ω _ P X e hbase hstep j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    by_cases hj : j ≤ m
    · obtain ⟨h1, h2⟩ := hbase j hj
      exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_right hMK hA.le)⟩
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + m := ⟨j - m, by omega⟩
      obtain ⟨hm1, hl⟩ := ih i (by omega)
      obtain ⟨hm', hl'⟩ := hstep i hm1
      refine ⟨hm', hl'.trans ?_⟩
      calc
        c * lpNorm (X i) e P + 2*H*A + M*A ≤ c * (K*A) + 2*H*A + M*A :=
          add_le_add (add_le_add (mul_le_mul_of_nonneg_left hl hc) le_rfl) le_rfl
        _ = (c*K + 2*H + M)*A := by ring
        _ = K*A := by rw [hsum]

end TetrominoDeposition.Ring.CountRange
