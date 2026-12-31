/-
Le Chen. P:sh-chord B2. The prescribed-list estimate at a positive fraction of successes.
Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.ChordEdge.JoiningTarget
public import TetrominoDeposition.Sh.ChordEdge.Boxes.Lists

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.ChordEdge.Joining

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark}
  {r T v M D C L c p σ ρ b ε η d δ A H u a : ℝ} {k : ℕ} {t : Time}

open Edge (signedBall row count listOf maxSum)

def lit (u : ℝ) : ℝ := if 0 < u then 1 else 0

lemma lit_mono : Monotone lit := by
  intro x y h
  unfold lit
  split_ifs <;> linarith

/-- A rate small enough to beat all choices of the successful rows and boxes. -/
def rare (c : ℕ) (a : ℝ) := a^2 / (4 * (2 * Real.exp 1 ^ 2 * (c + 1)))

lemma rare_pos (c : ℕ) (ha : 0 < a) : 0 < rare c a := by
  unfold rare
  positivity

/-- D. For ℓ successful rows the union bound is C(k,ℓ) 2^ℓ C(ck+ℓ,ℓ) p^ℓ. The last two factors
before p count only the restrictions to the successful rows. -/
lemma prescribed {Z : ℕ → ℤ → Ω → ℝ} (hi : iIndepFun (row Z) P)
    {c : ℕ} (ht : ∀ i j, P {ω | 0 < Z i j ω} ≤ ENNReal.ofReal (rare c a))
    (ha : 0 < a) (ha' : a ≤ 1) (hk : 1 ≤ k) :
    P {ω | a * k ≤ maxSum (fun i j ω => lit (Z i j ω)) k (c*k) ω} ≤
      ENNReal.ofReal (1/4) := by
  let l := ⌈a * k⌉₊
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hl : 0 < l := Nat.ceil_pos.mpr (by positivity)
  have hl' : l ≤ k := Nat.ceil_le.mpr (by nlinarith)
  have hlR : (0:ℝ) < l := by exact_mod_cast hl
  have hbound : a * k ≤ (l:ℝ) := Nat.le_ceil _
  refine (measure_mono ?_).trans ((Edge.union_bound hi ht k (c*k) l).trans ?_)
  · intro ω hw
    obtain ⟨s,hs,he⟩ := Finset.exists_mem_eq_sup' ⟨_,Edge.zero_mem_signedBall k (c*k)⟩
      (fun s => ∑ i ∈ Finset.range k, lit (Z i (listOf s i) ω))
    refine ⟨s,hs,Nat.ceil_le.mpr ?_⟩
    simp only [mem_ofPred_eq,maxSum,he] at hw
    simpa only [lit,Finset.sum_boole,count] using hw
  have hp := rare_pos c ha
  rw [← ENNReal.ofReal_pow hp.le,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul_of_nonneg_right (Edge.comb_bound (le_refl (c*k)) hl hl')
    (by positivity : 0 ≤ (rare c a)^l)).trans ?_
  rw [← mul_pow]
  refine le_trans (b:=(1/4:ℝ)^l) (pow_le_pow_left₀ (by positivity) ?_ _) ?_
  · unfold rare
    field_simp
    nlinarith [pow_le_pow_left₀ (mul_pos ha hk').le hbound 2]
  · simpa only [pow_one] using
      pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num) (show 1 ≤ l from hl)

end TetrominoDeposition.Sh.ChordEdge.Joining
