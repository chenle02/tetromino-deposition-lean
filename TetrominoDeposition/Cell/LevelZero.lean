/-
Le Chen. Ranges on a regular partition of a maximizing path. Book, Chapter 14. Fixed positive
fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.WindowFrame

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {H : TailParameters}
  {n : Counts} {b : ℝ} {t u l s d : Time} {x y z : ℤ}
  {v : ℝ → ℝ} {a w h X p e E c D q r V g θ T ξ B C L R ν Z A U Y : ℝ}

variable {m : Marks} {i j : ℕ} {f : Finset ℝ} {X₀ K : ℝ}
  {sites gains : ℕ → ℤ} {rad err : ℕ → ℝ} {U₀ : ℕ → Set ℝ}

lemma level_zero (hc : MarkedClocks α P N M)
    (hf : RangeFrame H (velocity P N (marks ∘ M)) a b T R A r q s D h)
    (ha : RangeLaw P N M H (velocity P N (marks ∘ M)) a T q)
    (t : Time) (X : ℝ) :
    let v := velocity P N (marks ∘ M)
    P.real {ω | ∃ z : ℤ, (z:ℝ) ∈ Icc X (X+R^8*D) ∧
      (s:ℝ)*v b+200000*A*h < lineScore (N ω) (marks (M ω)) z (spanWindow t s) .output b} ≤
      R^(-(12000:ℝ))*r^(-q) := by
  intro v
  have hs := zero_lt_one.trans_le hf.duration
  have hh := (tp_pos hf.time _).trans_le hf.height
  have ho := hf.ord
  have h₁ := own_slope hf.convex hf.even hf.slope hs hh ho.period
  have h₂ := range_strips hc hf ha h₁ hf.duration le_rfl t X 1 le_rfl
  rw [pieceTolerance,div_self hs.ne',Real.one_rpow,mul_one,one_mul,one_pow,mul_one,mul_one] at h₂
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (h₂.trans
    (budget_scale ho.period r q (zero_lt_one.trans_le hf.level)))
  rintro ω ⟨z,hz,hz'⟩
  exact ⟨z,hz,lt_of_le_of_lt (add_le_add_right (by
    linarith only [mul_pos (zero_lt_one.trans_le ho.big) hh] :
      56*(A*h) ≤ 200000*A*h) _) hz'⟩

lemma grid_count (ht : 1 ≤ T) (hr : 1 ≤ R) (hs : T/R ≤ (s:ℝ))
    (hj : ((gridTime s j):ℝ) ≤ 2*T) : (j:ℝ) ≤ 2*R := by
  have h₁ := (div_le_iff₀ (zero_lt_one.trans_le hr)).mp hs
  simp only [gridTime,NNReal.coe_mul,NNReal.coe_natCast] at hj
  apply (mul_le_mul_iff_left₀ (zero_lt_one.trans_le ht)).mp
  linarith only [mul_le_mul_of_nonneg_right hj (zero_le_one.trans hr),
    mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α:=ℝ) j)]

end Chord

end TetrominoDeposition.Cell
