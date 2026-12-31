/-
Le Chen. Resampling and translating clocks on a deterministic interval. Book, Chapter 14.
Fixed positive fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.UniformBill

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure S} [IsProbabilityMeasure Q]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {H : TailParameters}
  {t s u d l T : Time} {x y z k : ℤ} {i j : ℕ}
  {v : ℝ → ℝ} {a w h X p e E c D q r V θ ξ B C L R ν Z A U Y : ℝ}

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {f g z₀ : Film}

lemma clock_powers (ht : 1 ≤ X) (hr : 1 ≤ R) (hu : R ≤ X^((1:ℝ)/2000))
    (hl : X/R ≤ L) : tp X 890 ≤ L ∧ R^4 ≤ tp X 5 := by
  have hx := zero_lt_one.trans_le ht
  have hp := zero_lt_one.trans_le hr
  have h₄ : R^4 ≤ tp X 5 := by
    refine (pow_le_pow_left₀ hp.le hu 4).trans ?_
    rw [← Real.rpow_mul_natCast hx.le,tp]
    exact Real.rpow_le_rpow_of_exponent_le ht (by norm_num)
  have h₁ : R ≤ tp X 5 := (show R ≤ R^4 by simpa only [pow_one] using pow_le_pow_right₀ hr (by decide : (1:ℕ) ≤ 4)).trans h₄
  refine ⟨le_trans ((le_div_iff₀ hp).mpr ?_) hl,h₄⟩
  refine (mul_le_mul_of_nonneg_left h₁ (tp_pos ht 890).le).trans ?_
  rw [tp_mul ht]
  exact (tp_mono ht (by norm_num : (890:ℝ)+5 ≤ 1000)).trans_eq (by norm_num [tp])

lemma link_conditions (hf : RangeFrame H v a w X R A r q L D h)
    (hL : X/R ≤ L) (hu : h ≤ tp X 502) (he : E ≤ R^4*h) :
    X^(-(3:ℝ)/1000) ≤ edgeDist a w ∧
    X^((89:ℝ)/100) ≤ L ∧ L ≤ 3*X ∧ X^((44:ℝ)/100) ≤ A*h ∧
    A*h ≤ X^((51:ℝ)/100) ∧ E ≤ X^((51:ℝ)/100) ∧ E ≤ X^((5:ℝ)/1000)*(A*h) := by
  have ht := hf.time
  have hh := (tp_pos ht _).trans_le hf.height
  have ho := hf.ord
  obtain ⟨h₁,h₂⟩ := clock_powers ht ho.period hf.tiny hL
  have h₃ : R^4*h ≤ X^((51:ℝ)/100) := by
    refine (mul_le_mul h₂ hu hh.le (tp_pos ht _).le).trans ?_
    rw [tp_mul ht,tp]
    exact Real.rpow_le_rpow_of_exponent_le ht (by norm_num)
  have h₄ := le_mul_of_one_le_left hh.le ho.big
  have h₅ : A ≤ R^4 := ho.base_le.trans (by simpa only [pow_one] using pow_le_pow_right₀ ho.period (by decide : (1:ℕ) ≤ 4))
  refine ⟨(Real.rpow_le_rpow_of_exponent_le ht (by norm_num : -(3:ℝ)/1000 ≤ -1/2000)).trans
    hf.margin,?_,by linarith only [hf.length,ht],?_,
    (mul_le_mul_of_nonneg_right h₅ hh.le).trans h₃,he.trans h₃,
    he.trans (mul_le_mul h₂ h₄ hh.le (tp_pos ht 5).le)⟩
  · rwa [tp,show (890:ℝ)/1000 = 89/100 by norm_num] at h₁
  refine le_trans ?_ (hf.height.trans h₄)
  exact Real.rpow_le_rpow_of_exponent_le ht (by norm_num)

end Chord

end TetrominoDeposition.Cell
