/-
Le Chen. Ranges on a regular partition of a maximizing path. Book, Chapter 14. Fixed positive
fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.StripTolerance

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

variable {m : Marks} {i j k : ℤ} {f : Finset ℝ} {F J : ℝ} {t₀ t₁ t₂ : Time}

lemma site_scale (ht : 1 ≤ T) (hl : 1 ≤ X) (hu : X ≤ tp T 1002) (hC : C ≤ tp T 1) :
    C*longScale (1/1000) X ≤ tp T 504 := by
  have hp := zero_le_one.trans hl
  refine (mul_le_mul hC (Real.rpow_le_rpow hp hu (by norm_num : (0:ℝ) ≤ 1/2+1/1000))
    (by positivity) (tp_pos ht _).le).trans ?_
  unfold tp
  have h₁ := zero_lt_one.trans_le ht
  rw [← Real.rpow_mul h₁.le,← Real.rpow_add h₁]
  exact Real.rpow_le_rpow_of_exponent_le ht (by norm_num)

lemma site_factor (ht : 1 ≤ T) (hl : 1 ≤ X) (hs : X ≤ L) (hL : L ≤ tp T 1002)
    (hh : tp T 499 ≤ h) (hA : 1 ≤ A) (hp : 1 ≤ p) (hC : C ≤ tp T 1)
    (he : e = pieceTolerance L (A*h) X) (hcase : X ≤ tp T 960 ∨ tp T 510 ≤ p*e) :
    let U := C*longScale (1/1000) X/(p*e)
    U ≤ tp T (-2) ∧ U*p ≤ T := by
  intro U
  have hp' := zero_lt_one.trans_le hp
  have he' : 1 ≤ e := he.symm ▸ ((one_le_mul_of_one_le_of_one_le
    (one_le_tp ht (by norm_num : (0:ℝ) ≤ 248)) (Real.one_le_rpow hl (by norm_num : (0:ℝ) ≤ 1/4))).trans
    (strip_lower ht hl hs hL hh hA))
  have h₁ := site_scale ht hl (hs.trans hL) hC
  have h₂ := zero_lt_one.trans_le he'
  constructor
  · unfold U
    rw [div_le_iff₀ (by positivity : 0 < p*e)]
    rcases hcase with h|h
    · rw [he]
      exact (short_scale ht hl h hs hL hh hA hC).trans
        (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (he ▸ h₂.le) hp) (tp_pos ht _).le)
    refine h₁.trans (le_trans ?_ (mul_le_mul_of_nonneg_left h (tp_pos ht _).le))
    rw [tp_mul ht]
    exact tp_mono ht (by norm_num)
  have h₃ : tp T 504 ≤ T := by
    unfold tp
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le ht
      (by norm_num : (504:ℝ)/1000 ≤ 1)
  unfold U
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right
    ((h₁.trans h₃).trans (le_mul_of_one_le_right (zero_le_one.trans ht) he')) hp'.le]

end Chord

end TetrominoDeposition.Cell
