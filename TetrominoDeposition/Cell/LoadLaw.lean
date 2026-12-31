/-
Le Chen. Summing the gains over a deterministic time grid. Book, Chapters 13 and 14. For the
comparison of competing sources, Chapter 13 credits the Hexagon preprint contributed by Scott
Armstrong. -/
module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import TetrominoDeposition.Cell.ReadShelter
public import TetrominoDeposition.Ring.CountLaw
public import TetrominoDeposition.Cell.PoissonFactorial

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {n : Counts} {s t T : Time} {j : ℤ} {r k : ℕ}

def loadOn (n : Counts) (s t : Time) (K : Finset ℤ) :=
  ∑ i ∈ K, (n i t - n i s)

lemma load_law (h : Clocks P N) (hst : s ≤ t) (K : Finset ℤ) :
    HasLaw (fun ω => loadOn (N ω) s t K) (poissonMeasure (K.card * (t-s))) P := by
  let X := fun i ω => delta N i s t ω
  have hi : iIndepFun X P := h.2.2.1.comp (fun _ y => y t - y s)
    (fun _ => (measurable_pi_apply _).sub (measurable_pi_apply _))
  have hl (i) : HasLaw (X i) (poissonMeasure (t-s)) P := h.2.2.2.2 i s t hst
  have he := Ring.poisson_sum (fun i => delta_meas h i s t) hi hl K
  rw [Finset.sum_const,nsmul_eq_mul] at he
  exact he.congr (Eventually.of_forall fun _ => by rw [Finset.sum_apply]; rfl)

lemma large_poisson (a : Time) (m : ℕ) :
    (poissonMeasure a).real (Ici m) ≤ Real.exp (Real.exp 1 * a - m) := by
  apply (poisson_factorial a m).trans
  rw [Real.exp_sub,le_div_iff₀ (Real.exp_pos _),mul_comm,← mul_div_assoc]
  have he := Real.pow_div_factorial_le_exp _ (mul_nonneg (Real.exp_pos 1).le a.2) m
  rw [mul_pow,← Real.exp_natCast_mul, mul_one] at he
  exact he

lemma load_tail (h : Clocks P N) (hst : s ≤ t) (hw : t-s ≤ 1)
    (hk : 1 ≤ k) (K : Finset ℤ) (hl : K.card ≤ 4*k+1) :
    P.real {ω | 20*k < loadOn (N ω) s t K} ≤ Real.exp (-Real.exp (-2) * k) := by
  have he := (load_law h hst K).measureReal_eq (p:=fun x => x ∈ Ici (20*k)) measurableSet_Ici
  refine le_trans (measureReal_mono ?_) (he.le.trans ((large_poisson _ _).trans ?_))
  · intro ω hω
    exact Nat.le_of_lt hω
  · apply Real.exp_le_exp.mpr
    have hf : (K.card:ℝ) ≤ 5*k := by exact_mod_cast (show K.card ≤ 5*k by omega)
    have hh : ((t-s:Time):ℝ) ≤ 1 := by exact_mod_cast hw
    have hx : Real.exp (-2) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    rw [NNReal.coe_mul,NNReal.coe_natCast]
    push_cast
    have hb := mul_le_mul Real.exp_one_lt_three.le
      (mul_le_mul hf hh (by positivity) (by positivity)) (by positivity) (by norm_num)
    linarith [mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg (α:=ℝ) k)]

end Competition

end TetrominoDeposition.Cell
