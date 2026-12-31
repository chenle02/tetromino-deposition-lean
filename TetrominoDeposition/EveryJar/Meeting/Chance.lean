/-
Le Chen. T:line-variance (c), L:jar-meeting. Book, Chapter 13. Few matches for one fixed ordinary
path.
-/
module

public import TetrominoDeposition.EveryJar.Meeting.Laplace
public import TetrominoDeposition.EveryJar.Meeting.SharesNumbers
public import TetrominoDeposition.EveryJar.Meeting.Short
public import TetrominoDeposition.EveryJar.Meeting.Readers

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.EveryJar.Meeting

open Graphical Cell Cell.Retention

variable {μ : Measure Mark} [IsProbabilityMeasure μ] {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → Counts} {M : Ω → Marks}
  {O : JarHistory} {t : Time} {δ : unitInterval} {B : ℝ}

private lemma decay {f : ℝ} (hf : (t:ℝ)/384 ≤ f) (hb : 0 ≤ B)
    (hs : (δ:ℝ) * t = gainRate * (1+B)) :
    Real.exp (-(δ:ℝ) / 16384 * f) ≤ Real.exp (-B) * (1/4) := by
  have e : Real.exp (-3) ≤ 1/4 := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 3])
  refine le_trans ?_ (mul_le_mul_of_nonneg_left e (Real.exp_pos _).le)
  rw [← Real.exp_add, Real.exp_le_exp]
  unfold gainRate at hs
  linarith only [mul_le_mul_of_nonneg_left hf δ.2.1, hs, hb]

lemma few (hi : Inputs μ P N M) (hr : JarRepeatReaders) (hb : 0 ≤ B)
    (hs : (δ:ℝ) * t = gainRate * (1+B)) {y : ℤ} {l : List (Key × ℤ)}
    (hp : jarPath O.1 O.2 t y (Ioc 0 t) l)
    (hf : (t:ℝ)/384 ≤ frequentTime μ O.1 O.2 t l) :
    (P.prod (coinLaw δ)).real
      {p | (jarRepeats O (N p.1,M p.1) p.2 t l : ℝ) ≤ B} ≤ 1/4 := by
  have hm := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
    (laplace_int hi hr δ O t l) (Real.exp (-B))
  have he := (laplace hi hr δ (O := O) hp).trans (decay hf hb hs)
  apply le_of_mul_le_mul_left _ (Real.exp_pos (-B))
  refine le_trans ?_ (hm.trans he)
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  exact measureReal_mono fun _ h => Real.exp_le_exp.mpr (neg_le_neg h)

def offer (O : JarHistory) (N : Ω → Counts) (M : Ω → Marks) (p : Ω × Bits) : Draw :=
  ((O,(N p.1,M p.1)),p.2)

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure P] in
lemma measurable_offer (hi : Inputs μ P N M) (O : JarHistory) : Measurable (offer O N M) :=
  (measurable_const.prodMk ((hi.1.1.prodMk hi.2.1).comp measurable_fst)).prodMk measurable_snd

namespace Reader

variable (R : Reader t)

/-- Condition on the entire ordinary history. Only the independent
rejected history and its compressed extra bits remain random. -/
lemma success_prob (hi : Inputs μ P N M) (hr : JarRepeatReaders)
    (hp : JarParentPaths) (hg : good O.1) (y : ℤ) (hn : ¬ short μ t (jarMove y O))
    (hb : 0 ≤ B) (hs : (δ:ℝ) * t = gainRate * (1+B)) :
    ENNReal.ofReal (3/4) ≤ (P.prod (coinLaw δ)) (offer O N M ⁻¹' R.success B y) := by
  let Q := P.prod (coinLaw δ)
  let S := offer O N M ⁻¹' R.success B y
  have hm : MeasurableSet S := measurable_offer hi O (R.measurable_success hr B y)
  have hf : Q.real Sᶜ ≤ 1/4 := by
    refine le_trans (measureReal_mono ?_)
      (few hi hr hb hs (O := O) (path_selected hp t O hg y)
        (long_of_not_short hp μ t O hg y hn))
    intro p h
    change ¬ B < (jarRepeats O (N p.1,M p.1) p.2 t (R.trace O y).1 : ℝ) at h
    rw [R.agrees O hg] at h
    exact le_of_not_gt h
  rw [probReal_compl_eq_one_sub hm] at hf
  exact (ENNReal.ofReal_le_ofReal (by linarith : 3/4 ≤ Q.real S)).trans_eq
    (ofReal_measureReal (measure_ne_top Q S))

end Reader

end TetrominoDeposition.EveryJar.Meeting
