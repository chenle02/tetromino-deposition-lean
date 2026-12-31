/- Le Chen. T:width-limit. Rotation and powers of one site. Book, Chapter 6. -/
module

public import TetrominoDeposition.FiniteRing.WidthLimit.Average
public import TetrominoDeposition.LineVariance.TransferLimit
public import TetrominoDeposition.LineVariance.CenteredCouplingProof
public import TetrominoDeposition.LineVariance.LineModelProof

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter MeasureTheory ProbabilityTheory Function Set
open scoped Topology

namespace TetrominoDeposition.FiniteRing.Limit

open Graphical LineVariance TetrominoDeposition.Ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure Mark} [IsProbabilityMeasure μ] {N : Ω → Counts} {B : Ω → Marks}
  {L : ℕ} [NeZero L]

lemma board_stats (h : Inputs μ P N B) (ha : Admissible L μ) (s : Time) :
    Statistics P (fun ω => board L (N ω) (B ω) s) := by
  obtain ⟨mk,hk,hz,hi⟩ := centeredLaw h L s
  exact statistics_height (wordDynamics ha.1) ha hz mk hi (poisson_memLp mk hk)

lemma column_power (h : Inputs μ P N B) (ha : Admissible L μ) (s : Time)
    (x : ZMod L) (q : ℕ) :
    let H := fun ω => board L (N ω) (B ω) s x
    Integrable (fun ω => H ω ^ q) P ∧ (∫ ω, H ω ^ q ∂P) ≤ Transfer.momentBound s q := by
  intro H
  obtain ⟨mk,hk,hz,hi⟩ := centeredLaw h L s
  obtain ⟨mh,hpos,he,hb⟩ := Transfer.ring_exp ha mk hk hz hi
  let F := fun ω => board L (N ω) (B ω) s 0
  have a : IdentDistrib H F P P := by
    simpa only [comp_def, rotate, zero_add, H, F] using
      ((board_stats h ha s).2.1 x).comp (measurable_pi_apply (0 : ZMod L))
  have d := a.comp (measurable_id.pow_const q)
  have hu : Integrable (fun ω => Real.exp (F ω) * (q.factorial : ℝ)) P :=
    he.mul_const _
  have hf : ∀ᵐ ω ∂P, F ω ^ q ≤ Real.exp (F ω) * (q.factorial : ℝ) := by
    filter_upwards [hpos] with ω hw
    exact (div_le_iff₀ (by positivity : 0 < (q.factorial : ℝ))).mp
      (Real.pow_div_factorial_le_exp (F ω) hw q)
  have hf' : Integrable (fun ω => F ω ^ q) P := by
    refine hu.mono' (mh.pow_const q).aestronglyMeasurable ?_
    filter_upwards [hf,hpos] with ω hw hp
    change 0 ≤ F ω at hp
    rwa [Real.norm_of_nonneg (pow_nonneg hp q)]
  refine ⟨d.integrable_iff.mpr hf', d.integral_eq.trans_le
    ((integral_mono_ae hf' hu hf).trans ?_)⟩
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right hb (by positivity)

lemma column_mem (h : Inputs μ P N B) (ha : Admissible L μ) (s : Time) (q : ℕ)
    (x : ZMod L) : MemLp (fun ω => board L (N ω) (B ω) s x ^ q) 2 P := by
  refine (memLp_two_iff_integrable_sq (column_power h ha s x q).1.aestronglyMeasurable).mpr ?_
  simpa only [pow_mul] using (column_power h ha s x (q*2)).1

lemma avg_mem (h : Inputs μ P N B) (ha : Admissible L μ) (s : Time) (q : ℕ) :
    MemLp (fun ω => avg q (board L (N ω) (B ω) s)) 2 P := by
  simpa only [sample, avg, mean, ZMod.card] using
    sample_mem _ (column_mem h ha s q)

omit [IsProbabilityMeasure μ] in
lemma site_integrable (h : Inputs μ P N B) (t : Time) (x : ℤ) (q : ℕ) :
    Integrable (fun ω => site q t x (N ω) (B ω)) P := by
  simpa only [site, Real.norm_eq_abs, Nat.abs_cast] using
    ((height_moments h t x).power q (by simp)).integrable_norm_pow'

omit [IsProbabilityMeasure μ] in
lemma site_mem (h : Inputs μ P N B) (t : Time) (x : ℤ) (q : ℕ) :
    MemLp (fun ω => site q t x (N ω) (B ω)) 2 P := by
  refine (memLp_two_iff_integrable_sq (site_integrable h t x q).aestronglyMeasurable).mpr ?_
  simpa only [site, pow_mul] using (site_integrable h t x (q*2))

end TetrominoDeposition.FiniteRing.Limit
