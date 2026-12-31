/- Le Chen. T:line-variance. Book, Chapter 5. -/
module

public import TetrominoDeposition.LineVariance.CenteredCouplingTarget
public import TetrominoDeposition.Ring.SearchClosure
public import TetrominoDeposition.Ring.WordAverage

@[expose] public section
noncomputable section

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Function Set
open scoped Topology

namespace TetrominoDeposition.LineVariance.Transfer

open Graphical TetrominoDeposition.Ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure Mark} [IsProbabilityMeasure μ] {L : ℕ} [NeZero L] {t : Time}
  {N : Ω → Counts} {B : Ω → Marks}

omit [NeZero L] in
/-- Every joint jar fits, including marks of zero mass. -/
lemma fits_width (hL : 9 ≤ L) (μ : Measure Mark) : Admissible L μ := by
  have h : ∀ q : Mark, Landing.width q < 9 := by decide
  exact ⟨by omega, fun q _ => (h q).trans_le hL⟩

/-- Exponential moment of the actual height, uniform in the ring width.
Only the anchor stream enters the depth search. -/
lemma ring_exp {K : Ω → ℕ} {Z : Ω → ℕ → Letter L}
    (ha : Admissible L μ) (mk : Measurable K) (hk : HasLaw K (poissonMeasure (L*t)) P)
    (hz : IID P (letterLaw L μ) Z) (hi : IndepFun K Z P) :
    let H := fun ω => height (Z ω) (K ω) 0
    Measurable H ∧ (∀ᵐ ω ∂P, 0 ≤ H ω) ∧ Integrable (fun ω => Real.exp (H ω)) P ∧
      (∫ ω, Real.exp (H ω) ∂P) ≤ Real.exp (Real.exp 4 * (24 * (t : ℝ))) := by
  let X := fun ω i => (Z ω i).1
  let H := fun ω => height (Z ω) (K ω) 0
  let D := fun ω => depth .output (slice (X ω) 0 (K ω)) 0
  have mh : Measurable H :=
    (measurable_pi_apply 0).comp ((height_meas L).comp (mk.prodMk hz.1))
  have ma : Measurable (fun z : ℕ → Letter L => fun i => (z i).1) :=
    Measurable.of_eval fun i => (measurable_pi_apply i).fst
  have hd : IndepFun (fun ω => (0,K ω) : Ω → ℕ × ℕ) X P :=
    hi.comp (measurable_const.prodMk measurable_id) ma
  have dl := time_depth hz.anchors (fun _ => 0) K measurable_const mk hd t hk .output 0
  obtain ⟨idp,bd⟩ := dl.2.2.2.2 4
  have law : ∀ᵐ ω ∂P, 0 ≤ H ω ∧ H ω ≤ 4 * (D ω : ℝ) := by
    filter_upwards [hz.fits_ae ha] with ω hw
    refine ⟨run_grows (hw (K ω)) 0 0,?_⟩
    have b := ((search_bounds L).2.2 _).2 (hw (K ω)) 0 |>.1
    simpa only [List.map_map,comp_def,D,X,slice,Nat.zero_add,H,height] using b
  have cmp : ∀ᵐ ω ∂P, Real.exp (H ω) ≤ Real.exp (4 * (D ω : ℝ)) :=
    law.mono fun _ h => Real.exp_le_exp.mpr h.2
  have ie : Integrable (fun ω => Real.exp (H ω)) P := idp.mono' mh.exp.aestronglyMeasurable
    (cmp.mono fun _ h => by rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact h)
  exact ⟨mh,law.mono fun _ h => h.1,ie,(integral_mono_ae ie idp cmp).trans bd⟩

def momentBound (t : Time) (q : ℕ) : ℝ :=
  Real.exp (Real.exp 4 * (24 * (t : ℝ))) * q.factorial

lemma ring_power (hL : 9 ≤ L) (h : CenteredLaw μ P N B L t) (q : ℕ) :
    let H := fun ω => coupledHeight L (N ω) (B ω) t
    Integrable (fun ω => H ω ^ q) P ∧ (∫ ω, H ω ^ q ∂P) ≤ momentBound t q := by
  obtain ⟨mk,hk,hz,hi⟩ := h
  obtain ⟨mh,hn,ie,be⟩ := ring_exp (fits_width hL μ) mk hk hz hi
  let H := fun ω => coupledHeight L (N ω) (B ω) t
  have bound : ∀ᵐ ω ∂P, H ω ^ q ≤ Real.exp (H ω) * (q.factorial : ℝ) := by
    filter_upwards [hn] with ω ho
    exact (div_le_iff₀ (by positivity : 0 < (q.factorial : ℝ))).mp
      (Real.pow_div_factorial_le_exp (H ω) ho q)
  have ii := ie.mul_const (q.factorial : ℝ)
  have ip : Integrable (fun ω => H ω ^ q) P := by
    refine ii.mono' (mh.pow_const q).aestronglyMeasurable ?_
    filter_upwards [hn,bound] with ω ho hb
    change 0 ≤ H ω at ho
    rw [Real.norm_of_nonneg (pow_nonneg ho q)]
    exact hb
  refine ⟨ip,(integral_mono_ae ip ii bound).trans ?_⟩
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right be (by positivity)

end TetrominoDeposition.LineVariance.Transfer
