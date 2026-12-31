/-
Le Chen. I8a. Book, Chapter 20. Adapted from SQ1 Q9a, Sh/Spatial/CountCap.lean.
-/
module

public import TetrominoDeposition.Sh.UprightSpatial.Positions.Sites
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.UprightSpatial.Positions

open Upright
open Upright.Spatial (sites count)
open Graphical

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

/-- Split the exponential bound at A so its expectation costs a constant. -/
lemma split_power {q a x z : ℝ} (hq : 1 ≤ q) (ha : 0 ≤ a) (hz : 0 ≤ z)
    (h : z ≤ 1 + 2*x) :
    z^q ≤ (1+2*a)^q * (1 + Real.exp (-a) * Real.exp (2*q*x)) := by
  have hq' : 0 ≤ q := zero_le_one.trans hq
  have hb : 1 ≤ 1+2*a := by linarith
  have hb' : 0 ≤ 1+2*a := zero_le_one.trans hb
  by_cases hxa : x ≤ a
  · refine (Real.rpow_le_rpow hz (show z ≤ 1+2*a by linarith) hq').trans ?_
    exact le_mul_of_one_le_right (Real.rpow_nonneg hb' _) (by
      exact le_add_of_nonneg_right (by positivity))
  have hxa' := le_of_not_ge hxa
  have hx : z ≤ (1+2*a) * Real.exp (2*(x-a)) := by
    apply le_trans h
    apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hb')
    nlinarith [mul_nonneg ha (sub_nonneg.mpr hxa')]
  refine (Real.rpow_le_rpow hz hx hq').trans ?_
  rw [Real.mul_rpow hb' (Real.exp_pos _).le, ← Real.exp_mul]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hb' _)
  refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hq ha])

lemma power_expectation {q a : ℝ} (hq : 1 ≤ q) (ha : 0 ≤ a)
    {X Z : Ω → ℝ} (hz : AEMeasurable Z P) (hb : ∀ᵐ ω ∂P, 0 ≤ Z ω ∧ Z ω ≤ 1+2*X ω)
    (he : Integrable (fun ω => Real.exp (2*q*X ω)) P)
    (he' : (∫ ω, Real.exp (2*q*X ω) ∂P) ≤ Real.exp a) :
    Integrable (fun ω => Z ω ^ q) P ∧ (∫ ω, Z ω ^ q ∂P) ≤ 2 * (1+2*a)^q := by
  let K := (1+2*a)^q
  have hK : 0 ≤ K := by unfold K; positivity
  let f := fun ω => K * (1 + Real.exp (-a) * Real.exp (2*q*X ω))
  have hf : Integrable f P :=
    ((integrable_const (1:ℝ)).add (he.const_mul (Real.exp (-a)))).const_mul K
  have hl : ∀ᵐ ω ∂P, Z ω ^ q ≤ f ω :=
    hb.mono fun _ hh => split_power hq ha hh.1 hh.2
  have hi : Integrable (fun ω => Z ω ^ q) P := by
    apply Integrable.mono' hf (hz.pow_const q).aestronglyMeasurable
    filter_upwards [hl,hb] with ω hu hn
    rwa [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hn.1 _)]
  refine ⟨hi, (integral_mono_ae hi hf hl).trans ?_⟩
  unfold f
  rw [integral_const_mul,integral_add (integrable_const _) (he.const_mul _),
    integral_const_mul,integral_const,probReal_univ,one_smul,mul_comm (2:ℝ) K]
  refine mul_le_mul_of_nonneg_left ?_ hK
  have hm := mul_le_mul_of_nonneg_left he' (Real.exp_pos (-a)).le
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at hm
  linarith

/-- The cap grows only polynomially in the elapsed age r and is
independent of the remaining duration and the allowance. -/
theorem count_cap (hw : WordLaw) (hm : PathMaxima) (hs : ScoreMaxima)
    (hrd : AnchorReader.{u}) (ha : AnchorMoments.{u}) (hc : Clocks P N)
    (t r : Time) (hr : r ≤ t) (h : ℝ) {q : ℝ} (hq : 1 ≤ q) :
    let Z := fun ω => count (N ω) t r h
    (∀ᵐ ω ∂P, (sites (N ω) t r h).Finite) ∧ AEMeasurable Z P ∧
    Integrable (fun ω => (Z ω : ℝ)^q) P ∧
    (∫ ω, (Z ω : ℝ)^q ∂P) ≤ 2 * (1 + 2 * (Real.exp (4*q) * (3 * (r : ℝ))))^q := by
  intro Z
  have hz := count_meas hw hm hrd hc t r h
  have hg := hrd.2 Ω P N hc
  refine ⟨hg.mono fun _ hh => sites_finite hm hh.1 t r h, hz, ?_⟩
  let X := fun ω => 2 * score (3/4) (N ω) full 0 (ageWindow t r) .output 0
  have he := ha.2 (3/4) (by constructor <;> norm_num) Ω P N hc (ageWindow t r) 0 .output 0 (4*q)
    (by have := zero_le_one.trans hq; positivity)
  have hspan : span (ageWindow t r) = r := by
    change t - (t-r) = r
    exact tsub_tsub_cancel_of_le hr
  have heq : (fun ω => Real.exp (4*q*score (3/4) (N ω) full 0 (ageWindow t r) .output 0)) =
      (fun ω => Real.exp (2*q*X ω)) := by
    funext ω
    unfold X
    ring_nf
  rw [heq] at he
  refine power_expectation (X := X) hq (by positivity) ((measurable_of_countable (fun z : ℕ => (z : ℝ))).comp_aemeasurable hz) ?_ he.1 ?_
  · exact hg.mono fun _ hh => ⟨Nat.cast_nonneg _, count_score hw hm hs hh.1 hh.2 t r h⟩
  · simpa only [X,hspan,abs_zero,add_zero,mul_one] using he.2

/-- A polynomial upper bound on the age can be absorbed for every
positive exponent. This puts no restriction on the remaining time. -/
lemma age_cost {q A b γ : ℝ} (hq : 1 ≤ q) (hA : 0 ≤ A) (hb : 0 ≤ b) (hγ : 0 < γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ h r : ℝ, 1 ≤ h → 0 ≤ r → r ≤ A * h^b →
      2 * (1 + 2 * (Real.exp (4*q) * (3 * r)))^q ≤ C * Real.exp (C * h^γ) := by
  let B := 1 + 6 * Real.exp (4*q) * A
  let C := max (2 * B^q) (b*q/γ)
  have hB : 0 < B := by unfold B; positivity
  have hc : 2 * B^q ≤ C := le_max_left _ _
  have hq0 : 0 ≤ q := zero_le_one.trans hq
  refine ⟨C,lt_of_lt_of_le (by positivity) hc,?_⟩
  intro h r hh hr hr'
  have hh0 := zero_lt_one.trans_le hh
  have he := Real.one_le_rpow hh hb
  have hp : 1 + 2 * (Real.exp (4*q) * (3*r)) ≤ B * h^b := by
    unfold B
    nlinarith [mul_le_mul_of_nonneg_left hr' (Real.exp_pos (4*q)).le]
  refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hp hq0)
    (zero_le_two : (0:ℝ) ≤ 2)).trans ?_
  rw [Real.mul_rpow hB.le (by positivity),← mul_assoc,← Real.rpow_mul hh0.le,
    Real.rpow_def_of_pos hh0]
  refine mul_le_mul hc (Real.exp_le_exp.mpr ?_) (by positivity) (by positivity)
  calc
    _ ≤ h^γ / γ * (b*q) :=
      mul_le_mul_of_nonneg_right (Real.log_le_rpow_div hh0.le hγ) (by positivity)
    _ = (b*q/γ) * h^γ := by ring
    _ ≤ C * h^γ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

lemma short_age (hw : WordLaw) (hm : PathMaxima) (hs : ScoreMaxima)
    (hrd : AnchorReader.{u}) (ha : AnchorMoments.{u})
    {q A b γ : ℝ} (hq : 1 ≤ q) (hA : 0 ≤ A) (hb : 0 ≤ b) (hγ : 0 < γ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (S : Type u) [MeasurableSpace S] (μ : Measure S) [IsProbabilityMeasure μ]
        (M : S → Counts), Clocks μ M → ∀ t r : Time, r ≤ t → ∀ h : ℝ, 1 ≤ h →
          (r : ℝ) ≤ A * h^b →
          (∫ ω, (count (M ω) t r h : ℝ)^q ∂μ) ≤ C * Real.exp (C * h^γ) := by
  obtain ⟨C,hC,hcost⟩ := age_cost hq hA hb hγ
  refine ⟨C,hC,?_⟩
  intro S _ μ _ M hc t r hr h hh hsmall
  exact (count_cap hw hm hs hrd ha hc t r hr h hq).2.2.2.trans (hcost h r hh r.2 hsmall)

end TetrominoDeposition.Sh.UprightSpatial.Positions
