/-
Le Chen. I8b. Book, Chapter 20. Adapted from SQ1 Q9, Sh/Spatial/Pair/PriceNorm.lean.
-/
module
public import TetrominoDeposition.Sh.UprightSpatial.Moments.Parts

public import TetrominoDeposition.Cell.FlatIncrementsMoments
public import TetrominoDeposition.Sh.Scores

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal

namespace TetrominoDeposition.Sh.UprightSpatial.Moments.PairBound

open Upright
open Upright.Spatial (sites count)
open Positions
open Graphical

universe u

lemma price_range {x : Counts} (hx : good x) {t s : Time} (hst : s ≤ t) {n : ℕ}
    {a : ℤ} {h : ℝ} (ha : contact x t s n a h) :
    |(a : ℝ)/4 - (BarTest.free x t 0 - BarTest.free x t n)| ≤ h := by
  change IntegerContacts.Contact x t s [(0,0)] [(n,(a:ℝ)/4)] 0 h at ha
  have he := IntegerContacts.Contact.price ha pathMaxima scoreMaxima hx hst (by simp) (by simp)
  simp [IntegerContacts.classBest] at he
  rw [abs_sub_comm] at he
  rw [show (a:ℝ)/4 - (BarTest.free x t 0 - BarTest.free x t n) =
      -(BarTest.free x t 0 - (BarTest.free x t n + (a:ℝ)/4)) by ring, abs_neg]
  exact he

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

/-- Q0 applied to the two flat scores, as in Spatial/Powers. -/
private lemma pair_diff_moment (h : AnchorMoments.{u}) (hc : Clocks P N) (t : Time) (n : ℕ)
    (k : ℕ) : MemLp (Ties.diff N t n) k P := by
  obtain ⟨_,_,H⟩ := h.1 k (Sh.span (Cell.initialWindow t))
  have M := (H (3/4) (by constructor <;> norm_num) Ω P N hc _ le_rfl).1
  have hi := (M 0 .output 0).1.sub (M n .output 0).1
  rw [ENNReal.coe_natCast] at hi
  exact hi

lemma shifted_int (ins : Inputs.{u}) (hc : Clocks P N) (t : Time) (n p : ℕ) :
    Integrable (fun w => (1 + |Ties.diff N t n w|)^(p+2)) P := by
  have hm := pair_diff_moment ins.layer.2.2.2.1 hc t n (p+2)
  have hi : Integrable (fun w => |Ties.diff N t n w|^(p+2)) P := by
    simpa only [Real.norm_eq_abs] using hm.integrable_norm_pow (by omega)
  refine Integrable.mono' (((integrable_const (1:ℝ)).add hi).const_mul (2^(p+2)))
    ((by fun_prop : Continuous fun x : ℝ => (1 + |x|)^(p+2)).measurable.comp_aemeasurable
      hm.aemeasurable).aestronglyMeasurable (Eventually.of_forall fun w => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact Cell.FlatIncrements.one_add_pow_le (p+2) _

lemma shifted_one (ins : Inputs.{u}) (hc : Clocks P N) (t : Time) (n p : ℕ) :
    1 ≤ ∫ w, (1 + |Ties.diff N t n w|)^(p+2) ∂P := by
  have h := integral_mono (integrable_const (1:ℝ)) (shifted_int ins hc t n p)
    (fun w => one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _)))
  simpa only [integral_const, probReal_univ, one_smul] using h

lemma scale_one (ins : Inputs.{u}) (hc : Clocks P N) (t : Time) (n p : ℕ) :
    1 ≤ scale P N t n p :=
  Real.one_le_rpow (shifted_one ins hc t n p) (by positivity)

private lemma mixed (p : ℕ) {Y k : ℝ} (hy : 0 ≤ Y) (hk : 1 ≤ k) :
    Y^p * k ≤ Y^(p+2) + k^(p+2) := by
  have h : 0 ≤ k := zero_le_one.trans hk
  rcases le_total Y k with h' | h'
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy h' p) h).trans
      ((pow_succ _ p).symm.le.trans (pow_le_pow_right₀ hk (by omega)))
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    exact (mul_le_mul_of_nonneg_left h' (by positivity : 0 ≤ Y^p)).trans
      ((pow_succ _ p).symm.le.trans (pow_le_pow_right₀ (hk.trans h') (by omega)))

/-- The second factor can be any real at least one. -/
lemma normalized (ins : Inputs.{u}) (hc : Clocks P N) (t : Time) (n p : ℕ) :
    ∃ Z : Ω → ℝ≥0∞, AEMeasurable Z P ∧ (∫⁻ w, Z w ∂P) = 1 ∧
      ∀ (w : Ω) (k : ℝ), 1 ≤ k →
        ENNReal.ofReal ((1 + |Ties.diff N t n w|)^p) * ENNReal.ofReal k ≤
          ENNReal.ofReal (scale P N t n p) * (Z w + ENNReal.ofReal k ^ (p+2)) := by
  let X := fun w => 1 + |Ties.diff N t n w|
  have hx : ∀ w, 1 ≤ X w := fun w => le_add_of_nonneg_right (abs_nonneg _)
  let q := p+2
  let U := ∫ w, X w^q ∂P
  have hi : Integrable (fun w => X w^q) P := shifted_int ins hc t n p
  have hp : 0 < U := zero_lt_one.trans_le (shifted_one ins hc t n p)
  let d := U ^ (q:ℝ)⁻¹
  have hd : 0 < d := by unfold d; positivity
  have hdq : d ^ q = U := Real.rpow_inv_natCast_pow hp.le (by unfold q; omega)
  have hdp : d ^ p = scale P N t n p := by
    unfold d
    rw [← Real.rpow_mul_natCast hp.le, mul_comm, ← div_eq_mul_inv]
    simp only [q, Nat.cast_add, Nat.cast_ofNat]
    rfl
  let Y := fun w => (X w / d)^q
  have hy w : 0 ≤ Y w := pow_nonneg (div_nonneg (zero_le_one.trans (hx w)) hd.le) _
  have eq : Y = fun w => X w ^ q / U := by funext w; rw [← hdq, ← div_pow]
  have hyi : Integrable Y P := eq.symm ▸ hi.div_const U
  refine ⟨fun w => ENNReal.ofReal (Y w), hyi.aemeasurable.ennreal_ofReal, ?_, ?_⟩
  · rw [← ofReal_integral_eq_lintegral_ofReal hyi (Eventually.of_forall hy), eq,
      integral_div, show (∫ w, X w ^ q ∂P) = U from rfl, div_self hp.ne', ENNReal.ofReal_one]
  intro w k hk
  have hxw : 0 ≤ X w := zero_le_one.trans (hx w)
  rw [← hdp, ← ENNReal.ofReal_pow (zero_le_one.trans hk),
    ← ENNReal.ofReal_add (hy w) (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mixed p (div_nonneg hxw hd.le) hk)
    (pow_nonneg hd.le p))
  rw [← mul_assoc, ← mul_pow, mul_div_cancel₀ _ hd.ne']

lemma normalize (ins : Inputs.{u}) (hc : Clocks P N) (t : Time) (n p : ℕ) :
    ∃ Z : Ω → ℝ≥0∞, AEMeasurable Z P ∧ (∫⁻ w, Z w ∂P) = 1 ∧
      ∀ (w : Ω) (k : ℕ), ENNReal.ofReal ((1 + |Ties.diff N t n w|)^p) * k ≤
        ENNReal.ofReal (scale P N t n p) * (Z w + (k:ℝ≥0∞)^(p+2)) := by
  obtain ⟨Z,hm,hz,hb⟩ := normalized ins hc t n p
  refine ⟨Z,hm,hz,fun w k => ?_⟩
  by_cases hk : k = 0
  · rw [hk, Nat.cast_zero, mul_zero]
    exact bot_le
  simpa only [ENNReal.ofReal_natCast] using hb w k
    (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk)

end TetrominoDeposition.Sh.UprightSpatial.Moments.PairBound
