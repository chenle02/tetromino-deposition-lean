/-
Le Chen. I8b. Book, Chapter 20. Adapted from SQ1 Q9, Sh/Spatial/Pair/Marked.lean.
-/
module
public import TetrominoDeposition.Sh.UprightSpatial.Moments.Parts

public import TetrominoDeposition.Sh.UprightSpatial.Moments.Pair.Select
public import TetrominoDeposition.Sh.UprightSpatial.Positions.CountDraw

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

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {N : Ω → Counts} {t s : Time} {n d : ℕ} {a i : ℤ} {h : ℝ}

open Cell (ClockField fieldOf clocksOf clocks_meas)
open Cell.BoxRedraw (redraw redraw_meas)
open Cell.Competition (countsOf countsOf_field countsOf_meas redraw_lintegral)

/-- A contact at allowance H, within d sites of the specified marker. -/
def prizeAt (μ : Measure Ω) (N : Ω → Counts) (t s : Time) (n : ℕ) (a : ℤ)
    (H : ℝ) (W : Counts → ℤ) (d : ℕ) (i : ℤ) : ℝ≥0∞ :=
  μ {x | contact (N x) t s n a H ∧ |i-W (N x)| ≤ (d:ℤ)}

lemma prize_sum (hc : Clocks μ N) (hs : 0 < s) (hst : s ≤ t)
    {W : Counts → ℤ} (hW : Measurable W) (n : ℕ) (a : ℤ) (h : ℝ) (d : ℕ) :
    ∑' i, prizeAt μ N t s n a h W d i ≤
      ENNReal.ofReal (2*(d:ℝ)+1) * μ {x | contact (N x) t s n a h} := by
  obtain ⟨E,mE,hE⟩ := contact_set hs hst n a h
  let U := {x | contact (N x) t s n a h}
  have mU : NullMeasurableSet U μ := by
    refine (hc.1 mE).nullMeasurableSet.congr ?_
    filter_upwards [(depth_and_good hc).2] with x hx
    exact hE _ hx
  let V := fun i : ℤ => {x | x ∈ U ∧ |i-W (N x)| ≤ (d:ℤ)}
  have mV (i : ℤ) : NullMeasurableSet (V i) μ := mU.inter
    ((hW.comp hc.1) (Set.to_countable {k | |i-k| ≤ (d:ℤ)}).measurableSet).nullMeasurableSet
  change ∑' i, μ (V i) ≤ _ * μ U
  have hm (i) : AEMeasurable ((V i).indicator (1 : Ω → ℝ≥0∞)) μ :=
    aemeasurable_one.indicator₀ (mV i)
  simp_rw [← lintegral_indicator_one₀ (mV _)]
  rw [← lintegral_tsum hm, ← lintegral_indicator_one₀ mU,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x => IntegerContacts.price_sum_le (W (N x))
    (Nat.cast_nonneg d) _ _ ?_ ?_
  · intro i hi
    have hh : x ∈ V i := by by_contra hn; exact hi (indicator_of_notMem hn _)
    exact_mod_cast hh.2
  · intro i
    by_cases hv : x ∈ V i
    · rw [indicator_of_mem hv,indicator_of_mem hv.1]
    · rw [indicator_of_notMem hv]; exact bot_le

/-- Pay after returning one fixed box replacement to the original law. -/
lemma draw (hc : MarkedClocks 1 μ N (fun _ => full)) (hs : 0 < s) (hst : s ≤ t)
    {W : Counts → ℤ} (hW : Measurable W) (n : ℕ) (a i : ℤ) (h : ℝ) (d : ℕ)
    (S : Set ℤ) {u v : Time} (hu : u ≤ v) (b : ℝ) :
    ∃ G : Set Ω, (∀ᵐ x ∂μ, ENNReal.ofReal (Real.exp (-b)) ≤ μ {y |
        let Y := countsOf (redraw S u v (fieldOf (N x) full) (fieldOf (N y) full));
        contact Y t s n a h ∧ |i-W Y| ≤ (d:ℤ)} → x ∈ G) ∧
      μ G ≤ ENNReal.ofReal (Real.exp b) * prizeAt μ N t s n a h W d i := by
  obtain ⟨E,mE,hE⟩ := contact_set hs hst n a h
  let V := {z : ClockField | countsOf z ∈ E ∧ |i-W (countsOf z)| ≤ (d:ℤ)}
  have mV : MeasurableSet V := (countsOf_meas mE).inter
    ((hW.comp countsOf_meas) (Set.to_countable {k | |i-k| ≤ (d:ℤ)}).measurableSet)
  let X := clocksOf N (fun _ => full)
  let R := fun p : Ω × Ω => redraw S u v (X p.1) (X p.2)
  let Z := V.indicator (1 : ClockField → ℝ≥0∞)
  let Y := fun x => ∫⁻ y, Z (R (x,y)) ∂μ
  have mX : Measurable X := clocks_meas hc
  have mZ : Measurable Z := measurable_one.indicator mV
  have mR : Measurable R := (redraw_meas S u v).comp
    ((mX.comp measurable_fst).prodMk (mX.comp measurable_snd))
  have mY : Measurable Y := (mZ.comp mR).lintegral_prod_right'
  refine ⟨{x | ENNReal.ofReal (Real.exp (-b)) ≤ Y x},?_,?_⟩
  · filter_upwards [Measure.ae_ae_of_ae_prod (Cell.Slab.redraw_real hc S hu u)] with x hx h
    refine h.trans ?_
    change _ ≤ ∫⁻ y, Z (R (x,y)) ∂μ
    have eq : (∫⁻ y, Z (R (x,y)) ∂μ) = μ {y | R (x,y) ∈ V} := by
      exact lintegral_indicator_one ((mR.comp measurable_prodMk_left) mV)
    rw [eq]
    refine measure_mono_ae ?_
    filter_upwards [hx] with y hy hmem
    obtain ⟨z,B,hz,_,he⟩ := hy
    have hg : good (countsOf (R (x,y))) := by
      change R (x,y) = fieldOf z B at he
      rwa [he,countsOf_field hz.1]
    exact ⟨(hE _ hg).mpr hmem.1,hmem.2⟩
  · have eq : (∫⁻ x, Y x ∂μ) = prizeAt μ N t s n a h W d i := by
      refine (lintegral_prod _ (mZ.comp mR).aemeasurable).symm.trans
        ((redraw_lintegral hc S hu mZ).trans ?_)
      rw [show (∫⁻ x, Z (X x) ∂μ) = μ {x | X x ∈ V} from lintegral_indicator_one (mX mV)]
      refine measure_congr ?_
      filter_upwards [(depth_and_good hc.1).2] with x hx
      simp only [mem_ofPred_eq,V,X,clocksOf,countsOf_field hx.1,hE _ hx]
    rw [← eq]
    refine le_trans ?_ (mul_le_mul_right (mul_meas_ge_le_lintegral mY (ENNReal.ofReal (Real.exp (-b)))) _)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
      add_neg_cancel,Real.exp_zero,ENNReal.ofReal_one,one_mul]

end TetrominoDeposition.Sh.UprightSpatial.Moments.PairBound
