/-
Le Chen. Field 63 of Regular: the truncated price is at most the price.
The price integrand is bounded and vanishes for prices far from 0, since the
launch then loses to one path that is already there. So it is integrable.
-/
module

public import TetrominoDeposition.Exchange.PriceTable.CappedField

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology Classical

namespace TetrominoDeposition.Exchange.PriceTable

open Graphical Cell PriceSample

section Arrays

variable {F : ℤ → WithBot ℝ} {lab : ℤ → Option Bool} {z : ℤ} {a w : ℝ}

lemma shift_first (ha : F z = a) (hl : lab z = some true) :
    (a : WithBot ℝ) ≤ shiftArr (launchArr z F) (launchLab z F lab) (z-1) := by
  have h : launchLab z F lab z = some true := by simp [launchLab, hl]
  unfold shiftArr
  rw [sub_add_cancel, ite_eq_left h]
  refine le_max_of_le_right ?_
  simp only [launchArr, ite_true, ha]
  exact_mod_cast (by linarith : a ≤ a+1)

lemma shift_second (ha : F z = a) (hw : F (z+1) = w) (haw : a < w) (hl : lab (z+1) = some false) :
    (w : WithBot ℝ) ≤ shiftArr (launchArr z F) (launchLab z F lab) (z+1) := by
  have hn : ¬ F (z+1) < F z := by
    rw [ha, hw, WithBot.coe_lt_coe]
    exact haw.not_gt
  have h : launchLab z F lab (z+1) = some false := by simp [launchLab, hn, hl]
  unfold shiftArr
  rw [h]
  refine le_max_of_le_left ?_
  simp [launchArr, hw]

lemma shift_third (hw : F (z+1) = w) (hl : lab (z+1) = some false) :
    (w : WithBot ℝ) ≤ shiftArr (launchArr (z+1) F) (launchLab (z+1) F lab) (z+1) := by
  have h : launchLab (z+1) F lab (z+1) = some false := by simp [launchLab, hl]
  unfold shiftArr
  rw [h]
  refine le_max_of_le_left ?_
  simp only [launchArr, ite_true, hw]
  simp only [Option.some.injEq, Bool.false_eq_true, ite_false]
  exact_mod_cast (by linarith : w ≤ w+1)

lemma shift_fourth (ha : F z = a) (hw : F (z+1) = w) (haw : w < a) (hl : lab z = some true) :
    (a : WithBot ℝ) ≤ shiftArr (launchArr (z+1) F) (launchLab (z+1) F lab) (z-1) := by
  have hn : ¬ F z < F (z+1) := by
    rw [ha, hw, WithBot.coe_lt_coe]
    exact haw.not_gt
  have h : launchLab (z+1) F lab z = some true := by simp [launchLab, hn, hl]
  unfold shiftArr
  rw [sub_add_cancel, ite_eq_left h]
  refine le_max_of_le_right ?_
  simp [launchArr, ha]

end Arrays

variable {n : Counts} {b : Bits} {r hor : Time} {l : Ordered.Offers} {o : Cut} {L bp : ℝ}

lemma le_unbot {v : ℝ} {s : WithBot ℝ} (h : (v : WithBot ℝ) ≤ s) : v ≤ WithBot.unbotD 0 s := by
  cases s with
  | bot => exact absurd (le_bot_iff.mp h) WithBot.coe_ne_bot
  | coe q => exact WithBot.coe_le_coe.mp h

lemma gVal_ge (hn : good n) {x y : ℤ} {v : ℝ}
    (h : (v : WithBot ℝ) ≤ shiftArr (launchArr x (fArr n b r hor l bp))
      (launchLab x (fArr n b r hor l bp) (labAt n b r hor l bp)) y) :
    v + WithBot.unbotD 0 (hMax n b r y) ≤ gVal n b r hor l bp x := by
  have hy : hMax n b r y = ((WithBot.unbotD 0 (hMax n b r y) : ℝ) : WithBot ℝ) := by
    have h0 : hMax n b r y ≠ ⊥ := sMax_ne_bot_of_good (hor := r) hn y
    cases h1 : hMax n b r y with
    | bot => exact absurd h1 h0
    | coe q => rfl
  have h1 := (add_le_add_left h (hMax n b r y)).trans
    (le_csSup (gVal_range_finite hn r hor l bp x).bddAbove ⟨y, rfl⟩)
  rw [hy, ← WithBot.coe_add] at h1
  exact le_unbot h1

/-- The size of the scores at the cut. No price integrand beyond it. -/
def priceSpan (n : Counts) (b : Bits) (r hor : Time) (l : Ordered.Offers) (o : Cut) : ℝ :=
  |WithBot.unbotD 0 (dA n b r hor l o.2)| + |WithBot.unbotD 0 (dJ n b r hor l (o.2+1))| +
    |WithBot.unbotD 0 (hMax n b r (o.2-1))| + |WithBot.unbotD 0 (hMax n b r o.2)| +
    |WithBot.unbotD 0 (hMax n b r (o.2+1))|

lemma priceInt_nonneg : 0 ≤ priceInt n b r hor l o bp :=
  add_nonneg (le_max_right _ _) (le_max_right _ _)

lemma priceInt_le_ind (hn : good n) (hb : bp ∈ priceSet n b r hor l o) :
    priceInt n b r hor l o bp ≤
      (Icc (-priceSpan n b r hor l o) (priceSpan n b r hor l o)).indicator
        (fun _ => 4 * priceSpan n b r hor l o) bp := by
  obtain ⟨h1, h2, h3⟩ := hb
  obtain ⟨a, ha⟩ : ∃ a : ℝ, dA n b r hor l o.2 = a := by
    cases h : dA n b r hor l o.2 with
    | bot => rw [h] at h1; exact absurd h1 not_lt_bot
    | coe a => exact ⟨a, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j : ℝ, dJ n b r hor l (o.2+1) = j := by
    cases h : dJ n b r hor l (o.2+1) with
    | bot => rw [h, WithBot.bot_add] at h2; exact absurd h2 not_lt_bot
    | coe j => exact ⟨j, rfl⟩
  have hF : fArr n b r hor l bp o.2 = a := by
    unfold fArr
    rw [max_eq_left h1.le, ha]
  have hG : fArr n b r hor l bp (o.2+1) = ((j+bp : ℝ) : WithBot ℝ) := by
    unfold fArr
    rw [max_eq_right h2.le, hj, WithBot.coe_add]
  have hlA : labAt n b r hor l bp o.2 = some true := by
    simp [labAt, hF, h1.not_gt]
  have hlJ : labAt n b r hor l bp (o.2+1) = some false := by
    simp [labAt, hG, h2]
  have hu : uVal n b r hor l o bp = a := by simp [uVal, hF]
  have hw : wVal n b r hor l o bp = j+bp := by simp only [wVal, hG]; rfl
  have g1 := gVal_ge hn (shift_first hF hlA)
  have g3 := gVal_ge hn (shift_third hG hlJ)
  have hT : priceSpan n b r hor l o = |a| + |j| + |WithBot.unbotD 0 (hMax n b r (o.2-1))| +
      |WithBot.unbotD 0 (hMax n b r o.2)| + |WithBot.unbotD 0 (hMax n b r (o.2+1))| := by
    simp only [priceSpan, ha, hj]; rfl
  rw [hu, hw] at h3
  simp only [priceInt, czVal, cz1Val, hu, hw]
  generalize priceSpan n b r hor l o = T at hT ⊢
  have key : ∀ s t : ℝ, s ≤ 2*T → t ≤ 2*T → (bp ∉ Icc (-T) T → s ≤ 0 ∧ t ≤ 0) →
      max s 0 + max t 0 ≤ (Icc (-T) T).indicator (fun _ => 4*T) bp := by
    intro s t hs ht h0
    have hT0 : 0 ≤ T := by rw [hT]; positivity
    by_cases hm : bp ∈ Icc (-T) T
    · rw [indicator_of_mem hm]
      linarith [max_le hs (by linarith : (0:ℝ) ≤ 2*T), max_le ht (by linarith : (0:ℝ) ≤ 2*T)]
    · rw [indicator_of_notMem hm, max_eq_right (h0 hm).1, max_eq_right (h0 hm).2, add_zero]
  rcases lt_or_gt_of_ne h3 with h | h
  · have g2 := gVal_ge hn (shift_second hF hG h hlJ)
    rw [ite_eq_right (not_lt.mpr h.le), ite_eq_right (not_lt.mpr h.le), min_eq_left h.le]
    generalize WithBot.unbotD 0 (hMax n b r (o.2-1)) = p at *
    generalize WithBot.unbotD 0 (hMax n b r o.2) = q at *
    generalize WithBot.unbotD 0 (hMax n b r (o.2+1)) = s at *
    have ea := abs_le.mp (le_refl |a|)
    have ej := abs_le.mp (le_refl |j|)
    have ep := abs_le.mp (le_refl |p|)
    have eq := abs_le.mp (le_refl |q|)
    have es := abs_le.mp (le_refl |s|)
    refine key _ _ (by linarith) (by linarith) fun hm => ?_
    have hbT : T < bp := by
      by_contra hc
      exact hm ⟨by linarith, not_lt.mp hc⟩
    constructor <;> linarith
  · have g4 := gVal_ge hn (shift_fourth hF hG h hlA)
    rw [ite_eq_left h, ite_eq_left h, min_eq_right h.le]
    generalize WithBot.unbotD 0 (hMax n b r (o.2-1)) = p at *
    generalize WithBot.unbotD 0 (hMax n b r o.2) = q at *
    generalize WithBot.unbotD 0 (hMax n b r (o.2+1)) = s at *
    have ea := abs_le.mp (le_refl |a|)
    have ej := abs_le.mp (le_refl |j|)
    have ep := abs_le.mp (le_refl |p|)
    have eq := abs_le.mp (le_refl |q|)
    have es := abs_le.mp (le_refl |s|)
    refine key _ _ (by linarith) (by linarith) fun hm => ?_
    have hbT : bp < -T := by
      by_contra hc
      exact hm ⟨not_lt.mp hc, by linarith⟩
    constructor <;> linarith

lemma cappedInt_le : cappedInt n b r hor l o L bp ≤ priceInt n b r hor l o bp := by
  unfold cappedInt
  split_ifs
  · refine add_le_add ((min_le_right _ _).trans ?_) ((min_le_right _ _).trans ?_)
    · exact max_le_max (sub_le_sub_left (le_max_left _ _) _) le_rfl
    · exact max_le_max (sub_le_sub_left (le_max_left _ _) _) le_rfl
  · exact priceInt_nonneg

lemma price_section_meas (hn : good n) (t horReal : ℝ) (hhor : (hor : ℝ) = horReal)
    (hh : 0 ≤ horReal) :
    MeasurableSet (priceSet n b t.toNNReal hor l o) ∧
      Measurable (priceInt n b t.toNNReal hor l o) := by
  have hS := priceSet_measJ (X := ℝ) (N := fun _ => n) (B := fun _ => b) (rfun := fun _ => t)
    (bpf := id) (ofn := fun _ => o) (hor := hor) (S := univ) measurable_const measurable_const
    measurable_const measurable_id measurable_const horReal hhor hh l MeasurableSet.univ
    (fun _ _ => hn)
  have hP := priceIntMod (X := ℝ) (N := fun _ => n) (B := fun _ => b) (rfun := fun _ => t)
    (bpf := id) (ofn := fun _ => o) (S := univ) measurable_const measurable_const
    measurable_const measurable_id measurable_const hor horReal hhor hh l MeasurableSet.univ
    (fun _ _ => hn)
  refine ⟨by simpa using hS, ?_⟩
  have he : priceInt n b t.toNNReal hor l o = hP.val := funext fun x => hP.eq x (mem_univ x)
  rw [he]
  exact hP.meas

lemma priceInt_integrable (hn : good n) (t horReal : ℝ) (hhor : (hor : ℝ) = horReal)
    (hh : 0 ≤ horReal) :
    IntegrableOn (priceInt n b t.toNNReal hor l o) (priceSet n b t.toNNReal hor l o) := by
  obtain ⟨hS, hm⟩ := price_section_meas (b := b) (l := l) (o := o) hn t horReal hhor hh
  let T := priceSpan n b t.toNNReal hor l o
  have hi : Integrable ((Icc (-T) T).indicator fun _ : ℝ => 4*T) :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp))
  refine Integrable.mono' hi.integrableOn hm.aestronglyMeasurable ?_
  refine (ae_restrict_iff' hS).mpr (.of_forall fun x hx => ?_)
  rw [Real.norm_of_nonneg priceInt_nonneg]
  exact priceInt_le_ind hn hx

lemma capped_le_reg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Counts}
    {B : Ω → Bits} {α ζ g : ℝ} {W : ℕ → ℝ} {good : Set Ω} (hG : GoodSet P N B ζ good)
    (n : ℕ) (l : Ordered.Offers) (L : ℝ) (o : Cut) (ω : Ω) (hL : 0 < L) :
    ((priceFamily N B α W ζ g good).sample n l).capped L o ω ≤
      ((priceFamily N B α W ζ g good).sample n l).price o ω := by
  simp only [priceFamily]
  split_ifs with hω
  · have h0 : (0:ℝ) ≤ (n:ℝ) ^ (1+ζ) := Real.rpow_nonneg (Nat.cast_nonneg n) _
    have hn := hG.2.2.1 ω hω
    exact integral_mono_of_nonneg (.of_forall fun _ => cappedInt_nonneg hL)
      (priceInt_integrable hn _ _ (Real.coe_toNNReal _ h0) h0)
      (.of_forall fun _ => cappedInt_le)
  · exact le_rfl

end TetrominoDeposition.Exchange.PriceTable
