/- Le Chen. B2–B4. Separate the two early ranges uniformly in the exponent a. -/
module

public import TetrominoDeposition.Sh.CutMass.Motion.Scales
public import TetrominoDeposition.Sh.CutMass.Early.Reach
@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped Classical

namespace TetrominoDeposition.Sh.Cuts.Parts

open Graphical Shells Anchor Exchange
open Shells.Variables (Scales radius)

universe u


namespace Motion

variable {g : ℝ → ℝ} {S : Scales} {ε C₀ c₀ C D J p L n e : ℝ} {d : Data}

lemma exponent (hs : S.Physical g) (he : 0 < ε) (hd : d.Allowed S C₀ c₀)
    (ha : d.a ≤ eta S * ε / 2) : d.a ≤ S.a * min (ε/2) (1/2) := by
  have hη : eta S ≤ S.a := min_le_left _ _
  rcases le_total (ε/2) (1/2) with h|h
  · rw [min_eq_left h]; nlinarith
  rw [min_eq_right h]
  linarith [hd.2.2.2.1.2,hs.a_pos]

def window (e n : ℝ) := 2*n^(1-e)

lemma window_size (S : Scales) (he : 0 < e) (he' : e ≤ 1/2) :
    ∀ᶠ x : ℝ in atTop, S.t₀ ≤ x^(1-e) ∧ window e x ≤ x := by
  filter_upwards [(tendsto_rpow_atTop he).eventually_ge_atTop 2,
    (tendsto_rpow_atTop (show 0 < 1-e by linarith)).eventually_ge_atTop S.t₀,
    eventually_gt_atTop (0:ℝ)] with x hx ht hx'
  refine ⟨ht,(mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ x^(1-e))).trans_eq ?_⟩
  rw [← Real.rpow_add hx']; simp

lemma comparison (hs : S.Physical g) (he : 0 < e) (hC : 1 ≤ C) (hp : 1 ≤ p)
    (h₀ : 2 ≤ C₀) (hc : 0 < c₀) (hJ : 0 < J) :
    ∀ᶠ x : ℝ in atTop, S.t₀ ≤ x → S.t₀ ≤ window e x →
      ∀ a : ℝ, a ≤ S.a*e → ∀ l ∈ Icc (1:ℝ) ((J+2*C₀+3)*Real.log x),
      2 * (C * S.W (window e x) * l^p) + S.W (window e x) <
        c₀ * x^(-a) * S.W x := by
  let K := 2*(4:ℝ)^S.a*S.R^2
  have hR := zero_lt_one.trans_le hs.R_ge
  have hk : 0 < K := by unfold K; positivity
  filter_upwards [cutoff (C := (2*C+1)*K/c₀) (L := p) (mul_pos hs.a_pos he)
    (by positivity) (by linarith) h₀ hJ] with x hx
  intro ht hw a ha l hl
  have hx' := hs.t₀_ge.trans ht
  have hx₀ := zero_lt_one.trans_le hx'
  have hw₀ := zero_lt_one.trans_le (hs.t₀_ge.trans hw)
  have hw' : 0 < S.W (window e x) := pow_pos (hs.pos _ hw₀) 2
  have hp' := Real.one_le_rpow hl.1 (show 0 ≤ p by linarith)
  have hwid : x^(2*(S.a*e))*S.W (window e x) ≤ K * S.W x :=
    Early.width_early hs ht hw he
  have hc' := hx l hl
  rw [div_mul_eq_mul_div,div_lt_iff₀ hc] at hc'
  apply lt_of_mul_lt_mul_left _ hk.le
  calc
    _ ≤ ((2*C+1)*K*l^p)*S.W (window e x) := by
        nlinarith only [mul_nonneg (mul_nonneg hk.le hw'.le) (sub_nonneg.mpr hp')]
    _ < (x^(S.a*e)*c₀)*S.W (window e x) := mul_lt_mul_of_pos_right hc' hw'
    _ ≤ c₀*x^(-a) * (x^(2*(S.a*e))*S.W (window e x)) := by
        have h := Real.rpow_le_rpow_of_exponent_le hx' (show S.a*e ≤ -a+2*(S.a*e) by linarith)
        rw [Real.rpow_add hx₀] at h
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hc.le) hw'.le).trans_eq
          (by ring)
    _ ≤ c₀*x^(-a)*(K*S.W x) := mul_le_mul_of_nonneg_left hwid (by positivity)
    _ = _ := by ring

lemma face_time {t : ℝ} (ht : t ∈ Icc 0 (d.T : ℝ)) (e : Bool) :
    time (atLayer d t e) = t - d.T := by
  have h : t.toNNReal ≤ d.T := Real.toNNReal_le_iff_le_coe.mpr ht.2
  cases e <;> change -((d.T - t.toNNReal : Time) : ℝ) = _ <;>
    rw [NNReal.coe_sub h, Real.coe_toNNReal _ ht.1] <;> ring

lemma same_start {m : Counts} {A : Sources} {s : ℝ} {q : History} (hm : good m)
    (hq : d.nearWinner m A (slack d D) q) (h : slack d D ≤ S.B s) :
    ∀ r, path m (pre d.T) (post 0) r → r.start = q.start → pay r ≤ pay q + S.B s := by
  obtain ⟨_,v,⟨i,hi,rfl⟩,_,hv⟩ := hq
  intro r hr he
  have hle : A.offer i + pay r ≤ Vacancy.maximum m d.T A :=
    le_csSup (totals_finite hm A (pre d.T) (post 0)).bddAbove
      ⟨r,hr,i,he.trans hi,rfl⟩
  linarith

lemma good_event {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} (hN : Clocks P N) {E : Set Ω} (hE : MeasurableSet E)
    {b : ℝ} (hP : P.real Eᶜ ≤ b) :
    ∃ F : Set Ω, MeasurableSet F ∧ P.real Fᶜ ≤ b ∧
      ∀ ω ∈ F, good (N ω) ∧ ω ∈ E := by
  let B := {ω | ¬ good (N ω)}
  have hb : P B = 0 := ae_iff.mp (depth_and_good hN).2
  refine ⟨(toMeasurable P B)ᶜ ∩ E,(measurableSet_toMeasurable _ _).compl.inter hE,?_,
    fun ω h => ⟨Classical.byContradiction fun h' => h.1 (subset_toMeasurable P B h'),h.2⟩⟩
  rw [compl_inter, compl_compl]
  apply (measureReal_union_le _ _).trans
  have : P.real (toMeasurable P B) = 0 := by
    rw [Measure.real,measure_toMeasurable,hb,ENNReal.toReal_zero]
  rwa [this,zero_add]

end Motion

end TetrominoDeposition.Sh.Cuts.Parts
