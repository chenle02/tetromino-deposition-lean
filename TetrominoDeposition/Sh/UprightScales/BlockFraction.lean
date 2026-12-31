/-
Le Chen. T:sh-order, I4a, following SQ1 Q4d. Improve the large-threshold rate by
subdividing into equal pieces. Book, Chapter 20. Adapted from Sh/Scales/BlockFraction.lean for
the upright bar (move reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightScales.BlockStage

public import TetrominoDeposition.Ages.FractionDecay

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.UprightScales.Mult

open Graphical
open Cell hiding later

universe u

open TetrominoDeposition.Sh.UprightScales.Path Ages.Diagram

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {T t r s : Time} {v B l C c z V D h : ℝ} {F : Finset ℤ}

variable {n m : ℕ} {a b Q μ : ℝ} {X : Stage.{u} C c}

lemma fraction (hr : X.active r) (hn : 1 ≤ n) (hnr : (n:ℝ) ≤ r) :
    let t := r / (n:Time)
    X.active t ∧ t ≤ r ∧ X.D r = (n:ℝ)^(1/8:ℝ)*X.D t ∧ X.w r ≤ n * X.w t ∧ X.l r ≤ X.l t := by
  let t := r / (n:Time)
  have hn' : (1:Time) ≤ n := by exact_mod_cast hn
  have htr : t ≤ r := div_le_self (show 0 ≤ r from bot_le) hn'
  have ht : X.active t := ⟨(one_le_div (zero_lt_one.trans_le hn')).mpr
    (by exact_mod_cast hnr),htr.trans hr.2⟩
  have he : (r:ℝ)/t = n := by
    simp only [t,NNReal.coe_div,NNReal.coe_natCast,div_div_cancel₀ (Stage.real_pos hr).ne']
  obtain ⟨h₁,h₂,h₃⟩ := Stage.ratio hr ht htr
  rw [he] at h₁ h₂
  exact ⟨ht,htr,(div_eq_iff (Stage.pos ht).ne').mp h₁,h₂,h₃⟩

lemma spread_high (hw : 0 < a) (hm : 1 ≤ m)
    (h : ∀ G, narrow G a → P.real (field N ⁻¹' high r b G) ≤ D)
    (hF : narrow F (m*a)) : P.real (field N ⁻¹' high r b F) ≤ m*D :=
  spread hw hm (fun i => {ω | b < flat r i (field N ω)}) h F hF

lemma far (I : AnchorLayer.{u}) (H : Clocks P N)
    (ht : Block P N (r/(n:Time)) v B l) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hl : 0 < l) (hB : 0 < B) (hD : 0 < D)
    (hd : (r:ℝ)*v - μ ≤ D) (hb : 8*B ≤ b*D)
    (hz : 1 ≤ z) (hz' : 2 ≤ z*b) (he : (m:ℝ)*chainCost^n ≤ z)
    (hF : narrow F (m*(B/l))) :
    P.real (field N ⁻¹' high r (z*(b*D)+μ) F) ≤ Real.exp (-z) := by
  have hg (G : Finset ℤ) (hg : narrow G (B/l)) :
      P.real (field N ⁻¹' high r (z*(b*D)+μ) G) ≤ chainCost^n * Real.exp (-(4*z)/2) := by
    have h' := iterate_block I H ht hl hB n (4*z) G hg
    rw [mul_div_cancel₀ _ (Nat.cast_pos.mpr hn : 0 < (n:Time)).ne',
      NNReal.coe_div,NNReal.coe_natCast,mul_div_cancel₀ _ (Nat.cast_pos.mpr hn : 0 < (n:ℝ)).ne'] at h'
    refine le_trans (measureReal_mono ?_) h'
    rintro ω ⟨y,hy,hy'⟩
    refine ⟨y,hy,?_⟩
    linarith only [hy',hd,mul_le_mul_of_nonneg_left hb (zero_le_one.trans hz),
      mul_le_mul_of_nonneg_right hz' hD.le]
  refine (spread_high (div_pos hB hl) hm hg hF).trans ?_
  have hc := he.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp z))
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add,show z + -(4*z)/2 = -z by ring]

lemma large_threshold (hc : 0 < c) (hC : 0 < C) (hb : 0 < b) (hQ : 1 ≤ Q) :
    ∃ U Z : ℝ, 1 ≤ U ∧ 1 ≤ Z ∧ ∀ X : Stage.{u} C c, ∀ r, X.active r → U ≤ r →
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → ∀ z : ℝ, Z ≤ z →
      ∀ F, narrow F (Q*X.w r) →
      P.real (field N ⁻¹' high r (z*(b*X.D r) + Upright.Growth.mean P N r 0) F) ≤ Real.exp (-z) := by
  obtain ⟨M,hM,hfull⟩ := full_block.{u} hc hC
  obtain ⟨n,hn,hb'⟩ := ((eventually_ge_atTop 1).and
    (fraction_increase (by norm_num : (0:ℝ) < 1/8) (8*M/b))).exists
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  obtain ⟨m,hm⟩ := exists_nat_ge (Q*n)
  have hm' : 1 ≤ m := by exact_mod_cast (one_le_mul_of_one_le_of_one_le hQ hn').trans hm
  let Z := max 1 (max (2/b) ((m:ℝ)*chainCost^n))
  refine ⟨n,Z,hn',le_max_left _ _,?_⟩
  intro X r hr hU Ω _ P _ N H z hz F hF
  obtain ⟨ht,_,he,hw,_⟩ := fraction hr hn hU
  have hd := Stage.pos ht
  have hl := Stage.slope ht
  have ht' := hfull X.I.1 H (Stage.tails ht) hd hl
  obtain ⟨hz₀,hz₁,hz₂⟩ := (show 1 ≤ z ∧ 2/b ≤ z ∧ (m:ℝ)*chainCost^n ≤ z from
    by simpa only [Z,max_le_iff] using hz)
  refine far X.I.1 H ht' hn hm' hl (mul_pos (zero_lt_one.trans_le hM) hd)
    (Stage.pos hr) (Stage.deficit hr H) ?_ hz₀ ((div_le_iff₀ hb).mp hz₁) hz₂ ?_
  · rw [he]
    linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hb).mp hb') hd.le]
  intro i hi j hj
  refine (hF i hi j hj).trans ((mul_le_mul_of_nonneg_left hw (zero_le_one.trans hQ)).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul hm
    (div_le_div_of_nonneg_right (le_mul_of_one_le_left hd.le hM) hl.le)
    (div_pos hd hl).le (Nat.cast_nonneg _)

end TetrominoDeposition.Sh.UprightScales.Mult
