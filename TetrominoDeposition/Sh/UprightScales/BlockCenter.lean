/-
Le Chen. T:sh-order, I4a, following SQ1 Q4d. Uniform estimates around the mean at bounded
thresholds. Book, Chapter 20. Adapted from Sh/Scales/BlockCenter.lean for the upright bar
(move reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightScales.BlockWindow
public import TetrominoDeposition.Sh.UprightScales.BlockFraction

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

variable {X : Stage.{u} C c} {α W ε Q : ℝ} {m n q : ℕ}

lemma prefix_size (hr : X.active r) (ht : X.active t) (htr : t ≤ r) (hs : X.active s)
    (hw : X.w r ≤ m * X.w s) (ha : 0 < α) (he : 0 < ε)
    (hk : (q:ℝ) * 16 * (1/α + 2*m) / ε ≤ X.K)
    (hL : 0 ≤ X.L r) :
    (q:ℝ) * (8 * (1/(α*X.D r) + 1/(X.l t/2*X.w s)) * X.L r) ≤ ε/2 := by
  have hl := (Stage.ratio hr ht htr).2.2
  have hp : X.D r ≤ (m:ℝ) * (X.l t * X.w s) := by
    have h := mul_le_mul hl hw (Stage.width hr).le (Stage.slope ht).le
    rw [show X.l r * X.w r = X.D r from mul_div_cancel₀ _ (Stage.slope hr).ne'] at h
    exact h.trans_eq (by ring)
  have hd := Stage.pos hr
  have h₁ : 1/(X.l t/2*X.w s) ≤ 2*(m:ℝ)/X.D r := by
    rw [div_le_div_iff₀ (mul_pos (half_pos (Stage.slope ht)) (Stage.width hs)) hd]
    linarith only [hp]
  have h₂ : (q:ℝ) * (8 * (1/(α*X.D r) + 2*(m:ℝ)/X.D r) * X.L r) ≤ ε/2 := by
    rw [← div_div,← add_div]
    have he' := mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp hk) hL
    field_simp at he' ⊢
    linarith only [he',mul_le_mul_of_nonneg_right (Stage.fluct hr) (mul_pos ha he).le]
  exact le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add le_rfl h₁)
      (by norm_num : (0:ℝ) ≤ 8)) hL) (Nat.cast_nonneg q)) h₂

lemma short_time (hr : X.active r) (hC : 0 < C) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hD : X.D r ≤ W * r) (hnm : 2*C*n ≤ m)
    (he : 2*C*n*W ≤ (m:ℝ)^(1/8:ℝ)) (hms : X.active s)
    (hs : (s:ℝ) = (r:ℝ)/m) (hd : X.D r = (m:ℝ)^(1/8:ℝ) * X.D s) :
    C * (s + X.D s) ≤ ((r/(n:Time) : Time) : ℝ) := by
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have ha : 2*C*n*(s:ℝ) ≤ r := by
    rw [hs,← mul_div_assoc,div_le_iff₀ hm']
    linarith only [mul_le_mul_of_nonneg_right hnm (Stage.real_pos hr).le]
  have hb := mul_le_mul_of_nonneg_right he (Stage.pos hms).le
  rw [← hd] at hb
  have hi : 2*C*n*X.D s ≤ r := by
    apply le_of_mul_le_mul_right _ (Stage.pos hr)
    have he' := mul_le_mul_of_nonneg_left hD (show 0 ≤ 2*C*n*X.D s by
      have := Stage.pos hms; positivity)
    linarith only [he',mul_le_mul_of_nonneg_right hb (Stage.real_pos hr).le]
  rw [NNReal.coe_div,NNReal.coe_natCast,le_div_iff₀ hn']
  linarith only [ha,hi]

lemma center_bound (hc : 0 < c) (hC : 0 < C) (hW : 1 ≤ W) (ha : 0 < α)
    (he : 0 < ε) (hQ : 1 ≤ Q) :
    ∃ U : ℝ, 1 ≤ U ∧ ∀ X : Stage.{u} C c, ∀ r, X.active r →
      X.D r ≤ W * r → U ≤ X.K →
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → ∀ F, narrow F (Q*X.w r) →
      P.real (field N ⁻¹' high r (4*α*X.D r + Upright.Growth.mean P N r 0) F) ≤ ε := by
  obtain ⟨q,hq⟩ := exists_nat_ge Q
  have hq' : 1 ≤ q := by exact_mod_cast hQ.trans hq
  have hθ : (0:ℝ) < 1/8 := by norm_num
  obtain ⟨n,hn,hn₁,hn₂⟩ := ((eventually_ge_atTop 1).and
    ((fraction_increase hθ (1/α)).and
      (fraction_decay hθ (mul_pos hc ha) (half_pos he) ((q:ℝ)*C)))).exists
  obtain ⟨m,⟨hm,hm₁⟩,hm₂,hm₃⟩ := (((eventually_ge_atTop n).and
    (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2*C*n)))).and
    ((fraction_increase hθ (2*C*n*W)).and (fraction_increase hθ (C/α)))).exists
  let U := max (W*m) (((q*n:ℕ):ℝ)*16*(1/α+2*m)/ε)
  have hm' := hn.trans hm
  have hW' := zero_lt_one.trans_le hW
  refine ⟨U,(one_le_mul_of_one_le_of_one_le hW (show 1 ≤ (m:ℝ) by exact_mod_cast hm')).trans
    (le_max_left _ _),?_⟩
  intro X r hr hD hK Ω _ P _ N H F hF
  obtain ⟨hu,hk⟩ := max_le_iff.mp hK
  have hmr := le_of_mul_le_mul_left ((hu.trans (Stage.large hr)).trans hD) hW'
  obtain ⟨ht,htr,et,wt,_⟩ := fraction hr hn ((show (n:ℝ) ≤ m by exact_mod_cast hm).trans hmr)
  obtain ⟨hs,_,es,ws,_⟩ := fraction hr hm' hmr
  let z := α * (n:ℝ)^(1/8:ℝ)
  have hz : 1 ≤ z := (div_le_iff₀' ha).mp hn₁
  have hg (G : Finset ℤ) (hG : narrow G (X.w (r/n))) :=
    joined_window H ht hs htr
      (short_time hr hC hn hm' hD hm₁ hm₂ hs (by simp) es)
      hz (mul_pos ha (Stage.pos hr))
      (show α*X.D r + C*X.D (r/m) + z*X.D (r/n) + X.D (r/n)/2 ≤ 4*α*X.D r by
        have hj := mul_le_mul_of_nonneg_right ((div_le_iff₀' ha).mp hm₃) (Stage.pos hs).le
        rw [mul_assoc,← es] at hj
        have hh : z*X.D (r/n) = α*X.D r := by rw [et]; unfold z; ring
        linarith only [hh,hj,le_mul_of_one_le_left (Stage.pos ht).le hz,Stage.pos ht]) hG
  have hwidth : narrow F (((q*n:ℕ):ℝ)*X.w (r/n)) := by
    intro i hi j hj
    rw [Nat.cast_mul,mul_assoc]
    exact (hF i hi j hj).trans (mul_le_mul hq wt (Stage.width hr).le (Nat.cast_nonneg _))
  refine (spread_high (Stage.width ht) (one_le_mul_of_one_le_of_one_le hq' hn) hg hwidth).trans ?_
  have hL : 0 ≤ X.L r := by rw [← (X.V.laws _ P N H).2]; exact integral_nonneg fun _ => abs_nonneg _
  have hp := prefix_size hr ht htr hs ws ha he hk hL
  rw [mul_add]
  refine le_trans (add_le_add ?_ hp) (add_halves ε).le
  unfold z
  rw [Nat.cast_mul]
  refine le_trans (le_of_eq ?_) hn₂
  rw [neg_mul, ← mul_assoc c α]
  ring

end TetrominoDeposition.Sh.UprightScales.Mult
