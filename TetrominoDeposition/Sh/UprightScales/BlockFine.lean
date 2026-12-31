/-
Le Chen. T:sh-order, I4a, following SQ1 Q4d. Penalized block bounds at two levels of
precision. Book, Chapter 20. Adapted from Sh/Scales/BlockFine.lean for the upright bar (move
reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightScales.BlockIterate

public import TetrominoDeposition.Ages.FineTail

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

lemma spread_excess (I : AnchorLayer.{u}) (H : Clocks P N) (ht : Tails.{u} v r D l C c)
    (hd : 0 < D) (hl : 0 < l) {m : ℕ} (hm : 1 ≤ m) (hz : 1 ≤ z)
    (hF : narrow F ((m:ℝ)*(D/l))) :
    P.real (field N ⁻¹' excess r (z*D + r*v) l F) ≤ m*(C*Real.exp (-c*z)) := by
  let E (y : ℤ) := {ω | ∃ x : ℤ, let q := (field N ω y (initialWindow r)).1 (x-y)
                                 0 ≤ q ∧ z*D + r*v < q + l/2*|(x:ℝ)-y|}
  refine spread (div_pos hd hl) hm E ?_ F hF
  intro G hg
  rw [neg_mul]
  refine le_trans (mono_ae ?_) ((ht Ω P N H z hz).1 (↑G) ?_)
  · filter_upwards [(fields I H).1] with ω hn hω
    obtain ⟨y,hy,x,q,hq,hz'⟩ := (excess_zero hn r (z*D + r*v) l G).mp hω
    exact ⟨r,le_rfl,y,hy,x,q,by rwa [tsub_self],by linarith only [hz']⟩
  · intro i hi j hj
    exact abs_sub_le_iff.mpr ⟨hg i hi j hj,hg j hj i hi⟩

lemma full_block (hc : 0 < c) (hC : 0 < C) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {N : Ω → Counts} {r : Time} {v D l : ℝ},
      AnchorLayer.{u} → Clocks P N → Tails.{u} v r D l C c → 0 < D → 0 < l →
      Block P N r v (M*D) l := by
  obtain ⟨m,hm,he⟩ := spread_full_size hc hC
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  refine ⟨m,hm',?_⟩
  intro Ω _ P _ N r v D l I H ht hd hl z F hF
  rcases le_total z 1 with hz|hz
  · refine measureReal_le_one.trans ?_
    rw [← Real.exp_add,Real.one_le_exp_iff]
    linarith only [hz]
  rw [← mul_assoc]
  unfold narrow at hF
  rw [mul_div_assoc] at hF
  exact (spread_excess I H ht hd hl hm (one_le_mul_of_one_le_of_one_le hz hm') hF).trans (he z hz)

def Small (P : Measure Ω) (N : Ω → Counts) (r : Time) (μ D w b : ℝ) : Prop :=
  ∀ z : ℝ, 1 ≤ z → ∀ F : Finset ℤ, narrow F w →
    P.real (field N ⁻¹' high r (z*(b*D) + μ) F) ≤ Real.exp (-z)

/-- Apply the scalar split of Ages.FineTail to the upright bar. -/
lemma fine_block (hc : 0 < c) (hC : 0 < C) :
    ∃ Q : ℝ, 1 ≤ Q ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {N : Ω → Counts} {r : Time} {v D l b μ : ℝ},
      AnchorLayer.{u} → Clocks P N → Tails.{u} v r D l C c → 0 < D → 0 < l →
      0 < b → b ≤ 1 → 0 < r → (r:ℝ)*v - μ ≤ D →
      Small P N r μ D (Q*(D/l)) (b/2) → Block P N r (μ/r) (b*D) (l*b/Q) := by
  obtain ⟨m,hm,he⟩ := spread_full_size hc (by positivity : 0 < 8*C)
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  let Q := 8*(m:ℝ)
  have hQ : 4 ≤ Q := by unfold Q; linarith only [hm']
  have hQ' : 0 < Q := by linarith only [hQ]
  refine ⟨Q,by linarith only [hQ],?_⟩
  intro Ω _ P _ N r v D l b μ I H ht hd hl hb hb' hr hμ hs z F hF
  rcases le_total z 6 with hz|hz
  · refine measureReal_le_one.trans ?_
    rw [← Real.exp_add,Real.one_le_exp_iff]
    linarith only [hz]
  have hz' : 1 ≤ z := by linarith only [hz]
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  rw [show b*D/(l*b/Q) = Q*(D/l) by field_simp] at hF
  rw [mul_div_cancel₀ _ hr'.ne']
  have hF' : narrow F (((8*m:ℕ):ℝ)*(D/l)) := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using hF
  have hz₂ : 1 ≤ 2*z := by linarith only [hz]
  have hp := spread_excess I H ht hd hl (by omega : 1 ≤ 8*m)
    (one_le_mul_of_one_le_of_one_le hz₂ hm') hF'
  rw [Nat.cast_mul,Nat.cast_ofNat] at hp
  have hp' := hp.trans (le_trans (le_of_eq (show 8*(m:ℝ)*(C*Real.exp (-c*(2*z*m))) =
    (m:ℝ)*(8*C*Real.exp (-c*(2*z*m))) by ring)) (he (2*z) hz₂))
  refine le_trans (mono_ae ?_) ((measureReal_union_le _ _).trans
    ((add_le_add (hs z hz' F hF) hp').trans (fine_tail_exp hz)))
  filter_upwards [(fields I H).1] with ω hn hω
  obtain ⟨y,hy,x,q,hq,hq'⟩ := (excess_zero hn _ _ _ _).mp hω
  rcases fine_tail_split hQ hz' hd hb hb' hμ
      (show z*(b*D) < q-μ+(l*b/Q)/2*|(x:ℝ)-y| by linarith only [hq']) with h|h
  · have hu := (run_best (3/4) full hn (show (0 : Time) ≤ r from bot_le) 0 y).1 x q hq
    rw [Pi.zero_apply,zero_add,← flat_run hn] at hu
    exact .inl ⟨y,hy,by unfold field; linarith only [h,hu]⟩
  · refine .inr ((excess_zero hn _ _ _ _).mpr ⟨y,hy,x,q,hq,?_⟩)
    unfold Q at h
    linarith only [h]

end TetrominoDeposition.Sh.UprightScales.Mult
