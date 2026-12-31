/-
Le Chen. P:sh-chord A2, Chapter 20, prescribed sites and many terminals. Consequences of A1 at
a single interior tilt. Adapted from Cell/TwoSites, CappedWidth, EnvelopeDuration and
DoubleEnvelope.
-/
module

public import TetrominoDeposition.Sh.ManyTarget
public import TetrominoDeposition.Cell.PrescribedClosure

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Link.Many

open Graphical Cell Cell.Chord

open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Marks} {μ : Measure Mark} {H : TailParameters}
  {n : Counts} {b : Marks} {t u l s d : Time} {x y z : ℤ}
  {v : ℝ → ℝ} {a w h X p e E c D q r m b₀ ν g T V B C L : ℝ}

lemma round_pair (hv : ConvexOn ℝ univ v) (hW : SlopeWidth) (hM : Margin v a ν c)
    (hw : |w| < a) (hs : 0 < (s:ℝ)) (he : a ≤ e) (X : ℝ) :
    ∃ y : ℤ, ∃ F : ℤ → ℤ, ∀ z : ℤ, (z:ℝ) ∈ Icc X (X+width v a s w e) →
      (F z = y ∨ F z = y+1) ∧ tiltLoss v a s ((z:ℝ)-F z) w ≤ e := by
  have ha := (abs_nonneg w).trans_lt hw
  have he' := ha.trans_le he
  have hD := (one_le_div ha).mpr he
  obtain ⟨hI,_,hL,_⟩ := hW v hv a w ν ha hw hM.right hM.left s e hs he'
  obtain ⟨y,hy⟩ := two_roundings (hD.trans hL) X
    (L:=sInf (allowed v a s w e))
  let F := fun z : ℤ => if tiltLoss v a s ((z:ℝ)-y) w ≤ e then y else y+1
  refine ⟨y,F,?_⟩
  intro z hz
  have h := hy z hz
  simp only [width,add_sub_cancel] at h
  simp only [← hI,loss_iff hv ha] at h
  unfold F
  split
  · next hl => exact ⟨.inl rfl,hl⟩
  next hl => exact ⟨.inr rfl,h.resolve_left hl⟩

lemma down {s x y : ℝ} (hv : ConvexOn ℝ univ v) (hW : SlopeWidth) (hM : Margin v a ν g)
    (hw : |w| < a) (hs : 0 < s) (hx : 0 < x) (hc : 0 < c) (hc' : c ≤ 1) (hy : c*x ≤ y) :
    c * lifted v a w s x ≤ lifted v a w (c*s) y := by
  have hspec := hW v hv a w ν ((abs_nonneg w).trans_lt hw) hw hM.right hM.left
  have h := (hspec _ _ (mul_pos hc hs) (mul_pos hc hx)).2.2.2.2.2.1 _ _ le_rfl hy
  rw [(hspec s x hs hx).2.2.2.2.1 c hc] at h
  unfold lifted
  rw [mul_max_of_nonneg _ _ hc.le,mul_one]
  exact max_le_max hc' h

lemma drop {P : TailParameters} {s x y : ℝ} (hP : P.Valid) (hv : ConvexOn ℝ univ v)
    (hW : SlopeWidth) (hM : Margin v a ν g) (hw : |w| < a) (hs : 1 ≤ s) (hx : 0 < x)
    (hc : 0 < c) (hc' : c ≤ 1) (hy : c*x ≤ y) :
    c^((1:ℝ)/2+P.δ+P.ε)*envelope P v a w s x ≤ envelope P v a w (c*s) y := by
  have ht := zero_lt_one.trans_le hs
  have hl := (amplitude_change hP hw ht hc hc').1
  have hr := down hv hW hM hw ht hx hc hc' hy
  have hp := zero_le_one.trans (lifted_one v a w s x)
  have hf := Real.rpow_le_rpow (mul_nonneg hc.le hp) hr hP.hε.le
  have h₁ := zero_le_one.trans (amplitude_ge hP hw hs)
  have h₂ := (mul_nonneg (Real.rpow_pos_of_pos hc _).le h₁).trans hl
  have hh := mul_le_mul hl hf (Real.rpow_nonneg (mul_nonneg hc.le hp) _) h₂
  rw [Real.mul_rpow hc.le hp] at hh
  simp only [envelope_form]
  rw [Real.rpow_add hc]
  linarith

lemma double_cost (hH : H.Valid) (hv : ConvexOn ℝ univ v)
    (hW : SlopeWidth) (hM : Margin v a ν g) (hw : |w| < a) (hs : 1 ≤ (s:ℝ)) (he : 0 < e) :
    envelope H v a w (s+s:Time) e ≤ 2 * envelope H v a w s e := by
  have ht : 1 ≤ ((s+s:Time):ℝ) := by rw [NNReal.coe_add]; linarith
  have h := drop hH hv hW hM hw ht he
    (by norm_num : (0:ℝ) < 1/2) (by norm_num) (by linarith : (1:ℝ)/2*e ≤ e)
  rw [show (1:ℝ)/2*((s+s:Time):ℝ) = (s:ℝ) by rw [NNReal.coe_add]; ring] at h
  have hk : (1:ℝ)/2 ≤ (1/2:ℝ)^((1:ℝ)/2+H.δ+H.ε) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge
      (by norm_num : (0:ℝ) < 1/2) (by norm_num) hH.room
  have h₀ := envelope_nonneg hH hw (zero_lt_one.trans_le ht) v e
  linarith only [(mul_le_mul_of_nonneg_right hk h₀).trans h]

end TetrominoDeposition.Sh.Link.Many
