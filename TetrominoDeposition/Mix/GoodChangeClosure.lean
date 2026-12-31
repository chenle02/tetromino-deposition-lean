/-
Le Chen. Proof of `GoodChangeSupply`, second part: the choice of the
gain, the length and the width, and the exponents. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.GoodChangeGiven

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Mix

open Graphical (Counts Time)
open Ages (Diagram)

lemma root_le {c r h : ℝ} (hc : 0 ≤ c) (hr : 0 < r) (h' : c ^ (1/r) ≤ h) : c ≤ h ^ r := by
  have := Real.rpow_le_rpow (Real.rpow_nonneg hc _) h' hr.le
  rwa [← Real.rpow_mul hc, one_div, inv_mul_cancel₀ hr.ne', Real.rpow_one] at this

/-- A multiple of l₀ at which the gain b earns between 10^10 h and twice as much. -/
lemma choose_length {h b : ℝ} {l₀ : ℕ} (hb : 0 < b) (hb1 : b ≤ 1) (hh : 1 ≤ h) (h0 : 1 ≤ l₀)
    (hl : (l₀:ℝ) ≤ h) : ∃ m : ℕ, 10^10 * h ≤ b * ((m * l₀ : ℕ) : ℝ) ∧
      b * ((m * l₀ : ℕ) : ℝ) ≤ 2 * 10^10 * h ∧ h ≤ ((m * l₀ : ℕ) : ℝ) := by
  have h0' : (0:ℝ) < l₀ := by exact_mod_cast h0
  let x := 10^10 * h / b
  have hx : b * x = 10^10 * h := mul_div_cancel₀ _ hb.ne'
  have hx0 : 0 ≤ x := by positivity
  have lo : x ≤ ⌈x / l₀⌉₊ * l₀ := (div_le_iff₀ h0').mp (Nat.le_ceil _)
  have hi : (⌈x / l₀⌉₊ : ℝ) * l₀ ≤ x + l₀ := by
    have := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (div_nonneg hx0 h0'.le)).le h0'.le
    rwa [add_mul, div_mul_cancel₀ _ h0'.ne', one_mul] at this
  refine ⟨⌈x / l₀⌉₊,?_,?_,?_⟩ <;> push_cast
  · rw [← hx]; exact mul_le_mul_of_nonneg_left lo hb.le
  · have h1 := mul_le_mul_of_nonneg_left (hi.trans (add_le_add le_rfl hl)) hb.le
    rw [mul_add, hx] at h1
    nlinarith
  · refine le_trans ?_ lo
    rw [le_div_iff₀ hb]
    nlinarith

lemma exponents_room {z : ℝ} (hz : 10 ≤ z) :
    Real.exp (-(1.2 * z)) + Real.exp (-(1.3 * z)) ≤ Real.exp (-(1.1 * z)) := by
  have e (r : ℝ) : Real.exp (-(r * z)) = Real.exp (-(1.1 * z)) * Real.exp (-((r - 1.1) * z)) := by
    rw [← Real.exp_add]; ring_nf
  have h1 : Real.exp (-((1.2 - 1.1) * z)) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
  have h2 : Real.exp (-((1.3 - 1.1) * z)) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
  have h3 : Real.exp (-1) ≤ 1/2 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ two_pos (by linarith [Real.add_one_le_exp (1:ℝ)])
  rw [e 1.2, e 1.3]
  nlinarith [Real.exp_pos (-(1.1 * z))]

universe v

/-- One slab and one centre, with z = l I(b) ≥ 10. -/
theorem good_given {S : Type v} [MeasurableSpace S] (X : Diagram S) (x₀ : ℤ) (w : ℕ) (R : ℝ)
    (s l : Time) {b z : ℝ} (hz : 10 ≤ z)
    {F₁ : Set (closeSites x₀ w → Time → ℕ × ℝ)} {F₂ : Set (closeSites x₀ R → Time → ℕ × ℝ)}
    (m₁ : MeasurableSet F₁) (m₂ : MeasurableSet F₂)
    (p₁ : Real.exp (-(1.1 * z)) ≤ (fieldLaw X).real {p | fieldBox x₀ w s l p ∈ F₁})
    (p₂ : (fieldLaw X).real {p | fieldBox x₀ R s l p ∈ F₂} ≤ 3 * Real.exp (-(1.75 * z)))
    (good : ∀ᵐ p ∂fieldLaw X, fieldBox x₀ w s l p ∈ F₁ → fieldBox x₀ R s l p ∉ F₂ →
      GoodChange X.d p.1 p.2 s (s + l) x₀ w (X.speed 0) (b * l) (3 * (b * l))
        (0.995 * (b * l))) :
    ∃ G : Set (closeSites x₀ R → Time → ℕ × ℝ), MeasurableSet G ∧
      X.law.real {ω | boxInput (eClocks X) (sNoise X) (closeSites x₀ R) s (s + l) ω ∈ G} ≤
        3 * Real.exp (-(0.45 * z)) ∧
      ∀ᵐ ω ∂X.law, boxInput (eClocks X) (sNoise X) (closeSites x₀ R) s (s + l) ω ∉ G →
        ENNReal.ofReal (Real.exp (-(1.2 * z))) ≤
          X.law {ω' | ChangeWorks X s (s + l) x₀ w (b * l) ω ω'} := by
  have : IsProbabilityMeasure (fieldLaw X) :=
    (Measure.isProbabilityMeasure_map_iff (given_field_meas X).aemeasurable).mpr inferInstance
  obtain ⟨G,mG,hG,hw⟩ := given_old X x₀ w R s l m₁ m₂ (ENNReal.ofReal (Real.exp (-(1.3 * z))))
  refine ⟨G,mG,?_,?_⟩
  · have h1 := ENNReal.toReal_mono (measure_ne_top _ _) hG
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at h1
    have h2 := h1.trans p₂
    have e : 3 * Real.exp (-(1.75 * z)) =
        Real.exp (-(1.3 * z)) * (3 * Real.exp (-(0.45 * z))) := by
      rw [mul_left_comm, ← Real.exp_add]; ring_nf
    rw [e] at h2
    exact le_of_mul_le_mul_left h2 (Real.exp_pos _)
  · have hs : s ≤ s + l := le_self_add
    rw [← swapped_law X (closeSites x₀ w) hs] at good
    have g := Measure.ae_ae_of_ae_prod
      (ae_of_ae_map (swapped_meas X (closeSites x₀ w) s (s + l)).aemeasurable good)
    filter_upwards [hw,g] with ω h1 h2 hω
    have h3 := h1 hω
    have h4 : ENNReal.ofReal (Real.exp (-(1.2 * z))) + ENNReal.ofReal (Real.exp (-(1.3 * z))) ≤
        fieldLaw X {p | fieldBox x₀ w s l p ∈ F₁} := by
      rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le,
        ← ofReal_measureReal (measure_ne_top _ _)]
      exact ENNReal.ofReal_le_ofReal ((exponents_room hz).trans p₁)
    refine le_trans ((ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp (h4.trans h3))
      (measure_mono_ae ?_)
    filter_upwards [h2] with ω' h h'
    exact h h'.1 h'.2

/-- **Good changes** from the rate and `UniformReturn`, which is false: see Mix/GoodChangeEvery. -/
theorem goodChangeSupply : GoodChangeSupply.{v} := by
  rintro ⟨σ,a,C,y₀,hσ,hσ1,ha,hC,hy0,hy1,rate⟩ ⟨C',B,hC',hB,ret⟩
  refine ⟨1/8,by norm_num,fun γ hγ hγ1 w₀ hw₀ => ?_⟩
  have hη : 0 < γ * σ / 4 := by positivity
  let H : ℝ := max (max 1 ((1/y₀) ^ (1/(γ/4)))) (max (max (C' ^ (1/(1/4:ℝ)))
    (((C'+1)/w₀) ^ (1/(1/8:ℝ)))) ((1/a) ^ (1/(1/2:ℝ))))
  refine ⟨γ * σ / 4,B,max 3 (1.2 * (C * (2 * 10^10))),a,H,hη,by nlinarith,hB,
    le_trans (by norm_num) (le_max_left _ _),ha,(le_max_left _ _).trans (le_max_left _ _),
    fun S _ X h hh => ?_⟩
  have h1 : 1 ≤ h := ((le_max_left _ _).trans (le_max_left _ _)).trans hh
  have h0 : 0 < h := by linarith
  have k₁ : 1/y₀ ≤ h ^ (γ/4) := root_le (by positivity) (by positivity)
    (((le_max_right _ _).trans (le_max_left _ _)).trans hh)
  have k₂ : C' ≤ h ^ (1/4:ℝ) := root_le (by positivity) (by norm_num)
    ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hh)
  have k₃ : (C'+1)/w₀ ≤ h ^ (1/8:ℝ) := root_le (by positivity) (by norm_num)
    ((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hh)
  have k₄ : 1/a ≤ h ^ (1/2:ℝ) := root_le (by positivity) (by norm_num)
    (((le_max_right _ _).trans (le_max_right _ _)).trans hh)
  obtain ⟨-,-,-,-,bounds,double⟩ := rate S X
  have hy : 0 < h ^ (-(γ/4)) := Real.rpow_pos_of_pos h0 _
  have hyy : h ^ (-(γ/4)) ≤ y₀ := by
    rw [Real.rpow_neg h0.le]
    exact inv_le_of_inv_le₀ hy0 (by rwa [one_div] at k₁)
  obtain ⟨b,hb,hb',hd⟩ := double _ hy hyy
  have e4 : (h ^ (-(γ/4))) ^ 4 = h ^ (-γ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le]; congr 1; push_cast; ring
  rw [e4] at hb
  have b0 : 0 < b := (Real.rpow_pos_of_pos h0 _).trans_le hb
  have b2 : b ≤ 1/2 := (hb'.trans hyy).trans hy1
  have b1 : b ≤ 1 := by linarith
  obtain ⟨w,l₀,-,hl₀,hw,hl,ret⟩ := ret S X b b0 b2 hd
  -- C' b^(-6) is at most C' h^(3/4)
  have b6 : b ^ (-6:ℝ) ≤ h ^ (3/4:ℝ) := by
    calc b ^ (-6:ℝ) ≤ (h ^ (-γ)) ^ (-6:ℝ) :=
          Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos h0 _) hb (by norm_num)
      _ = h ^ (6*γ) := by rw [← Real.rpow_mul h0.le]; congr 1; ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
  have p34 : 0 < h ^ (3/4:ℝ) := Real.rpow_pos_of_pos h0 _
  have hC6 : C' * b ^ (-6:ℝ) ≤ h := by
    calc C' * b ^ (-6:ℝ) ≤ h ^ (1/4:ℝ) * h ^ (3/4:ℝ) :=
          mul_le_mul k₂ b6 (Real.rpow_nonneg b0.le _) (Real.rpow_nonneg h0.le _)
      _ = h := by rw [← Real.rpow_add h0]; norm_num
  obtain ⟨m,l1,l2,l3⟩ := choose_length b0 b1 h1 hl₀ (hl.trans hC6)
  have small : h ^ (7/8:ℝ) ≤ b * h := by
    calc h ^ (7/8:ℝ) ≤ h ^ (-γ + 1) := Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
      _ = h ^ (-γ) * h := by rw [Real.rpow_add h0, Real.rpow_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right hb h0.le
  let l : Time := ((m * l₀ : ℕ) : Time)
  have el : (l:ℝ) = ((m * l₀ : ℕ) : ℝ) := by simp [l]
  refine ⟨b,w,l,hb,b1,by rwa [el],by rwa [el],w.cast_nonneg,?_,fun s x₀ => ?_⟩
  · have one34 : 1 ≤ h ^ (3/4:ℝ) := Real.one_le_rpow h1 (by norm_num)
    have := mul_le_mul_of_nonneg_left b6 (by positivity : 0 ≤ C')
    calc (w:ℝ) + 1 ≤ (C'+1) * h ^ (3/4:ℝ) := by linarith
      _ ≤ (w₀ * h ^ (1/8:ℝ)) * h ^ (3/4:ℝ) :=
          mul_le_mul_of_nonneg_right ((div_le_iff₀' hw₀).mp k₃) p34.le
      _ = w₀ * h ^ (7/8:ℝ) := by rw [mul_assoc, ← Real.rpow_add h0]; norm_num
      _ ≤ w₀ * b * h := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left small hw₀.le
  obtain ⟨F₁,F₂,m₁,m₂,p₁,p₂,good⟩ := ret m (hC6.trans l3) s x₀
  obtain ⟨r1,r2⟩ := bounds b b0 b1
  let z := (l:ℝ) * stickyRate X b
  have l0 : (0:ℝ) ≤ l := l.2
  -- the exponent z is at least 10^10 a √h
  have sq : √h ≤ b * h := by
    rw [Real.sqrt_eq_rpow]
    exact (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)).trans small
  have zlow : 10^10 * (a * √h) ≤ z := by
    have q1 : (l:ℝ) * (a * b^2) ≤ z := mul_le_mul_of_nonneg_left r1 l0
    have q2 : a * b * (10^10 * h) ≤ a * b * (b * l) :=
      mul_le_mul_of_nonneg_left (by rwa [el]) (by positivity)
    have q3 := mul_le_mul_of_nonneg_left sq ha.le
    nlinarith
  have asq : 1 ≤ a * √h := by
    rw [Real.sqrt_eq_rpow]; exact (div_le_iff₀' ha).mp k₄
  have hz : 10 ≤ z := by nlinarith
  -- and at most a constant times h^(1-η)
  have zup : z ≤ C * (2 * 10^10) * h ^ (1 - γ * σ / 4) := by
    have q1 : z ≤ l * (C * b^(1+σ)) := mul_le_mul_of_nonneg_left r2 l0
    have q2 : b ^ (1+σ) = b * b ^ σ := by rw [Real.rpow_add b0, Real.rpow_one]
    have q3 : b ^ σ ≤ h ^ (-(γ * σ / 4)) := by
      refine (Real.rpow_le_rpow b0.le hb' hσ.le).trans_eq ?_
      rw [← Real.rpow_mul h0.le]; congr 1; ring
    have q4 : h ^ (1 - γ * σ / 4) = h * h ^ (-(γ * σ / 4)) := by
      rw [sub_eq_add_neg, Real.rpow_add h0, Real.rpow_one]
    calc z ≤ C * (b * l) * b ^ σ := by rw [q2] at q1; linarith
      _ ≤ C * (2 * 10^10 * h) * h ^ (-(γ * σ / 4)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (by rwa [el]) hC.le) q3
            (Real.rpow_nonneg b0.le _) (by positivity)
      _ = _ := by rw [q4]; ring
  have ez (r : ℝ) : r * l * stickyRate X b = r * z := by simp only [z]; ring
  rw [ez] at p₁ p₂
  obtain ⟨G,mG,hG,hw'⟩ := good_given X x₀ w (B * l) s l (b := b) hz m₁ m₂ p₁ p₂ (by
    filter_upwards [good] with p hp q₁ q₂
    obtain ⟨c,q,hr,hq⟩ := hp.1 q₁
    refine ⟨⟨c,q,hr,?_⟩,(hp.2 q₂).1,(hp.2 q₂).2⟩
    push_cast
    linarith)
  refine ⟨G,mG,hG.trans ?_,?_⟩
  · refine mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity)
    nlinarith
  · filter_upwards [hw'] with ω h hω
    refine le_trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)) (h hω)
    have p := Real.rpow_nonneg h0.le (1 - γ * σ / 4)
    have := mul_le_mul_of_nonneg_right (le_max_right 3 (1.2 * (C * (2 * 10^10)))) p
    linarith

end TetrominoDeposition.Mix
