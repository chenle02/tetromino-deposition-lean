/-
Le Chen. The edge chord, module 10 (paired flat winners), part 5: moments of the separation
step. The chosen start into a lies in the outward reach of a, whose two lengths are Poisson(α
r) (`outward_law`); so every moment of the offset Z − a, and of the separation step Δ = (Z_b −
b) − (Z_a − a), is at most a constant times r^k, uniformly in the horizon. By translation the
separation step has mean zero at each fixed tie rule (book Chapter 14).
-/
module

public import TetrominoDeposition.Cell.Edge.PairedChain

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Nat

namespace TetrominoDeposition.Cell.Edge

open Graphical
open Chord

/-! ### Moments of a Poisson variable with mean at most r -/

section Poisson

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The k-th moment of a Poisson(r₀) variable with r₀ ≤ r and 1 ≤ r is at most 8 k! r^k. -/
lemma pois_pow {X : Ω → ℕ} {r0 : ℝ≥0} (hX : HasLaw X (poissonMeasure r0) P) {r : ℝ}
    (hr : (r0 : ℝ) ≤ r) (h1 : 1 ≤ r) (k : ℕ) :
    Integrable (fun ω => (X ω : ℝ) ^ k) P ∧ ∫ ω, (X ω : ℝ) ^ k ∂P ≤ 8 * k ! * r ^ k := by
  have hr0 : 0 < r := by linarith
  obtain ⟨hi, he⟩ := pois_mgf hX (1 / r)
  have e : (fun ω => Real.exp ((X ω : ℝ) / r)) = fun ω => Real.exp (1 / r * X ω) := by
    funext ω; congr 1; ring
  have hiE : Integrable (fun ω => Real.exp ((X ω : ℝ) / r)) P := by rw [e]; exact hi
  have hE : ∫ ω, Real.exp ((X ω : ℝ) / r) ∂P ≤ 8 := by
    rw [e, he]
    have hpos : 0 ≤ Real.exp (1 / r) - 1 := by
      have := Real.add_one_le_exp (1 / r)
      have : 0 ≤ 1 / r := by positivity
      linarith
    have h2 : (r0 : ℝ) * (Real.exp (1 / r) - 1) ≤ r * (Real.exp (1 / r) - 1) :=
      mul_le_mul_of_nonneg_right hr hpos
    have h3 := exp_inv_le h1
    have h4 : 1 / r ≤ 1 := by rw [div_le_one hr0]; exact h1
    calc Real.exp (r0 * (Real.exp (1 / r) - 1)) ≤ Real.exp 2 :=
          Real.exp_le_exp.mpr (by linarith)
      _ ≤ 8 := exp_two_le
  have hf : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
  have hpt : ∀ ω, (X ω : ℝ) ^ k ≤ k ! * r ^ k * Real.exp ((X ω : ℝ) / r) := by
    intro ω
    have h := Real.pow_div_factorial_le_exp ((X ω : ℝ) / r) (by positivity) k
    rw [div_pow, div_div, div_le_iff₀ (by positivity)] at h
    calc (X ω : ℝ) ^ k ≤ Real.exp ((X ω : ℝ) / r) * (r ^ k * k !) := h
      _ = _ := by ring
  have hXm : AEStronglyMeasurable (fun ω => (X ω : ℝ) ^ k) P :=
    ((measurable_of_countable (fun n : ℕ => (n : ℝ) ^ k)).comp_aemeasurable
      hX.aemeasurable).aestronglyMeasurable
  have hint : Integrable (fun ω => (X ω : ℝ) ^ k) P :=
    (hiE.const_mul _).mono' hXm (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hpt ω)
  refine ⟨hint, ?_⟩
  calc ∫ ω, (X ω : ℝ) ^ k ∂P ≤ ∫ ω, k ! * r ^ k * Real.exp ((X ω : ℝ) / r) ∂P :=
        integral_mono hint (hiE.const_mul _) hpt
    _ = k ! * r ^ k * ∫ ω, Real.exp ((X ω : ℝ) / r) ∂P := integral_const_mul _ _
    _ ≤ k ! * r ^ k * 8 := by gcongr
    _ = 8 * k ! * r ^ k := by ring

end Poisson

/-! ### The offset of the chosen start -/

section Offset

variable {α : unitInterval} {ρ : Measure Film} [IsProbabilityMeasure ρ] {g : Film}

/-- The offset Z − a of the chosen start into a. -/
def off (c : Bool) (l : Time) (G : Film) (a : ℤ) : ℤ := tsel c l G a - a

lemma off_meas (c : Bool) (l : Time) (a : ℤ) : Measurable fun G => (off c l G a : ℝ) :=
  (measurable_of_countable fun z : ℤ => ((z - a : ℤ) : ℝ)).comp (tsel_meas c l a)

/-- The offset lies in the outward reach. -/
lemma off_le (hg : readyFilm g) (c : Bool) (l : Time) (a : ℤ) :
    |(off c l (early l g) a : ℝ)| ≤ (outward false (frames g) (flags g) 0 l a : ℝ) +
      (outward true (frames g) (flags g) 0 l a : ℝ) := by
  obtain ⟨hw, -⟩ := tsel_spec hg c l a
  obtain ⟨h1, h2⟩ := isWin_reach hg hw
  have h1' : (a : ℝ) - (outward false (frames g) (flags g) 0 l a : ℝ) ≤
      (tsel c l (early l g) a : ℝ) := by exact_mod_cast h1
  have h2' : (tsel c l (early l g) a : ℝ) ≤
      (a : ℝ) + (outward true (frames g) (flags g) 0 l a : ℝ) := by exact_mod_cast h2
  have n1 := Nat.cast_nonneg (α := ℝ) (outward false (frames g) (flags g) 0 l a)
  have n2 := Nat.cast_nonneg (α := ℝ) (outward true (frames g) (flags g) 0 l a)
  simp only [off, Int.cast_sub]
  rw [abs_le]
  constructor <;> linarith

lemma outward_mean_le (r : Time) : ((fraction α * (r - 0) : ℝ≥0) : ℝ) ≤ r := by
  simp only [tsub_zero, NNReal.coe_mul]
  exact mul_le_of_le_one_left r.2 α.2.2

/-- Every moment of the offset is at most 16 · 2^k k! r^k, for r ≥ 1. -/
theorem off_mom (hcρ : MarkedClocks α ρ frames flags) {r : Time} (h1 : 1 ≤ (r:ℝ)) (c : Bool)
    (a : ℤ) (k : ℕ) :
    Integrable (fun f => |(off c r (early r f) a : ℝ)| ^ k) ρ ∧
      ∫ f, |(off c r (early r f) a : ℝ)| ^ k ∂ρ ≤ 16 * 2 ^ k * k ! * r ^ k := by
  obtain ⟨iL, kL⟩ := pois_pow (outward_law hcρ (zero_le (a := r)) a false)
    (outward_mean_le r) h1 k
  obtain ⟨iR, kR⟩ := pois_pow (outward_law hcρ (zero_le (a := r)) a true)
    (outward_mean_le r) h1 k
  have ib := (iL.add iR).const_mul (2 ^ k)
  have hm : AEStronglyMeasurable (fun f => |(off c r (early r f) a : ℝ)| ^ k) ρ :=
    ((continuous_abs.measurable.comp ((off_meas c r a).comp (early_meas r))).pow_const
      k).aestronglyMeasurable
  have hpt : ∀ᵐ f ∂ρ, |(off c r (early r f) a : ℝ)| ^ k ≤
      2 ^ k * ((outward false (frames f) (flags f) 0 r a : ℝ) ^ k +
        (outward true (frames f) (flags f) 0 r a : ℝ) ^ k) := by
    filter_upwards [film_ready hcρ] with f hf
    have h := off_le hf c r a
    have n1 := Nat.cast_nonneg (α := ℝ) (outward false (frames f) (flags f) 0 r a)
    have n2 := Nat.cast_nonneg (α := ℝ) (outward true (frames f) (flags f) 0 r a)
    have h2 := abs_add_pow_le (outward false (frames f) (flags f) 0 r a : ℝ)
      (outward true (frames f) (flags f) 0 r a : ℝ) k
    rw [abs_of_nonneg (add_nonneg n1 n2), abs_of_nonneg n1, abs_of_nonneg n2] at h2
    exact (pow_le_pow_left₀ (abs_nonneg _) h k).trans h2
  have hint : Integrable (fun f => |(off c r (early r f) a : ℝ)| ^ k) ρ :=
    ib.mono' hm (by
      filter_upwards [hpt] with f h
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact h)
  refine ⟨hint, ?_⟩
  calc ∫ f, |(off c r (early r f) a : ℝ)| ^ k ∂ρ ≤
        ∫ f, 2 ^ k * ((outward false (frames f) (flags f) 0 r a : ℝ) ^ k +
          (outward true (frames f) (flags f) 0 r a : ℝ) ^ k) ∂ρ := integral_mono_ae hint ib hpt
    _ = 2 ^ k * ((∫ f, (outward false (frames f) (flags f) 0 r a : ℝ) ^ k ∂ρ) +
          ∫ f, (outward true (frames f) (flags f) 0 r a : ℝ) ^ k ∂ρ) := by
        rw [integral_const_mul, integral_add iL iR]
    _ ≤ 2 ^ k * (8 * k ! * r ^ k + 8 * k ! * r ^ k) := by gcongr
    _ = 16 * 2 ^ k * k ! * r ^ k := by ring

end Offset

/-! ### The separation step on the window law -/

section Step

variable {α : unitInterval} {ρ : Measure Film} [IsProbabilityMeasure ρ]

lemma dpos_eq (c : Bool) (l : Time) (G : Film) (a b : ℤ) :
    (dpos c l G a b : ℝ) = (off c l G b : ℝ) - (off c l G a : ℝ) := by
  simp only [dpos, off, Int.cast_sub]

lemma dpos_meas (c : Bool) (l : Time) (a b : ℤ) : Measurable fun G => (dpos c l G a b : ℝ) := by
  have e : (fun G => (dpos c l G a b : ℝ)) = fun G => (off c l G b : ℝ) - (off c l G a : ℝ) :=
    funext fun G => dpos_eq c l G a b
  rw [e]
  exact (off_meas c l b).sub (off_meas c l a)

/-- Every moment of the separation step under the window law is at most 32 · 4^k k! r^k,
for r ≥ 1, uniformly in the sites and the horizon. -/
theorem dpos_mom (hcρ : MarkedClocks α ρ frames flags) {r : Time} (h1 : 1 ≤ (r:ℝ)) (c : Bool)
    (a b : ℤ) (k : ℕ) :
    Integrable (fun G => |(dpos c r G a b : ℝ)| ^ k) (pastLaw ρ r) ∧
      ∫ G, |(dpos c r G a b : ℝ)| ^ k ∂(pastLaw ρ r) ≤ 32 * 4 ^ k * k ! * r ^ k := by
  have hm : Measurable fun G => |(dpos c r G a b : ℝ)| ^ k :=
    (continuous_abs.measurable.comp (dpos_meas c r a b)).pow_const k
  obtain ⟨ia, ka⟩ := off_mom hcρ h1 c a k
  obtain ⟨ib, kb⟩ := off_mom hcρ h1 c b k
  have ibd := (ib.add ia).const_mul (2 ^ k)
  have hpt : ∀ f, |(dpos c r (early r f) a b : ℝ)| ^ k ≤
      2 ^ k * (|(off c r (early r f) b : ℝ)| ^ k + |(off c r (early r f) a : ℝ)| ^ k) := by
    intro f
    rw [dpos_eq]
    have h := abs_add_pow_le (off c r (early r f) b : ℝ) (-(off c r (early r f) a : ℝ)) k
    rwa [← sub_eq_add_neg, abs_neg] at h
  have hint : Integrable (fun f => |(dpos c r (early r f) a b : ℝ)| ^ k) ρ :=
    ibd.mono' (hm.comp (early_meas r)).aestronglyMeasurable (ae_of_all _ fun f => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hpt f)
  refine ⟨(integrable_map_measure hm.aestronglyMeasurable (early_meas r).aemeasurable).2 hint,
    ?_⟩
  rw [pastLaw, integral_map (early_meas r).aemeasurable hm.aestronglyMeasurable]
  calc ∫ f, |(dpos c r (early r f) a b : ℝ)| ^ k ∂ρ ≤
        ∫ f, 2 ^ k * (|(off c r (early r f) b : ℝ)| ^ k +
          |(off c r (early r f) a : ℝ)| ^ k) ∂ρ := integral_mono hint ibd hpt
    _ = 2 ^ k * ((∫ f, |(off c r (early r f) b : ℝ)| ^ k ∂ρ) +
          ∫ f, |(off c r (early r f) a : ℝ)| ^ k ∂ρ) := by
        rw [integral_const_mul, integral_add ib ia]
    _ ≤ 2 ^ k * (16 * 2 ^ k * k ! * r ^ k + 16 * 2 ^ k * k ! * r ^ k) := by gcongr
    _ = 32 * 4 ^ k * k ! * r ^ k := by
        rw [show (4 : ℝ) ^ k = 2 ^ k * 2 ^ k by rw [← mul_pow]; norm_num]; ring

/-- The offset under the window law is integrable. -/
lemma off_int (hcρ : MarkedClocks α ρ frames flags) {r : Time} (h1 : 1 ≤ (r:ℝ)) (c : Bool)
    (a : ℤ) : Integrable (fun G => (off c r G a : ℝ)) (pastLaw ρ r) := by
  have h := (off_mom hcρ h1 c a 1).1
  simp only [pow_one] at h
  have h' : Integrable (fun f => (off c r (early r f) a : ℝ)) ρ :=
    (integrable_norm_iff ((off_meas c r a).comp (early_meas r)).aestronglyMeasurable).1
      (by simpa only [Real.norm_eq_abs, Function.comp_def] using h)
  exact (integrable_map_measure (off_meas c r a).aestronglyMeasurable
    (early_meas r).aemeasurable).2 h'

/-- The separation step has mean zero at each fixed tie rule (translation). -/
theorem dpos_mean (hcρ : MarkedClocks α ρ frames flags) {r : Time} (h1 : 1 ≤ (r:ℝ)) (c : Bool)
    (a b : ℤ) : ∫ G, (dpos c r G a b : ℝ) ∂(pastLaw ρ r) = 0 := by
  have hΨ : Measurable fun p : (ℤ × ℝ) × (ℤ × ℝ) => (p.1.1 : ℝ) :=
    (measurable_of_countable fun z : ℤ => (z : ℝ)).comp measurable_fst.fst
  have hs := law_shift hcρ c r (b - a) a a hΨ
  simp only [pic, add_sub_cancel] at hs
  have e : (fun G => (dpos c r G a b : ℝ)) = fun G => (off c r G b : ℝ) - (off c r G a : ℝ) :=
    funext fun G => dpos_eq c r G a b
  rw [e, integral_sub (off_int hcρ h1 c b) (off_int hcρ h1 c a)]
  have e2 : ∀ G, ((tsel c r G b - b : ℤ) : ℝ) = (off c r G b : ℝ) := fun G => rfl
  have e3 : ∀ G, ((tsel c r G a - a : ℤ) : ℝ) = (off c r G a : ℝ) := fun G => rfl
  simp only [e2, e3] at hs
  rw [hs, sub_self]

end Step

end TetrominoDeposition.Cell.Edge
