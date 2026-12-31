/-
Le Chen. Martingale differences on a product with exchangeable coordinates. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.LateUpper.Mix
public import TetrominoDeposition.Ring.FourthStep.Closure
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Ring.LateUpper

section Four

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}

lemma memLp_four_iff (hf : AEStronglyMeasurable f μ) :
    MemLp f 4 μ ↔ Integrable (fun x => (f x)^4) μ := by
  rw [← integrable_norm_rpow_iff hf (by norm_num) (by norm_num)]
  have e : (fun x => ‖f x‖ ^ (4 : ENNReal).toReal) = fun x => (f x)^4 := by
    funext x
    rw [show (4 : ENNReal).toReal = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      Real.norm_eq_abs, Even.pow_abs ⟨2, rfl⟩]
  rw [e]

lemma lpNorm_four (hf : MemLp f 4 μ) :
    lpNorm f 4 μ = (∫ x, (f x)^4 ∂μ) ^ (4 : ℝ)⁻¹ := by
  rw [← toReal_eLpNorm, hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  have e : (fun x => ‖f x‖ ^ (4 : ENNReal).toReal) = fun x => (f x)^4 := by
    funext x
    rw [show (4 : ENNReal).toReal = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      Real.norm_eq_abs, Even.pow_abs ⟨2, rfl⟩]
  rw [e, show (4 : ENNReal).toReal = 4 by norm_num, ENNReal.toReal_ofReal]
  exact Real.rpow_nonneg (integral_nonneg fun x => Even.pow_nonneg ⟨2, rfl⟩ _) _

lemma lpNorm_congr {g : α → ℝ} (h : f =ᵐ[μ] g) (p : ENNReal) : lpNorm f p μ = lpNorm g p μ := by
  rw [← toReal_eLpNorm, ← toReal_eLpNorm, eLpNorm_congr_ae h]

lemma young_four (a b : ℝ) : |a^3 * b| ≤ a^4 + b^4 := by
  have ha := abs_nonneg a
  have hb := abs_nonneg b
  rw [abs_mul, abs_pow, show a^4 = |a|^4 by rw [Even.pow_abs ⟨2, rfl⟩],
    show b^4 = |b|^4 by rw [Even.pow_abs ⟨2, rfl⟩]]
  rcases le_total |b| |a| with h | h
  · have : |a|^3 * |b| ≤ |a|^3 * |a| := mul_le_mul_of_nonneg_left h (pow_nonneg ha 3)
    nlinarith [pow_nonneg hb 4]
  · have : |a|^3 * |b| ≤ |b|^3 * |b| :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha h 3) hb
    nlinarith [pow_nonneg ha 4]

end Four

section Jensen

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- Integrating out the second coordinate does not raise the fourth norm. -/
lemma jensen_four {G : α × β → ℝ} (hG : MemLp G 4 (μ.prod ν)) :
    MemLp (fun a => ∫ b, G (a, b) ∂ν) 4 μ ∧
      lpNorm (fun a => ∫ b, G (a, b) ∂ν) 4 μ ≤ lpNorm G 4 (μ.prod ν) := by
  have hm : AEStronglyMeasurable (fun a => ∫ b, G (a, b) ∂ν) μ :=
    hG.aestronglyMeasurable.integral_prod_right'
  have h4 : Integrable (fun p => (G p)^4) (μ.prod ν) := (memLp_four_iff hG.aestronglyMeasurable).1 hG
  have h1 : Integrable G (μ.prod ν) := hG.integrable (by norm_num)
  have hpt : ∀ᵐ a ∂μ, (∫ b, G (a, b) ∂ν)^4 ≤ ∫ b, (G (a, b))^4 ∂ν := by
    filter_upwards [h1.prod_right_ae, h4.prod_right_ae] with a ha ha4
    exact (Even.convexOn_pow (𝕜 := ℝ) ⟨2, rfl⟩).map_integral_le
      (continuous_pow 4).continuousOn isClosed_univ (Filter.Eventually.of_forall fun _ => trivial)
      ha ha4
  have hY4 : Integrable (fun a => (∫ b, G (a, b) ∂ν)^4) μ := by
    refine h4.integral_prod_left.mono' (hm.pow 4) ?_
    filter_upwards [hpt] with a ha
    rw [Real.norm_eq_abs, abs_of_nonneg (Even.pow_nonneg ⟨2, rfl⟩ _)]
    exact ha
  have hY : MemLp (fun a => ∫ b, G (a, b) ∂ν) 4 μ := (memLp_four_iff hm).2 hY4
  refine ⟨hY, ?_⟩
  rw [lpNorm_four hY, lpNorm_four hG]
  refine Real.rpow_le_rpow (integral_nonneg fun _ => Even.pow_nonneg ⟨2, rfl⟩ _) ?_ (by norm_num)
  rw [integral_prod _ h4]
  exact integral_mono_ae hY4 h4.integral_prod_left hpt

end Jensen

variable {k : ℕ} {E : Type*} [MeasurableSpace E]

/-- Replacing coordinate i of w by that of x, after the cut at i+1. -/
def gap (F : (Fin k → E) → ℝ) (i : ℕ) (p : (Fin k → E) × (Fin k → E)) : ℝ :=
  F (mix (i + 1) p.1 p.2) - F (mix i p.1 p.2)

/-- The i-th martingale difference: integrate out the coordinates from i on. -/
def step (Q : Measure (Fin k → E)) (F : (Fin k → E) → ℝ) (i : ℕ) (w : Fin k → E) : ℝ :=
  ∫ x, gap F i (w, x) ∂Q

lemma step_congr (Q : Measure (Fin k → E)) (F : (Fin k → E) → ℝ) {i : ℕ}
    {w w' : Fin k → E} (h : ∀ j : Fin k, j.val < i + 1 → w j = w' j) :
    step Q F i w = step Q F i w' := by
  unfold step gap
  congr 1; funext x
  simp only
  rw [mix_congr h x, mix_congr (fun j hj => h j (Nat.lt_succ_of_lt hj)) x]

variable (Q : Measure (Fin k → E)) [IsProbabilityMeasure Q]
  (hσ : ∀ i : Fin k, MeasurePreserving (Intervals.swapAt i) (Q.prod Q) (Q.prod Q))
include hσ

/-- The differences add up to F minus its mean, almost surely. -/
lemma telescope {F : (Fin k → E) → ℝ} (hF : Integrable F Q) :
    ∀ᵐ w ∂Q, ∑ i ∈ Finset.range k, step Q F i w = F w - ∫ x, F x ∂Q := by
  have hi : ∀ i : ℕ, Integrable (fun p : (Fin k → E) × (Fin k → E) => F (mix i p.1 p.2))
      (Q.prod Q) := fun i =>
    ((mix_preserving Q hσ i).integrable_comp hF.aestronglyMeasurable).2 hF
  have hae : ∀ᵐ w ∂Q, ∀ i : ℕ, Integrable (fun x => F (mix i w x)) Q :=
    ae_all_iff.2 fun i => (hi i).prod_right_ae
  filter_upwards [hae] with w hw
  have e : ∀ i ∈ Finset.range k, step Q F i w =
      (∫ x, F (mix (i + 1) w x) ∂Q) - ∫ x, F (mix i w x) ∂Q := fun i _ =>
    integral_sub (hw (i + 1)) (hw i)
  rw [Finset.sum_congr rfl e,
    Finset.sum_range_sub (fun i => ∫ x, F (mix i w x) ∂Q) k]
  simp only [mix_of_le le_rfl, mix_zero, integral_const, probReal_univ, one_smul]

/-- A function of the coordinates below i is orthogonal to the i-th difference. -/
lemma orthogonal {F : (Fin k → E) → ℝ} (i : Fin k) (h : (Fin k → E) → ℝ)
    (hh : ∀ w w' : Fin k → E, (∀ j : Fin k, j.val < i.val → w j = w' j) → h w = h w')
    (hi : Integrable (fun p : (Fin k → E) × (Fin k → E) => h p.1 * gap F i p) (Q.prod Q)) :
    ∫ w, h w * step Q F i w ∂Q = 0 := by
  set Φ := fun p : (Fin k → E) × (Fin k → E) => h p.1 * gap F i p with hΦ
  have e1 : ∫ w, h w * step Q F i w ∂Q = ∫ p, Φ p ∂(Q.prod Q) := by
    rw [integral_prod _ hi]
    congr 1; funext w
    simp only [step, hΦ]
    exact (integral_const_mul (h w) _).symm
  have hneg : Φ ∘ Intervals.swapAt i = fun p => -Φ p := by
    funext p
    simp only [Function.comp, hΦ, gap]
    rw [hh _ p.1 (fun j hj => swapAt_fst_of_lt hj p), mix_swap, mix_swap']
    ring
  have e2 : ∫ p, Φ p ∂(Q.prod Q) = ∫ p, -Φ p ∂(Q.prod Q) := by
    have hm : AEStronglyMeasurable Φ (Measure.map (Intervals.swapAt i) (Q.prod Q)) := by
      rw [(hσ i).map_eq]; exact hi.aestronglyMeasurable
    rw [← hneg]
    conv_lhs => rw [← (hσ i).map_eq]
    exact integral_map (hσ i).measurable.aemeasurable hm
  rw [e1]
  rw [integral_neg] at e2
  linarith

/-- The fourth norm of F minus its mean, from the fourth norms of the
replacement gaps. -/
theorem doob {F : (Fin k → E) → ℝ} (hF : Integrable F Q) (c : ℝ)
    (hgap : ∀ i < k, MemLp (gap F i) 4 (Q.prod Q) ∧ lpNorm (gap F i) 4 (Q.prod Q) ≤ c) :
    MemLp (fun w => F w - ∫ x, F x ∂Q) 4 Q ∧
      lpNorm (fun w => F w - ∫ x, F x ∂Q) 4 Q ^ 2 ≤ 4 * k * c^2 := by
  have hY : ∀ i < k, MemLp (step Q F i) 4 Q ∧ lpNorm (step Q F i) 4 Q ≤ c := fun i hik =>
    let J := jensen_four (hgap i hik).1
    ⟨J.1, J.2.trans (hgap i hik).2⟩
  set S := fun i => ∑ j ∈ Finset.range i, step Q F j with hS
  have hSm : ∀ i ≤ k, MemLp (S i) 4 Q := fun i hik => by
    have := memLp_finsetSum (Finset.range i) (fun j hj =>
      (hY j (lt_of_lt_of_le (Finset.mem_range.1 hj) hik)).1)
    simpa [hS, Finset.sum_fn] using this
  have hdep : ∀ i : Fin k, ∀ w w' : Fin k → E, (∀ j : Fin k, j.val < i.val → w j = w' j) →
      (S i w)^3 = (S i w')^3 := by
    intro i w w' h
    congr 1
    simp only [hS, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j hj => step_congr Q F fun l hl => h l ?_
    have := Finset.mem_range.1 hj
    omega
  have horth : ∀ i < k, (∫ w, (S i w)^3 * step Q F i w ∂Q) = 0 := by
    intro i hik
    refine orthogonal Q hσ ⟨i, hik⟩ (fun w => (S i w)^3) (hdep ⟨i, hik⟩) ?_
    have hS4 : Integrable (fun p : (Fin k → E) × (Fin k → E) => (S i p.1)^4) (Q.prod Q) :=
      (measurePreserving_fst.integrable_comp
        ((hSm i hik.le).aestronglyMeasurable.pow 4)).2
        ((memLp_four_iff (hSm i hik.le).aestronglyMeasurable).1 (hSm i hik.le))
    have hG4 := (memLp_four_iff (hgap i hik).1.aestronglyMeasurable).1 (hgap i hik).1
    refine (hS4.add hG4).mono' ?_ ?_
    · exact (((hSm i hik.le).aestronglyMeasurable.comp_measurePreserving
        measurePreserving_fst).pow 3).mul (hgap i hik).1.aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun p => by
        simpa [Real.norm_eq_abs] using young_four (S i p.1) (gap F i p)
  have h4 := (fourthStep (Ω := Fin k → E) Q).2 k (step Q F) (fun i hi => (hY i hi).1) horth
  have hT := telescope Q hσ hF
  have hae : S k =ᵐ[Q] fun w => F w - ∫ x, F x ∂Q := by
    filter_upwards [hT] with w hw
    simpa [hS, Finset.sum_apply] using hw
  refine ⟨h4.1.ae_eq hae, ?_⟩
  rw [← lpNorm_congr hae]
  refine h4.2.trans ?_
  have : ∑ i ∈ Finset.range k, lpNorm (step Q F i) 4 Q ^ 2 ≤ ∑ _i ∈ Finset.range k, c^2 :=
    Finset.sum_le_sum fun i hi =>
      pow_le_pow_left₀ lpNorm_nonneg (hY i (Finset.mem_range.1 hi)).2 2
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
  linarith

end TetrominoDeposition.Ring.LateUpper
