/-
Le Chen. The edge, module 17: a 160th moment of the flat scores with a
constant before the fraction. On the sticky clock the exponential moment and the bias of F1
have absolute constants; in physical units every size carries the factor 1/√α.
-/
module

public import TetrominoDeposition.Mix.Edge.Sizes
public import TetrominoDeposition.Mix.ScoreBias
public import TetrominoDeposition.Cell.Edge.MomentSum

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal Nat

namespace TetrominoDeposition.Mix.Edge

open Ages Graphical Cell Chord Cell.Edge

universe v

/-! ### The dictionary between the two clocks -/

section Clock

variable {S : Type*} [MeasurableSpace S]

/-- The flat score at the sticky age α t against the flat score over the physical duration t. -/
lemma dev_eq (X : Diagram S) (t : Time) (y : ℤ) (ω : S) :
    X.score 0 (X.α * t) 0 y ω - X.α * t * X.speed 0 =
      √(X.α : ℝ) * (flat X.N X.B t y ω - t * velocity X.law X.N (marks ∘ X.B) 0) := by
  have hd : 0 < √(X.α : ℝ) := X.d_pos
  have hq : √(X.α : ℝ) * √(X.α : ℝ) = X.α := Real.mul_self_sqrt X.pos.le
  have e1 : (X.α : ℝ) * t / X.α = t := mul_div_cancel_left₀ _ X.pos.ne'
  have e2 : scoreProfile X.N X.B (0 / X.d) ((X.α : ℝ) * t / X.α) ω y = flat X.N X.B t y ω := by
    rw [e1, zero_div]; simp only [scoreProfile, Real.toNNReal_coe]; rfl
  rw [score_site, e2]
  simp only [Diagram.speed, zero_div]
  have hs : X.d = √(X.α : ℝ) := rfl
  rw [hs]
  have e3 : (X.α : ℝ) * t * (velocity X.law X.N (marks ∘ X.B) 0 / √(X.α : ℝ)) =
      √(X.α : ℝ) * (t * velocity X.law X.N (marks ∘ X.B) 0) := by
    rw [mul_div_assoc', div_eq_iff hd.ne']
    linear_combination -(t * velocity X.law X.N (marks ∘ X.B) 0) * hq
  linear_combination -e3

/-- The sticky clock of a film with marked clocks. -/
def onFilm {α : unitInterval} {P : Measure Film} [IsProbabilityMeasure P]
    (hc : MarkedClocks α P frames flags) (hα : 0 < (α : ℝ)) : Diagram Film where
  α := α
  pos := hα
  law := P
  prob := inferInstance
  N := frames
  B := flags
  clocks := hc

end Clock

/-! ### The moment -/

/-- E|G_s(0,y) − s g(0)|^160 ≤ C (1 + s)^160 for every fraction and every site. -/
theorem dev_high : ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (s : ℝ),
    1 ≤ s → ∀ y : ℤ,
      Integrable (fun ω => |X.score 0 s 0 y ω - s * X.speed 0| ^ (2 * pe)) X.law ∧
      ∫ ω, |X.score 0 s 0 y ω - s * X.speed 0| ^ (2 * pe) ∂X.law ≤ C * (1 + s) ^ (2 * pe) := by
  obtain ⟨C₁, hC₁, hF⟩ := uniformScore.{v} 0 le_rfl
  obtain ⟨D, hDd⟩ : ∃ D, D = stickyGain 0 := ⟨_, rfl⟩
  have hD : 1 ≤ D := by rw [hDd]; exact gain_pos le_rfl
  refine ⟨2 ^ (2 * pe) * ((2 * pe) ! * (2 * D) ^ (2 * pe) * (2 * Real.exp 1) +
    C₁ ^ (2 * pe)), by positivity, fun S _ X s hs y => ?_⟩
  obtain ⟨-, hu, -⟩ := hF S X
  obtain ⟨-, hexp, -, hup, hbias⟩ := hu 0 (by simp)
  rw [← hDd] at hexp
  have hs0 : 0 ≤ s := by linarith
  obtain ⟨θ, hθd⟩ : ∃ θ : ℝ, θ = 1 / (2 * D * (1 + s)) := ⟨_, rfl⟩
  have hθ : 0 < θ := by rw [hθd]; positivity
  have hθle : |θ| ≤ 1 / (2 * D) := by
    rw [abs_of_pos hθ, hθd]
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    nlinarith
  have hθle' : |-θ| ≤ 1 / (2 * D) := by rw [abs_neg]; exact hθle
  obtain ⟨hi₁, hb₁⟩ := hexp s θ hs0 hθle y
  obtain ⟨hi₂, hb₂⟩ := hexp s (-θ) hs0 hθle' y
  have hone : (1 + D ^ 2) * θ ^ 2 * s ≤ 1 := by
    have e : (1 + D ^ 2) * θ ^ 2 * s = (1 + D ^ 2) * s / (4 * D ^ 2 * (1 + s) ^ 2) := by
      rw [hθd]; field_simp; ring
    rw [e, div_le_one (by positivity)]
    have h1 : 1 + D ^ 2 ≤ 4 * D ^ 2 := by nlinarith
    have h2 : s ≤ (1 + s) ^ 2 := by nlinarith
    exact mul_le_mul h1 h2 hs0 (by positivity)
  have hb₁' := hb₁.trans (Real.exp_le_exp.mpr hone)
  have hb₂' : (∫ ω, Real.exp (-θ * (X.score 0 s 0 y ω - X.mean s 0)) ∂X.law) ≤ Real.exp 1 := by
    rw [neg_sq] at hb₂; exact hb₂.trans (Real.exp_le_exp.mpr hone)
  have hbi : |X.mean s 0 - s * X.speed 0| ≤ C₁ * (1 + s) := by
    rw [abs_sub_comm, abs_of_nonneg (by linarith [hup s hs0])]
    refine (hbias s hs).trans (mul_le_mul_of_nonneg_left ?_ hC₁.le)
    rw [Real.sqrt_le_left (by linarith)]
    have hl : Real.log (2 + s) ≤ 1 + s := by
      have := Real.log_le_sub_one_of_pos (show 0 < 2 + s by linarith); linarith
    calc s * Real.log (2 + s) ≤ (1 + s) * (1 + s) :=
          mul_le_mul (by linarith) hl (Real.log_nonneg (by linarith)) (by linarith)
      _ = (1 + s) ^ 2 := by ring
  have hI : Integrable (fun ω => 2 ^ (2 * pe) * ((2 * pe) ! / θ ^ (2 * pe) *
      (Real.exp (θ * (X.score 0 s 0 y ω - X.mean s 0)) +
       Real.exp (-θ * (X.score 0 s 0 y ω - X.mean s 0))) +
      (C₁ * (1 + s)) ^ (2 * pe))) X.law :=
    ((hi₁.add hi₂).const_mul _ |>.add (integrable_const _)).const_mul _
  have hpt : ∀ ω, |X.score 0 s 0 y ω - s * X.speed 0| ^ (2 * pe) ≤
      2 ^ (2 * pe) * ((2 * pe) ! / θ ^ (2 * pe) *
      (Real.exp (θ * (X.score 0 s 0 y ω - X.mean s 0)) +
       Real.exp (-θ * (X.score 0 s 0 y ω - X.mean s 0))) +
      (C₁ * (1 + s)) ^ (2 * pe)) := fun ω => by
    have hsplit : X.score 0 s 0 y ω - s * X.speed 0 =
        (X.score 0 s 0 y ω - X.mean s 0) + (X.mean s 0 - s * X.speed 0) := by ring
    rw [hsplit]
    refine (abs_add_pow_le _ _ _).trans ?_
    gcongr
    exact abs_pow_le_exp hθ (2 * pe)
  have hms : AEMeasurable (fun ω => X.score 0 s 0 y ω) X.law := by
    have h := (Real.measurable_log.comp_aemeasurable hi₁.aestronglyMeasurable.aemeasurable)
    have h2 := (h.div_const θ).add_const (X.mean s 0)
    refine h2.congr (ae_of_all _ fun ω => ?_)
    simp only [Function.comp, Real.log_exp]
    field_simp; ring
  have hm : AEStronglyMeasurable (fun ω => |X.score 0 s 0 y ω - s * X.speed 0| ^ (2 * pe)) X.law :=
    ((continuous_abs.measurable.comp_aemeasurable
      (hms.sub_const _)).pow_const _).aestronglyMeasurable
  have hInt : Integrable (fun ω => |X.score 0 s 0 y ω - s * X.speed 0| ^ (2 * pe)) X.law :=
    hI.mono' hm (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (by positivity)]; exact hpt ω)
  refine ⟨hInt, (integral_mono hInt hI hpt).trans ?_⟩
  have hI' : Integrable (fun ω => (2 * pe) ! / θ ^ (2 * pe) *
      (Real.exp (θ * (X.score 0 s 0 y ω - X.mean s 0)) +
       Real.exp (-θ * (X.score 0 s 0 y ω - X.mean s 0)))) X.law := (hi₁.add hi₂).const_mul _
  rw [integral_const_mul, integral_add hI' (integrable_const _), integral_const_mul,
    integral_add hi₁ hi₂]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hθk : ((2 * pe) ! : ℝ) / θ ^ (2 * pe) =
      (2 * pe) ! * (2 * D) ^ (2 * pe) * (1 + s) ^ (2 * pe) := by
    rw [hθd, one_div, inv_pow, div_inv_eq_mul, mul_pow, mul_assoc]
  rw [hθk]
  have hsum := add_le_add hb₁' hb₂'
  have hk0 : (0:ℝ) ≤ (2 * pe) ! * (2 * D) ^ (2 * pe) * (1 + s) ^ (2 * pe) := by positivity
  have h1 := mul_le_mul_of_nonneg_left hsum hk0
  rw [mul_pow C₁]
  calc _ ≤ 2 ^ (2 * pe) * ((2 * pe) ! * (2 * D) ^ (2 * pe) * (1 + s) ^ (2 * pe) *
        (Real.exp 1 + Real.exp 1) + C₁ ^ (2 * pe) * (1 + s) ^ (2 * pe)) := by
        gcongr
    _ = _ := by ring

variable {α : unitInterval} {P : Measure Film}

/-- E(√α X_t)^160 ≤ C (2αt + 1)(1 + αt)^160, and the same for Y_t. -/
theorem size_high : ∃ C : ℝ, 0 ≤ C ∧ ∀ (α : unitInterval) (P : Measure Film)
    [IsProbabilityMeasure P], MarkedClocks α P frames flags → 0 < (α : ℝ) → ∀ t : Time,
    1 ≤ (α : ℝ) * t →
      (Integrable (fun f => (√(α : ℝ) * Xs P α t f) ^ (2 * pe)) P ∧
        ∫ f, (√(α : ℝ) * Xs P α t f) ^ (2 * pe) ∂P ≤
          C * (2 * (α * t) + 1) * (1 + α * t) ^ (2 * pe)) ∧
      (Integrable (fun f => (√(α : ℝ) * Ys P t f) ^ (2 * pe)) P ∧
        ∫ f, (√(α : ℝ) * Ys P t f) ^ (2 * pe) ∂P ≤
          C * (2 * (α * t) + 1) * (1 + α * t) ^ (2 * pe)) := by
  obtain ⟨C, hC, h⟩ := dev_high.{0}
  refine ⟨C, hC, fun α P _ hc hα t h1 => ?_⟩
  have hd := Real.sqrt_nonneg (α : ℝ)
  have hy : ∀ y : ℤ, Integrable (fun f => (√(α : ℝ) * |flat frames flags t y f - t * v0 P|) ^
      (2 * pe)) P ∧ ∫ f, (√(α : ℝ) * |flat frames flags t y f - t * v0 P|) ^ (2 * pe) ∂P ≤
        C * (1 + α * t) ^ (2 * pe) := fun y => by
    have e : (fun f => (√(α : ℝ) * |flat frames flags t y f - t * v0 P|) ^ (2 * pe)) =
        fun f => |(onFilm hc hα).score 0 (α * t) 0 y f - α * t * (onFilm hc hα).speed 0| ^
          (2 * pe) := by
      funext f
      have := dev_eq (onFilm hc hα) t y f
      rw [show ((onFilm hc hα).α : ℝ) = α from rfl] at this
      rw [this, abs_mul, abs_of_nonneg hd]
      rfl
    rw [e]
    exact h Film (onFilm hc hα) (α * t) h1 y
  have hS := integrable_finsetSum (sites (age α t)) fun y _ => (hy y).1
  have hsum : ∫ f, ∑ y ∈ sites (age α t), (√(α : ℝ) * |flat frames flags t y f - t * v0 P|) ^
      (2 * pe) ∂P ≤ C * (2 * (α * t) + 1) * (1 + α * t) ^ (2 * pe) := by
    rw [integral_finsetSum _ fun y _ => (hy y).1]
    have hcard := card_sites (age α t)
    rw [age_coe] at hcard
    calc _ ≤ ∑ _y ∈ sites (age α t), C * (1 + (α:ℝ) * t) ^ (2 * pe) :=
          sum_le_sum fun y _ => (hy y).2
      _ = (sites (age α t)).card * (C * (1 + (α:ℝ) * t) ^ (2 * pe)) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ (2 * ((α:ℝ) * t) + 1) * (C * (1 + (α:ℝ) * t) ^ (2 * pe)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = _ := by ring
  have key : ∀ Z : Film → ℝ, AEMeasurable Z P → (∀ f, 0 ≤ Z f) →
      (∀ f, ∃ y ∈ sites (age α t), Z f ≤ |flat frames flags t y f - t * v0 P|) →
      Integrable (fun f => (√(α : ℝ) * Z f) ^ (2 * pe)) P ∧
        ∫ f, (√(α : ℝ) * Z f) ^ (2 * pe) ∂P ≤
          C * (2 * (α * t) + 1) * (1 + α * t) ^ (2 * pe) := by
    intro Z hZ h0 hle
    have hpt : ∀ f, (√(α : ℝ) * Z f) ^ (2 * pe) ≤ ∑ y ∈ sites (age α t),
        (√(α : ℝ) * |flat frames flags t y f - t * v0 P|) ^ (2 * pe) := fun f => by
      obtain ⟨y, hy, hz⟩ := hle f
      have h0f := h0 f
      exact (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hz hd) _).trans
        (Finset.single_le_sum (f := fun y =>
          (√(α : ℝ) * |flat frames flags t y f - t * v0 P|) ^ (2 * pe))
          (fun _ _ => by positivity) hy)
    have hInt : Integrable (fun f => (√(α : ℝ) * Z f) ^ (2 * pe)) P :=
      hS.mono' ((hZ.const_mul _).pow_const _).aestronglyMeasurable (ae_of_all _ fun f => by
        have h0f := h0 f
        rw [Real.norm_of_nonneg (by positivity)]; exact hpt f)
    exact ⟨hInt, (integral_mono hInt hS hpt).trans hsum⟩
  have hm : ∀ y, AEMeasurable (flat frames flags t y) P := fun y => flat_aemeas hc t y
  refine ⟨key _ (aemeasurable_sup' _ fun y _ => ((hm y).sub_const _).max aemeasurable_const)
    (Xs_nonneg P α t) fun f => ?_, key _ (((hm 0).const_sub _).max aemeasurable_const)
    (Ys_nonneg P t) fun f => ⟨0, zero_mem_sites _, ?_⟩⟩
  · obtain ⟨y, hy, he⟩ := Finset.exists_mem_eq_sup' ⟨0, zero_mem_sites (age α t)⟩
      (fun y => max (flat frames flags t y f - t * v0 P) 0)
    refine ⟨y, hy, ?_⟩
    rw [Xs, he]
    exact max_le (le_abs_self _) (abs_nonneg _)
  · exact max_le (by rw [abs_sub_comm]; exact le_abs_self _) (abs_nonneg _)

/-- A bound for the sizes at sticky ages in [1, R], before the fraction. -/
theorem size_prior : ∃ G : ℝ → ℝ, (∀ R, 1 ≤ G R) ∧ ∀ (R : ℝ) (α : unitInterval)
    (P : Measure Film) [IsProbabilityMeasure P], MarkedClocks α P frames flags →
    0 < (α : ℝ) → ∀ t : Time, 1 ≤ (α : ℝ) * t → (α : ℝ) * t ≤ R →
      ∫ f, |Xs P α t f| ^ pe ∂P ≤ (G R / √(α : ℝ)) ^ pe ∧
        ∫ f, |Ys P t f| ^ pe ∂P ≤ (G R / √(α : ℝ)) ^ pe := by
  obtain ⟨C, hC, h⟩ := size_high
  refine ⟨fun R => 1 + C * (2 * |R| + 1) * (1 + |R|) ^ (2 * pe), fun R => ?_,
    fun R α P _ hc hα t h1 hR => ?_⟩
  · have : 0 ≤ C * (2 * |R| + 1) * (1 + |R|) ^ (2 * pe) := by positivity
    linarith
  have hd : 0 < √(α : ℝ) := Real.sqrt_pos.mpr hα
  obtain ⟨⟨iX, hX⟩, iY, hY⟩ := h α P hc hα t h1
  have hR' : (α:ℝ) * t ≤ |R| := hR.trans (le_abs_self R)
  set G := 1 + C * (2 * |R| + 1) * (1 + |R|) ^ (2 * pe) with hG
  have hG1 : 1 ≤ G := by
    have : 0 ≤ C * (2 * |R| + 1) * (1 + |R|) ^ (2 * pe) := by positivity
    linarith
  have hB : 1 + C * (2 * ((α:ℝ) * t) + 1) * (1 + (α:ℝ) * t) ^ (2 * pe) ≤ G := by
    rw [hG]; gcongr
  have key : ∀ Z : Film → ℝ, (∀ f, 0 ≤ Z f) →
      Integrable (fun f => (√(α : ℝ) * Z f) ^ (2 * pe)) P →
      ∫ f, (√(α : ℝ) * Z f) ^ (2 * pe) ∂P ≤
        C * (2 * (α * t) + 1) * (1 + α * t) ^ (2 * pe) →
      ∫ f, |Z f| ^ pe ∂P ≤ (G / √(α : ℝ)) ^ pe := by
    intro Z h0 hi hb
    have e : ∫ f, |Z f| ^ pe ∂P = (∫ f, (√(α : ℝ) * Z f) ^ pe ∂P) / √(α : ℝ) ^ pe := by
      rw [← integral_div]
      refine integral_congr_ae (ae_of_all _ fun f => ?_)
      simp only
      rw [abs_of_nonneg (h0 f), mul_pow]; field_simp
    rw [e, div_pow]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have h2 : ∫ f, (√(α : ℝ) * Z f) ^ pe ∂P ≤ ∫ f, (1 + (√(α : ℝ) * Z f) ^ (2 * pe)) ∂P :=
      integral_mono_of_nonneg (ae_of_all _ fun f => pow_nonneg (mul_nonneg hd.le (h0 f)) _)
        ((integrable_const _).add hi) (ae_of_all _ fun f =>
          pow_le_one_add_pow (mul_nonneg hd.le (h0 f)) (by norm_num [pe]))
    rw [integral_add (integrable_const _) hi] at h2
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h2
    have h3 : G ≤ G ^ pe := le_self_pow₀ hG1 (by norm_num [pe])
    linarith
  exact ⟨key _ (Xs_nonneg P α t) iX hX, key _ (Ys_nonneg P t) iY hY⟩

end TetrominoDeposition.Mix.Edge
