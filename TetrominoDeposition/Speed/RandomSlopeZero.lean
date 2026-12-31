/-
Le Chen. The random slope vanishes (I7, step (e)). With g(x) = speed(u + x): speed u ≥ E g(A)
+ |E A| (lower semicontinuity and step (d)), E g(A) ≥ g(E A) (Jensen), and g(E A) ≥ speed u −
|E A| (the 1-Lipschitz bound). Equality throughout makes g affine near 0 unless E A = 0; then
the supporting line at 0 touches g at points of both signs unless A = 0 a.s. Either way an
interior affine piece contradicts NotInteriorAffine. The 1-Lipschitz bound enters as a
hypothesis here (statement I7L, SpeedLipschitzTarget). Book, Chapter 14, L:power-invariant,
the identification of the slope.
-/
module

public import TetrominoDeposition.Speed.FlatSpeed
public import TetrominoDeposition.Speed.SlopeLsc
public import TetrominoDeposition.Speed.StationaryGradientsInvariance
public import TetrominoDeposition.Cell.EvenVelocity
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.Integral

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal ENNReal

namespace TetrominoDeposition.Speed

open Graphical Cell Ages

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω} {u : ℝ} {ν : Measure (Profile ℝ)}

lemma speed_convex (X : Diagram Ω) : ConvexOn ℝ univ X.speed := by
  have hd0 := d_pos X
  have hv := cell_convex X.clocks
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have h := hv.2 (mem_univ (x / X.d)) (mem_univ (y / X.d)) ha hb hab
  simp only [smul_eq_mul] at h ⊢
  unfold Diagram.speed
  rw [show (a * x + b * y) / X.d = a * (x / X.d) + b * (y / X.d) by ring]
  generalize velocity X.law X.N (marks ∘ X.B) (a * (x / X.d) + b * (y / X.d)) = w at h ⊢
  generalize velocity X.law X.N (marks ∘ X.B) (x / X.d) = v1 at h ⊢
  generalize velocity X.law X.N (marks ∘ X.B) (y / X.d) = v2 at h ⊢
  have : w / X.d ≤ (a * v1 + b * v2) / X.d := div_le_div_of_nonneg_right h hd0.le
  have e : (a * v1 + b * v2) / X.d - X.drift = a * (v1 / X.d - X.drift) + b * (v2 / X.d - X.drift) := by
    field_simp
    linear_combination (X.drift * X.d) * hab
  linarith

/-- A supporting line of a convex function on ℝ at 0. -/
lemma convex_support {g : ℝ → ℝ} (hg : ConvexOn ℝ univ g) :
    ∃ c : ℝ, ∀ x, g 0 + c * x ≤ g x := by
  have h0 : (0:ℝ) ∈ interior (univ : Set ℝ) := by simp
  refine ⟨derivWithin g (Ioi 0) 0, fun x => ?_⟩
  rcases lt_trichotomy x 0 with hx | hx | hx
  · have h1 := ConvexOn.slope_le_leftDeriv_of_mem_interior hg (mem_univ x) h0 hx
    have h2 := ConvexOn.leftDeriv_le_rightDeriv_of_mem_interior hg h0
    rw [slope_def_field] at h1
    have h3 : (g 0 - g x) / (0 - x) ≤ derivWithin g (Ioi 0) 0 := h1.trans h2
    rw [div_le_iff₀ (by linarith)] at h3
    linarith
  · subst hx; simp
  · have h1 := ConvexOn.rightDeriv_le_slope_of_mem_interior hg h0 (mem_univ x) hx
    rw [slope_def_field, le_div_iff₀ (by linarith)] at h1
    linarith

/-- A convex function touching a line below it at points on both sides of 0 is
that line in between. -/
lemma affine_between {g : ℝ → ℝ} (hg : ConvexOn ℝ univ g) {b' b c : ℝ} (hb' : b' < 0)
    (hb : 0 < b) (hsub : ∀ x, g 0 + c * x ≤ g x) (e1 : g b' = g 0 + c * b')
    (e2 : g b = g 0 + c * b) : ∀ x ∈ Icc b' b, g x = g 0 + c * x := by
  intro x ⟨hx1, hx2⟩
  refine le_antisymm ?_ (hsub x)
  have hbb : 0 < b - b' := by linarith
  set l := (b - x) / (b - b')
  set m := (x - b') / (b - b')
  have hl : 0 ≤ l := div_nonneg (by linarith) hbb.le
  have hm : 0 ≤ m := div_nonneg (by linarith) hbb.le
  have hlm : l + m = 1 := by simp only [l, m]; field_simp; ring
  have hx : l • b' + m • b = x := by simp only [l, m, smul_eq_mul]; field_simp; ring
  have h := hg.2 (mem_univ b') (mem_univ b) hl hm hlm
  rw [hx, smul_eq_mul, smul_eq_mul, e1, e2] at h
  calc g x ≤ l * (g 0 + c * b') + m * (g 0 + c * b) := h
    _ = (l + m) * g 0 + c * (l * b' + m * b) := by ring
    _ = g 0 + c * x := by
        rw [hlm, one_mul]
        simp only [smul_eq_mul] at hx
        rw [hx]

/-- An affine piece of the tilted speed around 0 contradicts NotInteriorAffine. -/
lemma not_affine_piece (hna : NotInteriorAffine X.speed u) {b' b c : ℝ} (hb' : b' < 0)
    (hb : 0 < b) (h : ∀ x ∈ Icc b' b, X.speed (u + x) = X.speed (u + 0) + c * x) : False := by
  refine hna ⟨u + b', u + b, c, X.speed u - c * u, by linarith, by linarith, fun y hy => ?_⟩
  have := h (y - u) ⟨by linarith [hy.1], by linarith [hy.2]⟩
  rw [add_sub_cancel, add_zero] at this
  rw [this]
  ring

/-- The tilted speed g(x) = speed(u + x) is convex and continuous. -/
lemma tilted_convex (X : Diagram Ω) (u : ℝ) : ConvexOn ℝ univ (fun x => X.speed (u + x)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have h := (speed_convex X).2 (mem_univ (u + x)) (mem_univ (u + y)) ha hb hab
  simp only [smul_eq_mul] at h ⊢
  rw [show u + (a * x + b * y) = a * (u + x) + b * (u + y) by
    linear_combination (-u) * hab]
  exact h

lemma tilted_integrable [IsFiniteMeasure ν] (X : Diagram Ω) (u : ℝ) {A : Profile ℝ → ℝ} (hA : Integrable A ν) :
    Integrable (fun P => X.speed (u + A P)) ν := by
  have hd0 := d_pos X
  refine Integrable.mono' (g := fun P => |X.speed u| + 96 * Real.exp 1 / X.d ^ 2 * |A P|)
    ((integrable_const _).add (hA.abs.const_mul _))
    (((speed_cont X).comp (continuous_const.add continuous_id)).comp_aestronglyMeasurable
      hA.aestronglyMeasurable)
    (Eventually.of_forall fun P => ?_)
  rw [Real.norm_eq_abs]
  have h1 := speed_lip X (u + A P) u
  rw [show u + A P - u = A P by ring] at h1
  have h2 := abs_sub_abs_le_abs_sub (X.speed (u + A P)) (X.speed u)
  linarith

theorem slope_mean_zero (hl : SlopeLimit X u ν) (hna : NotInteriorAffine X.speed u)
    (hlip : ∀ x y, |X.speed x - X.speed y| ≤ |x - y|)
    {A : Profile ℝ → ℝ} (hA : Integrable A ν) (hmean : ∫ P, A P ∂ν = ∫ P, grad P 0 ∂ν)
    (hinv : (A ∘ shiftMap) =ᵐ[ν] A)
    (hfwd : Tendsto (fun n : ℕ => ∫ P, |(n:ℝ)⁻¹ * (P n - P 0) - A P| ∂ν) atTop (𝓝 0)) :
    ∫ P, A P ∂ν = 0 ∧ ∫ P, X.speed (u + A P) ∂ν = X.speed u := by
  have := hl.1
  set g : ℝ → ℝ := fun x => X.speed (u + x) with hgdef
  have hgc : ConvexOn ℝ univ g := tilted_convex X u
  have hgcont : Continuous g := (speed_cont X).comp (continuous_const.add continuous_id)
  have hgi : Integrable (fun P => g (A P)) ν := tilted_integrable X u hA
  have hq := (q0_le hl).2
  have hd := q0_eq_speed hl hA hinv hfwd
  have hqq : ∫ P, q0 X u P ∂ν = ∫ P, q0At X u 0 P ∂ν :=
    integral_congr_ae (Eventually.of_forall fun P => by simp [q0, q0At])
  rw [hqq, hd, ← hmean] at hq
  have hJ : g (∫ P, A P ∂ν) ≤ ∫ P, g (A P) ∂ν :=
    hgc.map_integral_le hgcont.continuousOn isClosed_univ
      (Eventually.of_forall fun _ => mem_univ _) hA hgi
  set a := ∫ P, A P ∂ν
  have hup (x : ℝ) : g x ≤ g 0 + |x| := by
    have := hlip (u + x) (u + 0)
    rw [show u + x - (u + 0) = x by ring] at this
    have h2 := le_abs_self (X.speed (u + x) - X.speed (u + 0))
    simp only [g]
    linarith
  have hLa : g 0 - |a| ≤ g a := by
    have := hlip (u + a) (u + 0)
    rw [show u + a - (u + 0) = a by ring] at this
    have h2 := neg_abs_le (X.speed (u + a) - X.speed (u + 0))
    simp only [g]
    linarith
  have hga : g a = g 0 - |a| := by
    simp only [g, add_zero] at hq hJ hLa ⊢
    linarith
  have ha : a = 0 := by
    by_contra hne
    obtain ⟨c, hsub⟩ := convex_support hgc
    have hc1 (x : ℝ) : c * x ≤ |x| := by linarith [hsub x, hup x]
    have hca : c * a = -|a| := by
      have h1 := hsub a
      have h2 := hc1 (-a)
      rw [abs_neg] at h2
      linarith
    have e1 : g a = g 0 + c * a := by rw [hga, hca]; ring
    have e2 : g (-a) = g 0 + c * (-a) := by
      refine le_antisymm ?_ (hsub (-a))
      have := hup (-a)
      rw [abs_neg] at this
      linarith
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · exact not_affine_piece hna hneg (by linarith)
        (affine_between hgc hneg (by linarith) hsub e1 e2)
    · exact not_affine_piece hna (by linarith : -a < 0) hpos
        (affine_between hgc (by linarith) hpos hsub e2 e1)
  refine ⟨ha, le_antisymm ?_ ?_⟩
  · have := hq
    rw [ha, abs_zero, sub_zero] at this
    exact this
  · have := hJ
    rw [ha] at this
    simpa only [g, add_zero] using this

/-- The random slope is zero. -/
theorem slope_zero (hl : SlopeLimit X u ν) (hna : NotInteriorAffine X.speed u)
    (hlip : ∀ x y, |X.speed x - X.speed y| ≤ |x - y|)
    {A : Profile ℝ → ℝ} (hA : Integrable A ν) (hmean : ∫ P, A P ∂ν = ∫ P, grad P 0 ∂ν)
    (hinv : (A ∘ shiftMap) =ᵐ[ν] A)
    (hfwd : Tendsto (fun n : ℕ => ∫ P, |(n:ℝ)⁻¹ * (P n - P 0) - A P| ∂ν) atTop (𝓝 0)) :
    A =ᵐ[ν] 0 := by
  have := hl.1
  obtain ⟨ha, hg⟩ := slope_mean_zero hl hna hlip hA hmean hinv hfwd
  set g : ℝ → ℝ := fun x => X.speed (u + x) with hgdef
  have hgc : ConvexOn ℝ univ g := tilted_convex X u
  have hgi : Integrable (fun P => g (A P)) ν := tilted_integrable X u hA
  obtain ⟨c, hsub⟩ := convex_support hgc
  set φ : Profile ℝ → ℝ := fun P => g (A P) - g 0 - c * A P
  have hφi : Integrable φ ν := (hgi.sub (integrable_const _)).sub (hA.const_mul c)
  have hφ0 : 0 ≤ φ := fun P => by have := hsub (A P); simp only [φ, Pi.zero_apply]; linarith
  have hφint : ∫ P, φ P ∂ν = 0 := by
    simp only [φ]
    rw [integral_sub (f := fun P => g (A P) - g 0) (g := fun P => c * A P)
      (hgi.sub (integrable_const _)) (hA.const_mul c),
      integral_sub (f := fun P => g (A P)) (g := fun _ => g 0) hgi (integrable_const _),
      integral_const_mul, ha, integral_const]
    simp only [g, add_zero] at hg ⊢
    simp [hg]
  have hφe : φ =ᵐ[ν] 0 := (integral_eq_zero_iff_of_nonneg hφ0 hφi).1 hφint
  -- a sign that A never takes on the zero set of φ would force A = 0
  have side (s : ℝ) (hs : s = 1 ∨ s = -1) : ¬ (A =ᵐ[ν] 0) → ∃ P, 0 < s * A P ∧ φ P = 0 := by
    intro hA0
    by_contra h
    push Not at h
    have hle : ∀ᵐ P ∂ν, s * A P ≤ 0 := by
      filter_upwards [hφe] with P hP
      by_contra hc
      exact h P (lt_of_not_ge hc) hP
    have hsA : Integrable (fun P => -(s * A P)) ν := (hA.const_mul s).neg
    have hint : ∫ P, -(s * A P) ∂ν = 0 := by
      rw [integral_neg, integral_const_mul, ha]; simp
    have := (integral_eq_zero_iff_of_nonneg_ae (hle.mono fun P h => by
      simp only [Pi.zero_apply]; linarith) hsA).1 hint
    refine hA0 (this.mono fun P h => ?_)
    simp only [Pi.zero_apply, neg_eq_zero, mul_eq_zero] at h ⊢
    rcases h with h | h
    · rcases hs with hs | hs <;> rw [hs] at h <;> norm_num at h
    · exact h
  by_contra hA0
  obtain ⟨P1, h1, e1⟩ := side 1 (.inl rfl) hA0
  obtain ⟨P2, h2, e2⟩ := side (-1) (.inr rfl) hA0
  rw [one_mul] at h1
  have h2' : A P2 < 0 := by linarith
  have eq1 : g (A P1) = g 0 + c * A P1 := by simp only [φ] at e1; linarith
  have eq2 : g (A P2) = g 0 + c * A P2 := by simp only [φ] at e2; linarith
  exact not_affine_piece hna h2' h1 (affine_between hgc h2' h1 hsub eq2 eq1)

end TetrominoDeposition.Speed
