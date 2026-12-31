/-
Le Chen. L:mix-double: the two covariances with the squared difference
are those of two restricted triples, up to errors below every power of the age. Book, Chapter
19.
-/
module

public import TetrominoDeposition.Mix.Double.Cases

@[expose] public section
noncomputable section

universe v

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Mix.Double

open Graphical (Profile good)

variable {lo hi : ℝ≥0} {γ e K : ℝ} {N : ℕ}

/-- The sample measure of a case. -/
abbrev Case.μ (i : Case.{v} lo hi γ e K N) : Measure (Profile ℝ × i.S) := i.ξ.prod i.X.law

/-- The restricted gain of the second interval, from the pinned profile at the middle age. -/
def lateGain (ε : ℝ) (i : Case.{v} lo hi γ e K N) (z : Profile ℝ × i.S) : ℝ :=
  nearGain i.X i.n (rad ε i) (mid i.X i.n z, record (later i.X i.n) z.2)

/-- The restricted gain of the first interval. -/
def freshGain (ε : ℝ) (i : Case.{v} lo hi γ e K N) (z : Profile ℝ × i.S) : ℝ :=
  nearGain i.X i.n (rad ε i) (z.1, record i.X z.2)

/-- The difference of the middle profile at the two endpoints. -/
def lateStep (ε : ℝ) (i : Case.{v} lo hi γ e K N) (z : Profile ℝ × i.S) : ℝ :=
  mid i.X i.n z (rad ε i) - mid i.X i.n z (-(rad ε i : ℤ))

/-- The difference of the walk at the two endpoints. -/
def freshStep (ε : ℝ) (i : Case.{v} lo hi γ e K N) (z : Profile ℝ × i.S) : ℝ :=
  z.1 (rad ε i) - z.1 (-(rad ε i : ℤ))

lemma lateGain_meas (ε : ℝ) (i : Case.{v} lo hi γ e K N) : Measurable (lateGain ε i) :=
  (nearGain_meas i.X i.n (rad ε i)).comp
    ((mid_meas i.X i.n).prodMk ((record_meas (later i.X i.n)).comp measurable_snd))

lemma freshGain_meas (ε : ℝ) (i : Case.{v} lo hi γ e K N) : Measurable (freshGain ε i) :=
  (nearGain_meas i.X i.n (rad ε i)).comp
    (measurable_fst.prodMk ((record_meas i.X).comp measurable_snd))

lemma good_case (i : Case.{v} lo hi γ e K N) :
    ∀ᵐ z ∂i.μ, good (i.X.N z.2) ∧ z.1 0 = 0 :=
  (Measure.quasiMeasurePreserving_snd.ae ((Displace.good_ae i.X).mono fun _ h => h.1)).and
    (Measure.quasiMeasurePreserving_fst.ae i.walk.1)

section Bounds

variable {U : ℕ → ℝ} {ε : ℝ} (hR : UniformRestriction.{v})
  (hξ : ∀ i : Case.{v} lo hi γ e K N, RoughBy U i.ξ) (he : 0 < ε)

include hR hξ he

lemma one_age (y : Case.{v} lo hi γ e K N → ℤ) :
    Growth (far.{v} lo hi γ e K N) Case.μ (size Case.n Case.A ε)
      (fun i => i.X.current i.n (y i)) :=
  (gain_growth hR hξ (fun i => i.n) y fun i => ⟨Nat.cast_nonneg _, by
    linarith [(Nat.cast_nonneg i.n : (0 : ℝ) ≤ i.n)]⟩).mono (below_scale he between)

lemma two_ages (y : Case.{v} lo hi γ e K N → ℤ) :
    Growth (far.{v} lo hi γ e K N) Case.μ (size Case.n Case.A ε)
      (fun i => i.X.current (2 * i.n) (y i)) :=
  (gain_growth hR hξ (fun i => 2 * i.n) y fun i => ⟨by positivity, le_rfl⟩).mono
    (below_scale he between)

omit hR in
lemma step_growth : Growth (far.{v} lo hi γ e K N) Case.μ (size Case.n Case.A ε) (freshStep ε) :=
  (site_growth hξ he (fun i => rad ε i) fun i => by simp).sub
    (site_growth hξ he (fun i => -(rad ε i : ℤ)) fun i => by simp)

omit hR hξ he in
lemma late_step (i : Case.{v} lo hi γ e K N) (z : Profile ℝ × i.S) :
    lateStep ε i z = freshStep ε i z +
      (i.X.current i.n (rad ε i) z - i.X.current i.n (-(rad ε i : ℤ)) z) := by
  simp only [lateStep, freshStep, mid, Ages.Diagram.current]
  ring

lemma late_step_growth :
    Growth (far.{v} lo hi γ e K N) Case.μ (size Case.n Case.A ε) (lateStep ε) :=
  ((step_growth hξ he).add ((one_age hR hξ he fun i => rad ε i).sub
    (one_age hR hξ he fun i => -(rad ε i : ℤ)))).congr fun i =>
      Eventually.of_forall fun z => (late_step i z).symm

/-- The loss of the second gain. -/
lemma late_loss {L : ℝ} (hL : 0 < L) : Growth (far.{v} lo hi γ e K N) Case.μ
    (fun i => (i.n : ℝ) ^ (-L)) (fun i z =>
      i.X.current (2 * i.n) 0 z - i.X.current i.n 0 z - lateGain ε i z) := by
  refine (loss_growth hR hξ he (wide_rad he) .path (fun i => 2 * i.n) (fun _ => 0)
    (fun i => ⟨by positivity, le_rfl⟩) hL).smaller (fun i =>
      (((Restrict.current_meas i.X _ _).sub (Restrict.current_meas i.X _ _)).sub
        (lateGain_meas ε i)).aemeasurable) fun i => ?_
  filter_upwards [good_case i] with z hz
  obtain ⟨h₀, h₁⟩ := second_loss (Nat.cast_nonneg i.n) (rad ε i) hz.1
  exact abs_le_abs_of_nonneg h₀ h₁

/-- The loss of the first gain. -/
lemma fresh_loss {L : ℝ} (hL : 0 < L) : Growth (far.{v} lo hi γ e K N) Case.μ
    (fun i => (i.n : ℝ) ^ (-L)) (fun i z => i.X.current i.n 0 z - freshGain ε i z) := by
  refine (loss_growth hR hξ he (wide_rad he) .start (fun i => i.n) (fun _ => 0)
    (fun i => ⟨Nat.cast_nonneg _, by linarith [(Nat.cast_nonneg i.n : (0 : ℝ) ≤ i.n)]⟩)
      hL).congr fun i => ?_
  filter_upwards [good_case i] with z hz
  exact (first_loss _ _ hz.1 hz.2).symm

lemma late_growth :
    Growth (far.{v} lo hi γ e K N) Case.μ (size Case.n Case.A ε) (lateGain ε) := by
  simpa only [sub_sub_cancel] using ((two_ages hR hξ he fun _ => 0).sub
    (one_age hR hξ he fun _ => 0)).sub
      ((late_loss hR hξ he one_pos).mono (below_power he between one_pos))

lemma fresh_growth :
    Growth (far.{v} lo hi γ e K N) Case.μ (size Case.n Case.A ε) (freshGain ε) := by
  simpa only [sub_sub_cancel] using (one_age hR hξ he fun _ => 0).sub
    ((fresh_loss hR hξ he one_pos).mono (below_power he between one_pos))

/-- The gains of the first interval at the endpoints cancel. -/
lemma endpoint_cancel : Negligible (far.{v} lo hi γ e K N) Case.n (fun i =>
    covariance (fun z => i.X.current (2 * i.n) 0 z - i.X.current i.n 0 z)
        (fun z => lateStep ε i z ^ 2) i.μ -
      covariance (fun z => i.X.current (2 * i.n) 0 z - i.X.current i.n 0 z)
        (fun z => freshStep ε i z ^ 2) i.μ) := by
  have loss (s : Case.{v} lo hi γ e K N → ℝ) (y : Case.{v} lo hi γ e K N → ℤ)
      (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 2 * i.n) (L : ℝ) (hL : 0 < L) :=
    loss_growth hR hξ he (wide_eighth he) .path s y hs hL
  have h₁ (i : Case.{v} lo hi γ e K N) : (0 : ℝ) ≤ i.n ∧ (i.n : ℝ) ≤ 2 * i.n :=
    ⟨Nat.cast_nonneg _, by linarith [(Nat.cast_nonneg i.n : (0 : ℝ) ≤ i.n)]⟩
  have h₂ (i : Case.{v} lo hi γ e K N) : (0 : ℝ) ≤ 2 * i.n ∧ (2 * i.n : ℝ) ≤ 2 * i.n :=
    ⟨by positivity, le_rfl⟩
  have hc : Growth (far.{v} lo hi γ e K N) Case.μ (size Case.n Case.A ε)
      (fun i z => innerStep (rad ε i) z.1) :=
    (site_growth hξ he (fun i => (rad ε i / 2 : ℕ)) fun i => by
      rw [abs_of_nonneg (by positivity)]; omega).sub
    (site_growth hξ he (fun i => -((rad ε i / 2 : ℕ) : ℤ)) fun i => by
      rw [abs_neg, abs_of_nonneg (by positivity)]; omega)
  have hsum (i : Case.{v} lo hi γ e K N) (z : Profile ℝ × i.S) :
      innerStep (rad ε i) z.1 + outerStep (rad ε i) z.1 = freshStep ε i z := by
    simp only [outerStep, freshStep]
    ring
  have hcut : ∀ᶠ i in far.{v} lo hi γ e K N,
      Integrable (cutGain i.X i.n (rad ε i) (rad ε i / 8)) i.μ := by
    have h := (one_age hR hξ he fun i => rad ε i).sub
      ((loss (fun i => i.n) (fun i => rad ε i) h₁ 1 one_pos).mono (below_power he between one_pos))
    exact h.second.mono fun i hi => hi.integrable one_le_two
  have h := far_cancel (μ := Case.μ) he between
    (G := fun i z => i.X.current (2 * i.n) 0 z - i.X.current i.n 0 z)
    (J := fun i z => i.X.current i.n (rad ε i) z - i.X.current i.n (-(rad ε i : ℤ)) z)
    (g := fun i => coreG i.X i.n (rad ε i)) (j := fun i => coreJ i.X i.n (rad ε i))
    (c := fun i z => innerStep (rad ε i) z.1) (o := fun i z => outerStep (rad ε i) z.1)
    ((two_ages hR hξ he fun _ => 0).sub (one_age hR hξ he fun _ => 0))
    ((one_age hR hξ he fun i => rad ε i).sub (one_age hR hξ he fun i => -(rad ε i : ℤ)))
    (by simpa only [hsum] using step_growth hξ he) hc
    (fun L hL => ((loss (fun i => 2 * i.n) (fun _ => 0) h₂ L hL).sub
      (loss (fun i => i.n) (fun _ => 0) h₁ L hL)).congr fun i =>
        Eventually.of_forall fun z => by
          simp only [coreG, cutGain]
          ring)
    (fun L hL => ((loss (fun i => i.n) (fun i => rad ε i) h₁ L hL).sub
      (loss (fun i => i.n) (fun i => -(rad ε i : ℤ)) h₁ L hL)).congr fun i =>
        Eventually.of_forall fun z => by
          simp only [coreJ, cutGain]
          ring)
    ((rad_two he).and hcut |>.mono fun i hi => separate i.walk hi.1 hi.2)
  simpa only [hsum, ← late_step] using h

/-- The change of the covariance over the second interval, in terms of the two triples. -/
theorem gains_compared : Negligible (far.{v} lo hi γ e K N) Case.n (fun i =>
    (squareCov i.X i.ξ (2 * i.n) (rad ε i) - 2 * squareCov i.X i.ξ i.n (rad ε i)) -
      (covariance (lateGain ε i) (fun z => lateStep ε i z ^ 2) i.μ -
        covariance (freshGain ε i) (fun z => freshStep ε i z ^ 2) i.μ)) := by
  have hG := (two_ages hR hξ he fun _ => 0).sub (one_age hR hξ he fun _ => 0)
  have h₁ := (endpoint_cancel hR hξ he).neg
  have h₂ := loss_error he between hG (late_step_growth hR hξ he)
    fun L hL => late_loss hR hξ he hL
  have h₃ := (loss_error he between (one_age hR hξ he fun _ => 0) (step_growth hξ he)
    fun L hL => fresh_loss hR hξ he hL).neg
  refine ((h₁.add h₂).add h₃).congr ?_
  filter_upwards [(two_ages hR hξ he fun _ => 0).second, (one_age hR hξ he fun _ => 0).second,
    (step_growth hξ he).fourth] with i a b c
  have hs := covariance_fun_sub_left a b c
  have e₁ : squareCov i.X i.ξ (2 * i.n) (rad ε i) =
      covariance (i.X.current (2 * i.n) 0) (fun z => freshStep ε i z ^ 2) i.μ := rfl
  have e₂ : squareCov i.X i.ξ i.n (rad ε i) =
      covariance (i.X.current i.n 0) (fun z => freshStep ε i z ^ 2) i.μ := rfl
  simp only [sub_sub_cancel]
  rw [e₁, e₂]
  linarith

end Bounds

end TetrominoDeposition.Mix.Double
