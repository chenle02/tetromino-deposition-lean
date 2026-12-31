/-
Le Chen. Lower semicontinuity of means under the slope limit (I7, step (c)). A nonnegative
continuous local test whose time-averaged means along the slope profile converge to L has
ν-mean at most L: truncate at M, apply the SlopeLimit convergence, let M → ∞. Applied to q₀ −
(w(0)+u) and q₀ + (w(−1)+u), whose time-averaged means are X.speed u ∓ u, this gives E_ν q₀ ≤
X.speed u − |E_ν w(0)|. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Speed.SpeedRatio
public import TetrominoDeposition.Speed.SpatialAverage

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal

namespace TetrominoDeposition.Speed

open Graphical Cell Ages

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω} {u : ℝ} {ν : Measure (Profile ℝ)}

/-- Fatou for the slope limit: a nonnegative continuous local test. -/
theorem slope_lsc (hl : SlopeLimit X u ν) {f : Profile ℝ → ℝ} (hfc : Continuous f)
    (hf0 : ∀ P, 0 ≤ f P) {J : Finset ℤ} (hJ : ∀ P Q, EqOn P Q (J : Set ℤ) → f P = f Q)
    (hfi : ∀ t, 0 ≤ t → Integrable (fun ω => f (slopeProfile X u t ω)) X.law)
    (hgi : ∀ T, 0 ≤ T → IntegrableOn (fun t => ∫ ω, f (slopeProfile X u t ω) ∂X.law) (Icc 0 T))
    {L : ℝ} (hL : Tendsto (fun T : ℝ => (∫ t in Icc 0 T, ∫ ω, f (slopeProfile X u t ω) ∂X.law) / T)
      atTop (𝓝 L)) :
    Integrable f ν ∧ ∫ P, f P ∂ν ≤ L := by
  haveI := hl.1
  obtain ⟨T, hT0, hTt, hconv⟩ := hl.2.2
  -- the truncations
  have hM (M : ℕ) : ∫ P, min (f P) M ∂ν ≤ L := by
    have hc : Continuous fun P => min (f P) (M:ℝ) := hfc.min continuous_const
    have hb : ∃ C : ℝ, ∀ P, |min (f P) (M:ℝ)| ≤ C :=
      ⟨M, fun P => by
        rw [abs_of_nonneg (le_min (hf0 P) (Nat.cast_nonneg M))]; exact min_le_right _ _⟩
    have hj : ∃ J : Finset ℤ, ∀ P Q, EqOn P Q (J : Set ℤ) →
        min (f P) (M:ℝ) = min (f Q) (M:ℝ) := ⟨J, fun P Q h => by rw [hJ P Q h]⟩
    obtain ⟨hint, hlim⟩ := hconv _ hc hb hj
    refine le_of_tendsto_of_tendsto hlim (hL.comp hTt) (Eventually.of_forall fun n => ?_)
    simp only [Function.comp]
    refine div_le_div_of_nonneg_right ?_ (hT0 n).le
    refine setIntegral_mono_on (hint n) (hgi _ (hT0 n).le) measurableSet_Icc fun t ht => ?_
    refine integral_mono_of_nonneg
      (Eventually.of_forall fun ω => le_min (hf0 _) (Nat.cast_nonneg M)) (hfi t ht.1)
      (Eventually.of_forall fun ω => min_le_left _ _)
  -- monotone convergence
  have hmeas : Measurable f := hfc.measurable
  have hlim : ∫⁻ P, ENNReal.ofReal (f P) ∂ν ≤ ENNReal.ofReal L := by
    have hsup : ∫⁻ P, ENNReal.ofReal (f P) ∂ν =
        ⨆ M : ℕ, ∫⁻ P, ENNReal.ofReal (min (f P) M) ∂ν := by
      rw [← lintegral_iSup (f := fun (M : ℕ) P => ENNReal.ofReal (min (f P) M))
        (fun M => ENNReal.measurable_ofReal.comp (hmeas.min measurable_const))
        (fun M N hMN P => ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.2 hMN)))]
      congr 1
      funext P
      refine le_antisymm ?_ (iSup_le fun M => ENNReal.ofReal_le_ofReal (min_le_left _ _))
      obtain ⟨M, hM⟩ := exists_nat_ge (f P)
      exact le_iSup_of_le M (le_of_eq (by rw [min_eq_left hM]))
    rw [hsup]
    refine iSup_le fun M => ?_
    have hi : Integrable (fun P => min (f P) (M:ℝ)) ν :=
      Integrable.mono' (integrable_const (M:ℝ))
        (hmeas.min measurable_const).aestronglyMeasurable
        (Eventually.of_forall fun P => by
          rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hf0 P) (Nat.cast_nonneg M))]
          exact min_le_right _ _)
    rw [← ofReal_integral_eq_lintegral_ofReal hi
      (Eventually.of_forall fun P => le_min (hf0 P) (Nat.cast_nonneg M))]
    exact ENNReal.ofReal_le_ofReal (hM M)
  have hint : Integrable f ν :=
    ⟨hmeas.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall hf0)).2 (hlim.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hf0)
    hmeas.aestronglyMeasurable]
  have hL0 : 0 ≤ L := by
    have := (hM 0)
    have h0 : ∫ P, min (f P) ((0:ℕ):ℝ) ∂ν = 0 := by
      simp [min_eq_right (hf0 _)]
    linarith
  calc (∫⁻ P, ENNReal.ofReal (f P) ∂ν).toReal ≤ (ENNReal.ofReal L).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hlim
    _ = L := ENNReal.toReal_ofReal hL0

/-- The time-averaged mean of q₀ plus a constant c along the slope profile. -/
lemma avg_q0_tendsto (u c : ℝ) :
    Tendsto (fun T : ℝ =>
      (∫ t in Icc 0 T, ((∫ ω, q0 X u (slopeProfile X u t ω) ∂X.law) + c)) / T) atTop
      (𝓝 (X.speed u + c)) := by
  have h := ((mean_ratio_tendsto X u).sub
    ((tendsto_const_nhds (x := X.mean 0 u)).div_atTop tendsto_id)).add_const c
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  rw [integral_add (rate_q0_integrableOn X u hT.le) (integrableOn_const (by simp)),
    integral_rate_q0 X u hT.le, setIntegral_const]
  simp only [Measure.real, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hT.le, smul_eq_mul,
    id]
  field_simp

lemma q0_slope_integrable (u t : ℝ) (ht : 0 ≤ t) :
    Integrable (fun ω => q0 X u (slopeProfile X u t ω)) X.law := by
  by_contra h
  have := rate_q0 X u ht
  -- q₀ is bounded by d plus two absolute gradients, each integrable
  have hg (j : ℤ) : Integrable (fun ω => grad (slopeProfile X u t ω) j) X.law := by
    have e (ω : Ω) : grad (slopeProfile X u t ω) j = X.gradient 0 t u j ω - u :=
      grad_slopeProfile X u t ω j
    simp_rw [e]
    simp only [gradient_profile]
    exact ((((profile_integrable X u _ _).sub (profile_integrable X u _ _)).add
      (integrable_const _)).const_mul _).sub (integrable_const _)
  exact h (((integrable_const X.d).sup (((hg 0).add (integrable_const u)).sup
    (((hg (-1)).neg).sub (integrable_const u)))).congr
    (Eventually.of_forall fun ω => by simp [q0]))

/-- Step (c): E_ν q₀ ≤ X.speed u − |E_ν w(0)|. -/
theorem q0_le (hl : SlopeLimit X u ν) :
    Integrable (q0 X u) ν ∧
      ∫ P, q0 X u P ∂ν ≤ X.speed u - |∫ P, grad P 0 ∂ν| := by
  have := hl.1
  have hg0 := (slope_grad hl 0).1
  have hgm := (slope_grad hl (-1)).1
  have hgt (t : ℝ) (j : ℤ) : Integrable (fun ω => grad (slopeProfile X u t ω) j) X.law := by
    have e (ω : Ω) : grad (slopeProfile X u t ω) j = X.gradient 0 t u j ω - u :=
      grad_slopeProfile X u t ω j
    simp_rw [e]
    simp only [gradient_profile]
    exact ((((profile_integrable X u _ _).sub (profile_integrable X u _ _)).add
      (integrable_const _)).const_mul _).sub (integrable_const _)
  -- the two tests
  have h1 := slope_lsc hl (f := fun P => q0 X u P - (grad P 0 + u))
    ((q0_continuous X u).sub ((by unfold grad; fun_prop : Continuous fun P : Profile ℝ =>
      grad P 0).add continuous_const))
    (q0_sub_nonneg X u) (J := {-1, 0, 1})
    (fun P Q h => by
      rw [q0_local X u P Q h]
      have h1 : P 1 = Q 1 := h (by simp)
      have h0 : P 0 = Q 0 := h (by simp)
      simp only [grad]; norm_num; rw [h1, h0])
    (fun t ht => (q0_slope_integrable u t ht).sub ((hgt t 0).add (integrable_const u)))
    (fun T hT => by
      refine IntegrableOn.congr_fun ((rate_q0_integrableOn X u hT).sub
        (integrableOn_const (C := u) (by simp)))
        (fun t ht => ?_) measurableSet_Icc
      rw [integral_sub (f := fun ω => q0 X u (slopeProfile X u t ω))
          (g := fun ω => grad (slopeProfile X u t ω) 0 + u)
          (q0_slope_integrable u t ht.1) ((hgt t 0).add (integrable_const u)),
        integral_add (f := fun ω => grad (slopeProfile X u t ω) 0) (g := fun _ => u)
          (hgt t 0) (integrable_const u), integral_grad_slopeProfile]
      simp)
    (L := X.speed u + -u) (by
      refine (avg_q0_tendsto u (-u)).congr' ?_
      filter_upwards [eventually_gt_atTop 0] with T hT
      congr 1
      refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
      rw [integral_sub (f := fun ω => q0 X u (slopeProfile X u t ω))
          (g := fun ω => grad (slopeProfile X u t ω) 0 + u)
          (q0_slope_integrable u t ht.1) ((hgt t 0).add (integrable_const u)),
        integral_add (f := fun ω => grad (slopeProfile X u t ω) 0) (g := fun _ => u)
          (hgt t 0) (integrable_const u), integral_grad_slopeProfile]
      simp; ring)
  have h2 := slope_lsc hl (f := fun P => q0 X u P + (grad P (-1) + u))
    ((q0_continuous X u).add ((by unfold grad; fun_prop : Continuous fun P : Profile ℝ =>
      grad P (-1)).add continuous_const))
    (q0_add_nonneg X u) (J := {-1, 0, 1})
    (fun P Q h => by
      rw [q0_local X u P Q h]
      have hm : P (-1) = Q (-1) := h (by simp)
      have h0 : P 0 = Q 0 := h (by simp)
      simp only [grad]; norm_num; rw [hm, h0])
    (fun t ht => (q0_slope_integrable u t ht).add ((hgt t (-1)).add (integrable_const u)))
    (fun T hT => by
      refine IntegrableOn.congr_fun ((rate_q0_integrableOn X u hT).add
        (integrableOn_const (C := u) (by simp)))
        (fun t ht => ?_) measurableSet_Icc
      rw [integral_add (f := fun ω => q0 X u (slopeProfile X u t ω))
          (g := fun ω => grad (slopeProfile X u t ω) (-1) + u)
          (q0_slope_integrable u t ht.1) ((hgt t (-1)).add (integrable_const u)),
        integral_add (f := fun ω => grad (slopeProfile X u t ω) (-1)) (g := fun _ => u)
          (hgt t (-1)) (integrable_const u), integral_grad_slopeProfile]
      simp)
    (L := X.speed u + u) (by
      refine (avg_q0_tendsto u u).congr' ?_
      filter_upwards [eventually_gt_atTop 0] with T hT
      congr 1
      refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
      rw [integral_add (f := fun ω => q0 X u (slopeProfile X u t ω))
          (g := fun ω => grad (slopeProfile X u t ω) (-1) + u)
          (q0_slope_integrable u t ht.1) ((hgt t (-1)).add (integrable_const u)),
        integral_add (f := fun ω => grad (slopeProfile X u t ω) (-1)) (g := fun _ => u)
          (hgt t (-1)) (integrable_const u), integral_grad_slopeProfile]
      simp)
  -- assemble
  have hq : Integrable (q0 X u) ν :=
    (h1.1.add (hg0.add (integrable_const u))).congr
      (Eventually.of_forall fun P => by simp)
  have e1 := h1.2
  rw [integral_sub (f := q0 X u) (g := fun P => grad P 0 + u) hq (hg0.add (integrable_const u)),
    integral_add (f := fun P => grad P 0) (g := fun _ => u) hg0 (integrable_const u)] at e1
  have e2 := h2.2
  rw [integral_add (f := q0 X u) (g := fun P => grad P (-1) + u) hq (hgm.add (integrable_const u)),
    integral_add (f := fun P => grad P (-1)) (g := fun _ => u) hgm (integrable_const u)] at e2
  -- shift invariance: E w(−1) = E w(0)
  have hsh : ∫ P, grad P (-1) ∂ν = ∫ P, grad P 0 ∂ν := by
    have := integral_comp_preserving (shiftBy_preserving hl (-1))
      (F := fun P : Profile ℝ => grad P 0) hg0.aestronglyMeasurable
    rw [← this]
    refine integral_congr_ae (Eventually.of_forall fun P => ?_)
    simp only [Function.comp, grad, repin, shift]
    ring_nf
  rw [hsh] at e2
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at e1 e2
  refine ⟨hq, ?_⟩
  rcases abs_cases (∫ P, grad P 0 ∂ν) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith

end TetrominoDeposition.Speed
