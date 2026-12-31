/-
Le Chen. T:sh-order, Q2 (E2 of P:sh-equilibrium). The mean gain of a law that the clocks keep.
It is finite, adds over times and so is linear in time. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Equilibrium.Replace

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Equilibrium

open Graphical Cell Speed Ages

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {ν : ProbabilityMeasure (Profile ℝ)} {B : ℝ≥0}

lemma mass_mean (h : ν ∈ Moderate B) (y : ℤ) (m : ℕ) :
    ∫⁻ p, ENNReal.ofReal (gradMass p y m) ∂(ν : Measure (Profile ℝ)) ≤ (2 * B : ℝ≥0∞) * m := by
  have hm (j : ℕ) : Measurable fun p : Profile ℝ =>
      ENNReal.ofReal |p (y - m + j + 1) - p (y - m + j)| := by fun_prop
  simp_rw [gradMass, ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _]
  rw [lintegral_finsetSum _ fun j _ => hm j]
  calc _ ≤ ∑ _j ∈ Finset.range (2 * m), (B : ℝ≥0∞) := Finset.sum_le_sum fun j _ => by
        refine le_trans (le_of_eq (lintegral_congr fun p => ?_)) (h.2 (y - m + j))
        rw [Real.eNorm_eq_ofReal_abs]
        rfl
    _ = _ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast; ring

omit [IsProbabilityMeasure P] in
lemma rise_measurable (hp : PathMaxima) (hc : Clocks P N) (t : Time) (i : ℤ) :
    Measurable fun z : Profile ℝ × Ω => flowOf (N z.2) z.1 t i - z.1 i :=
  ((flowAt_measurable hp t i).comp (measurable_fst.prodMk (hc.1.comp measurable_snd))).sub
    ((measurable_pi_apply i).comp measurable_fst)

/-- The gain at a site over a time is integrable. -/
theorem rise_integrable (hp : PathMaxima) (hc : Clocks P N) (h : ν ∈ Moderate B) (t : Time)
    (i : ℤ) : Integrable (fun z : Profile ℝ × Ω => flowOf (N z.2) z.1 t i - z.1 i)
      ((ν : Measure (Profile ℝ)).prod P) := by
  have hD := depth_law hc t i
  let R : Ω → ℕ := fun ω => depthAt (N ω) t i
  have hRa : AEMeasurable R P := hD.2.1
  let D := hRa.mk R
  have hDe : R =ᵐ[P] D := hRa.ae_eq_mk
  have hRi : Integrable (fun ω => (R ω : ℝ)) P := hD.2.2.1
  have hED : ∫⁻ ω, (D ω : ℝ≥0∞) ∂P < ∞ := by
    rw [lintegral_congr_ae (hDe.symm.mono fun ω h => by
      simp only [h] : (fun ω => (D ω : ℝ≥0∞)) =ᵐ[P] fun ω => (R ω : ℝ≥0∞))]
    simpa only [ENNReal.ofReal_natCast] using hRi.lintegral_lt_top
  let F : ℕ → Profile ℝ → ℝ≥0∞ := fun m p => 2 * ENNReal.ofReal (gradMass p i m) + m
  have hGm (m : ℕ) : Measurable fun p : Profile ℝ => ENNReal.ofReal (gradMass p i m) := by
    refine ENNReal.measurable_ofReal.comp ?_
    unfold gradMass
    fun_prop
  have hFm (m : ℕ) : AEMeasurable (F m) (ν : Measure (Profile ℝ)) :=
    ((measurable_const.mul (hGm m)).add measurable_const).aemeasurable
  have hFb (m : ℕ) : ∫⁻ p, F m p ∂(ν : Measure (Profile ℝ)) ≤ (2 * (2 * B) + 1 : ℝ≥0∞) * m + 0 := by
    simp only [F]
    rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ (hGm m)]
    simp only [lintegral_const, measure_univ, mul_one]
    calc _ ≤ 2 * ((2 * B : ℝ≥0∞) * m) + m := by gcongr; exact mass_mean h i m
      _ = _ := by ring
  refine ⟨(rise_measurable hp hc t i).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  calc _ ≤ ∫⁻ z, F (D z.2) z.1 ∂((ν : Measure (Profile ℝ)).prod P) := by
        refine lintegral_mono_ae ?_
        filter_upwards [Measure.quasiMeasurePreserving_snd.ae (search_event hc),
          Measure.quasiMeasurePreserving_snd.ae hDe] with z hg hz
        rw [← hz, Real.norm_eq_abs]
        refine (ENNReal.ofReal_le_ofReal
          (flow_growth hp hg.1 hg.2 z.1 (le_refl t) i)).trans_eq ?_
        rw [ENNReal.ofReal_add (by have := gradMass_nonneg z.1 i (depthAt (N z.2) t i); positivity)
          (Nat.cast_nonneg _), ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_natCast,
          ENNReal.ofReal_ofNat]
    _ ≤ _ := lintegral_indep_index_le hRa.measurable_mk hFm hFb
    _ < ∞ := by
        rw [add_zero]
        exact ENNReal.mul_lt_top (by finiteness) hED

/-- The mean gain at a site over a time. -/
def meanRise (P : Measure Ω) (N : Ω → Counts) (ν : Measure (Profile ℝ)) (t : Time) (i : ℤ) : ℝ :=
  ∫ z : Profile ℝ × Ω, (flowOf (N z.2) z.1 t i - z.1 i) ∂ν.prod P

lemma rise_repin (hp : PathMaxima) {n : Counts} (hn : good n) (p : Profile ℝ) (t : Time) (i : ℤ) :
    flowOf n (repin p) t i - repin p i = flowOf n p t i - p i := by
  have h : flowOf n (repin p) t = fun y => flowOf n p t y + -(p 0) :=
    flow_add_const hp hn p (-(p 0)) t
  rw [h]
  simp only [repin]
  ring

/-- The mean gain adds over times, for a law the clocks keep. -/
theorem rise_add (hp : PathMaxima) (hc : Clocks P N) (h : ν ∈ Moderate B)
    (inv : ∀ t : Time, HasLaw (fun z : Profile ℝ × Ω => after t (z.1, N z.2))
      (ν : Measure (Profile ℝ)) ((ν : Measure (Profile ℝ)).prod P)) (s t : Time) (i : ℤ) :
    meanRise P N ν (s + t) i = meanRise P N ν s i + meanRise P N ν t i := by
  let G : Profile ℝ × Counts → ℝ := fun z => flowOf z.2 z.1 t i - z.1 i
  have hG : Measurable G :=
    (flowAt_measurable hp t i).sub ((measurable_pi_apply i).comp measurable_fst)
  let κ := (ν : Measure (Profile ℝ)).prod P
  have good2 : ∀ᵐ z ∂κ, good (N z.2) :=
    (Measure.quasiMeasurePreserving_snd.ae (search_event hc)).mono fun z hz => hz.1
  have split : ∀ᵐ z ∂κ, flowOf (N z.2) z.1 (s + t) i - z.1 i =
      (flowOf (N z.2) z.1 s i - z.1 i) + G (flowOf (N z.2) z.1 s, later s (N z.2)) := by
    filter_upwards [good2] with z hz
    simp only [G, flow_cut hp hz]
    ring
  have i1 := rise_integrable hp hc h s i
  have i2 := rise_integrable hp hc h (s + t) i
  have i3 : Integrable (fun z : Profile ℝ × Ω => G (flowOf (N z.2) z.1 s, later s (N z.2))) κ :=
    (i2.sub i1).congr (split.mono fun z hz => by
      simp only [Pi.sub_apply]
      rw [hz]
      ring)
  have it := rise_integrable hp hc h t i
  have key : ∫ z, G (flowOf (N z.2) z.1 s, later s (N z.2)) ∂κ = meanRise P N ν t i := by
    have mA : Measurable fun z : Profile ℝ × Ω => after s (z.1, N z.2) :=
      (after_measurable hp s).comp (measurable_fst.prodMk (hc.1.comp measurable_snd))
    have mH : Measurable fun q : Profile ℝ => ∫ ω, G (q, N ω) ∂P :=
      ((hG.comp (measurable_fst.prodMk (hc.1.comp measurable_snd))).stronglyMeasurable
        |>.integral_prod_right').measurable
    have iS (p : Profile ℝ) (hpi : Integrable (fun ω => G (flowOf (N ω) p s, later s (N ω))) P) :
        ∫ ω, G (flowOf (N ω) p s, later s (N ω)) ∂P =
          ∫ ω, ∫ ω', G (flowOf (N ω) p s, N ω') ∂P ∂P := by
      have hcut := (cut_law hp hc p s).comp hG
      exact hcut.integral_eq.trans (integral_prod _ (hcut.integrable_iff.1 hpi))
    calc ∫ z, G (flowOf (N z.2) z.1 s, later s (N z.2)) ∂κ
        = ∫ p, ∫ ω, G (flowOf (N ω) p s, later s (N ω)) ∂P ∂(ν : Measure (Profile ℝ)) :=
          integral_prod _ i3
      _ = ∫ p, ∫ ω, ∫ ω', G (after s (p, N ω), N ω') ∂P ∂P ∂(ν : Measure (Profile ℝ)) := by
          refine integral_congr_ae (i3.prod_right_ae.mono fun p hpi => ?_)
          refine (iS p hpi).trans (integral_congr_ae (Eventually.of_forall fun ω => ?_))
          refine integral_congr_ae ?_
          filter_upwards [search_event hc] with ω' hω'
          exact (rise_repin hp hω'.1 _ t i).symm
      _ = ∫ z, (∫ ω', G (after s (z.1, N z.2), N ω') ∂P) ∂κ := by
          have iH : Integrable (fun q : Profile ℝ => ∫ ω, G (q, N ω) ∂P)
              (ν : Measure (Profile ℝ)) := it.integral_prod_left
          have k := (inv s).map_eq
          rw [← k] at iH
          exact (integral_prod _ ((integrable_map_measure mH.aestronglyMeasurable
            mA.aemeasurable).1 iH)).symm
      _ = ∫ q, ∫ ω', G (q, N ω') ∂P ∂(ν : Measure (Profile ℝ)) := by
          have k := integral_map (μ := κ) mA.aemeasurable (f := fun q => ∫ ω, G (q, N ω) ∂P)
            mH.aestronglyMeasurable
          rw [(inv s).map_eq] at k
          exact k.symm
      _ = meanRise P N ν t i := (integral_prod _ it).symm
  unfold meanRise
  rw [integral_congr_ae split, integral_add i1 i3, key]
  rfl

lemma rise_nonneg (hp : PathMaxima) (hc : Clocks P N) (t : Time) (i : ℤ) :
    0 ≤ meanRise P N ν t i := by
  refine integral_nonneg_of_ae ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (search_event hc)] with z hz
  exact sub_nonneg.2 (flow_ge hp hz.1 z.1 t i)

/-- A nonnegative additive function of time is linear. -/
lemma additive_linear {f : ℝ≥0 → ℝ} (h0 : ∀ t, 0 ≤ f t) (ha : ∀ s t, f (s + t) = f s + f t)
    (t : ℝ≥0) : f t = t * f 1 := by
  have mono {s t : ℝ≥0} (h : s ≤ t) : f s ≤ f t := by
    rw [← add_tsub_cancel_of_le h, ha]
    linarith [h0 (t - s)]
  have hz : f 0 = 0 := by have := ha 0 0; rw [add_zero] at this; linarith
  have hn (k : ℕ) (x : ℝ≥0) : f (k * x) = k * f x := by
    induction k with
    | zero => simp [hz]
    | succ k ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ha, ih]
      push_cast; ring
  have hk (k : ℕ) : |k * (f t - t * f 1)| ≤ f 1 := by
    have h1 := mono (Nat.floor_le (zero_le : 0 ≤ k * t))
    have h2 := mono (Nat.lt_floor_add_one ((k : ℝ≥0) * t)).le
    have e1 := hn ⌊(k : ℝ≥0) * t⌋₊ 1
    rw [mul_one] at e1
    rw [e1, hn] at h1
    rw [ha, e1, hn] at h2
    have b1 : ((⌊(k : ℝ≥0) * t⌋₊ : ℕ) : ℝ) ≤ k * t := by
      exact_mod_cast Nat.floor_le (zero_le : 0 ≤ (k : ℝ≥0) * t)
    have b2 : (k : ℝ) * t ≤ (⌊(k : ℝ≥0) * t⌋₊ : ℕ) + 1 := by
      exact_mod_cast (Nat.lt_floor_add_one ((k : ℝ≥0) * t)).le
    have c1 := mul_le_mul_of_nonneg_right b1 (h0 1)
    have c2 := mul_le_mul_of_nonneg_right b2 (h0 1)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  by_contra hne
  have hpos : 0 < |f t - t * f 1| := abs_pos.2 (sub_ne_zero.2 hne)
  obtain ⟨k, hk'⟩ := exists_nat_gt (f 1 / |f t - t * f 1|)
  rw [div_lt_iff₀ hpos] at hk'
  have := hk k
  rw [abs_mul, Nat.abs_cast] at this
  linarith

/-- The mean gain is linear in time. -/
theorem rise_linear (hp : PathMaxima) (hc : Clocks P N) (h : ν ∈ Moderate B)
    (inv : ∀ t : Time, HasLaw (fun z : Profile ℝ × Ω => after t (z.1, N z.2))
      (ν : Measure (Profile ℝ)) ((ν : Measure (Profile ℝ)).prod P)) (t : Time) (i : ℤ) :
    meanRise P N ν t i = t * meanRise P N ν 1 i :=
  additive_linear (f := fun t => meanRise P N ν t i) (fun t => rise_nonneg hp hc t i)
    (fun s t => rise_add hp hc h inv s t i) t

end TetrominoDeposition.Sh.Equilibrium
