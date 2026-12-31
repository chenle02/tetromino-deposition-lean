/-
Le Chen. Replacing the profile P by the line j ↦ A j on the same clocks changes the evolved
height at site 0 in time n by o(n) in mean (I7, step (b)). The flows differ by at most the
largest initial difference within the search radius (`flow_compare`), the radius depends on
the clocks only and has mean O(n) (`depth_law`), and E max_{|j|≤m} |P j − A j| = o(m) (I6).
Book, Chapter 14.
-/
module

public import TetrominoDeposition.Speed.RandomMeanTwoSided
public import TetrominoDeposition.Speed.FlowCompare
public import TetrominoDeposition.Speed.IndepIndex
public import TetrominoDeposition.Speed.CostMean
public import TetrominoDeposition.Speed.GradientContraction

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal NNReal

namespace TetrominoDeposition.Speed

open Graphical Cell Ages

universe v

variable {Ω : Type v} [MeasurableSpace Ω] (X : Diagram Ω)

/-- The search radius at site 0 over sticky time s. -/
def radius (s : ℝ) (ω : Ω) : ℕ := depthAt (X.N ω) (X.physical s) 0

lemma evolveAt_compare {ω : Ω} (hn : good (X.N ω)) (hd : exactDepth (X.N ω)) (u s : ℝ)
    (P Q : Profile ℝ) {M : ℝ}
    (hM : ∀ x : ℤ, |x| ≤ (radius X s ω : ℤ) → |P x - Q x| ≤ M) :
    |evolveAt X u s P ω 0 - evolveAt X u s Q ω 0| ≤ M := by
  have hd0 := d_pos X
  have hc := flow_compare (b := X.B ω) hn hd (fun i => (P i + u * i) / X.d)
    (fun i => (Q i + u * i) / X.d) (le_refl (X.physical s)) 0 (M := M / X.d)
    (fun x hx => by
      have := hM x (by simpa [radius] using hx)
      rw [show (P x + u * x) / X.d - (Q x + u * x) / X.d = (P x - Q x) / X.d by ring,
        abs_div, abs_of_pos hd0]
      exact div_le_div_of_nonneg_right this hd0.le)
  have e : evolveAt X u s P ω 0 - evolveAt X u s Q ω 0 =
      X.d * (flowOf (X.N ω) (X.B ω) (fun i => (P i + u * i) / X.d) (X.physical s) 0 -
        flowOf (X.N ω) (X.B ω) (fun i => (Q i + u * i) / X.d) (X.physical s) 0) := by
    simp only [evolveAt, Diagram.evolve, flowOf]
    ring
  rw [e, abs_mul, abs_of_pos hd0]
  calc X.d * _ ≤ X.d * (M / X.d) := mul_le_mul_of_nonneg_left hc hd0.le
    _ = M := by field_simp

lemma near_le_max (a : ℝ) (m : ℕ) (P : Profile ℝ) (x : ℤ) (hx : |x| ≤ (m : ℤ)) :
    |P x - a * x| ≤ posMax a m P + negMax a m P := by
  have hp : 0 ≤ posMax a m P := (abs_nonneg _).trans
    (Finset.le_sup' (fun j : ℕ => |P j - a * j|) (Finset.mem_range.2 (Nat.succ_pos m)))
  have hq : 0 ≤ negMax a m P := (abs_nonneg _).trans
    (Finset.le_sup' (fun j : ℕ => |P (-(j:ℤ)) - a * (-(j:ℝ))|)
      (Finset.mem_range.2 (Nat.succ_pos m)))
  rcases le_or_gt 0 x with h | h
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h
    have hk : k ≤ m := by rw [abs_of_nonneg h] at hx; exact_mod_cast hx
    have := Finset.le_sup' (fun j : ℕ => |P j - a * j|)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
    push_cast at this ⊢
    exact this.trans (le_add_of_nonneg_right hq)
  · obtain ⟨k, hk'⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 h.le)
    have hxk : x = -(k:ℤ) := by omega
    subst hxk
    have hk : k ≤ m := by rw [abs_neg, abs_of_nonneg (Int.natCast_nonneg k)] at hx; exact_mod_cast hx
    have := Finset.le_sup' (fun j : ℕ => |P (-(j:ℤ)) - a * (-(j:ℝ))|)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
    push_cast at this ⊢
    exact this.trans (le_add_of_nonneg_left hp)

variable {u : ℝ} {ν : Measure (Profile ℝ)}

lemma negMax_aesm {A : Profile ℝ → ℝ} (hA : AEStronglyMeasurable A ν) (m : ℕ) :
    AEStronglyMeasurable (fun P => negMax (A P) m P) ν := by
  have h := Finset.sup'_induction (p := fun g : Profile ℝ → ℝ => AEStronglyMeasurable g ν)
    (Finset.nonempty_range_add_one (n := m))
    (fun (j : ℕ) (P : Profile ℝ) => |P (-(j:ℤ)) - A P * (-(j:ℝ))|)
    (fun f hf g hg => hf.sup hg)
    (fun (j : ℕ) _ => continuous_abs.comp_aestronglyMeasurable
      ((measurable_pi_apply _).aestronglyMeasurable.sub (hA.mul_const _)))
  refine h.congr (Eventually.of_forall fun P => ?_)
  simp only [negMax, Finset.sup'_apply]

lemma negMax_integrable (hl : SlopeLimit X u ν) {A : Profile ℝ → ℝ} (hA : Integrable A ν)
    (m : ℕ) : Integrable (fun P => negMax (A P) m P) ν := by
  have hco := slope_coord_integrable hl
  refine Integrable.mono'
    (g := fun P => ∑ j ∈ Finset.range (m + 1), |P (-(j:ℤ)) - A P * (-(j:ℝ))|)
    (integrable_finsetSum _ fun j _ => ((hco _).sub (hA.mul_const _)).abs)
    (negMax_aesm hA.aestronglyMeasurable m) (Eventually.of_forall fun P => ?_)
  have h0 : 0 ≤ negMax (A P) m P := (abs_nonneg _).trans
    (Finset.le_sup' (fun j : ℕ => |P (-(j:ℤ)) - A P * (-(j:ℝ))|)
      (Finset.mem_range.2 (Nat.succ_pos m)))
  rw [Real.norm_eq_abs, abs_of_nonneg h0]
  exact Finset.sup'_le _ _ fun j hj => Finset.single_le_sum
    (f := fun j : ℕ => |P (-(j:ℤ)) - A P * (-(j:ℝ))|) (fun _ _ => abs_nonneg _) hj

/-- A sequence that is o(m) is at most εm + C for every m. -/
lemma linear_bound {f : ℕ → ℝ} (hf0 : ∀ m, 0 ≤ f m)
    (hf : Tendsto (fun m : ℕ => f m / m) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, f m ≤ ε * m + C := by
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((hf.eventually (gt_mem_nhds hε)).and (eventually_ge_atTop 1))
  refine ⟨∑ m ∈ Finset.range N, f m, Finset.sum_nonneg fun m _ => hf0 m, fun m => ?_⟩
  rcases lt_or_ge m N with h | h
  · have := Finset.single_le_sum (fun i _ => hf0 i) (Finset.mem_range.2 h)
    have : 0 ≤ ε * m := by positivity
    linarith
  · obtain ⟨h1, h2⟩ := hN m h
    have hm : (0:ℝ) < m := by exact_mod_cast h2
    rw [div_lt_iff₀ hm] at h1
    have : 0 ≤ ∑ m ∈ Finset.range N, f m := Finset.sum_nonneg fun m _ => hf0 m
    linarith

/-- E:power-random-mean at the search radius: replacing P by A·j changes the
height at site 0 in time n by o(n) in mean. -/
theorem replace_small (hl : SlopeLimit X u ν) {A : Profile ℝ → ℝ} (hA : Integrable A ν)
    (hinv : (A ∘ shiftMap) =ᵐ[ν] A)
    (hfwd : Tendsto (fun n : ℕ => ∫ P, |(n:ℝ)⁻¹ * (P n - P 0) - A P| ∂ν) atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∫⁻ z, ENNReal.ofReal
      |evolveAt X u n z.1 z.2 0 - evolveAt X u n (fun i => A z.1 * i) z.2 0| ∂(ν.prod X.law) ≤
      ENNReal.ofReal (δ * n) := by
  have := hl.1
  have hα : (0:ℝ) < X.α := X.pos
  set K : ℝ := 3 * Real.exp 1 / X.α with hK
  have hKp : 0 < K := by positivity
  set ε : ℝ := δ / (2 * K) with hε
  have hεp : 0 < ε := by positivity
  -- E (posMax + negMax)_m ≤ εm + C
  set f : ℕ → ℝ := fun m => ∫ P, (posMax (A P) m P + negMax (A P) m P) ∂ν with hf
  have hpos := posMax_tendsto hl hA hinv hfwd
  have hneg := negMax_tendsto hl hA hinv hfwd
  have hpn (m : ℕ) (P : Profile ℝ) : 0 ≤ posMax (A P) m P := (abs_nonneg _).trans
    (Finset.le_sup' (fun j : ℕ => |P j - A P * j|) (Finset.mem_range.2 (Nat.succ_pos m)))
  have hnn (m : ℕ) (P : Profile ℝ) : 0 ≤ negMax (A P) m P := (abs_nonneg _).trans
    (Finset.le_sup' (fun j : ℕ => |P (-(j:ℤ)) - A P * (-(j:ℝ))|)
      (Finset.mem_range.2 (Nat.succ_pos m)))
  have hint (m : ℕ) : Integrable (fun P => posMax (A P) m P + negMax (A P) m P) ν :=
    (posMax_integrable hl hA m).add (negMax_integrable X hl hA m)
  have hf0 (m : ℕ) : 0 ≤ f m := integral_nonneg fun P => add_nonneg (hpn m P) (hnn m P)
  have hft : Tendsto (fun m : ℕ => f m / m) atTop (𝓝 0) := by
    have := hpos.add hneg
    rw [add_zero] at this
    refine this.congr fun m => ?_
    simp only [hf]
    rw [integral_add (posMax_integrable hl hA m) (negMax_integrable X hl hA m), add_div]
  obtain ⟨C, hC0, hC⟩ := linear_bound hf0 hft hεp
  -- the random index
  set F : ℕ → Profile ℝ → ℝ≥0∞ :=
    fun m P => ENNReal.ofReal (posMax (A P) m P + negMax (A P) m P) with hF
  have hFm (m : ℕ) : AEMeasurable (F m) ν :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      ((posMax_aesm hA.aestronglyMeasurable m).add
        (negMax_aesm hA.aestronglyMeasurable m)).aemeasurable
  have hFb (m : ℕ) : ∫⁻ P, F m P ∂ν ≤ ENNReal.ofReal ε * m + ENNReal.ofReal C := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hint m)
      (Eventually.of_forall fun P => add_nonneg (hpn m P) (hnn m P))]
    calc ENNReal.ofReal (f m) ≤ ENNReal.ofReal (ε * m + C) := ENNReal.ofReal_le_ofReal (hC m)
      _ = _ := by
        rw [ENNReal.ofReal_add (by positivity) hC0, ENNReal.ofReal_mul hεp.le,
          ENNReal.ofReal_natCast]
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * C / δ)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hD := depth_law X.clocks.1 (X.physical n) 0
  set R : Ω → ℕ := fun ω => radius X n ω with hR
  have hRa : AEMeasurable R X.law := hD.2.1
  set Dm := hRa.mk R
  have hDm : Measurable Dm := hRa.measurable_mk
  have hDe : R =ᵐ[X.law] Dm := hRa.ae_eq_mk
  have hphys : ((X.physical n : ℝ≥0) : ℝ) = n / X.α :=
    Real.coe_toNNReal _ (div_nonneg (Nat.cast_nonneg n) hα.le)
  have hED : ∫⁻ ω, (Dm ω : ℝ≥0∞) ∂X.law ≤ ENNReal.ofReal (K * n) := by
    rw [show ∫⁻ ω, (Dm ω : ℝ≥0∞) ∂X.law = ∫⁻ ω, (R ω : ℝ≥0∞) ∂X.law from
      lintegral_congr_ae (hDe.mono fun ω h => by simp only [h])]
    have hi : Integrable (fun ω => (R ω : ℝ)) X.law := hD.2.2.1
    have h1 : ∫⁻ ω, (R ω : ℝ≥0∞) ∂X.law = ENNReal.ofReal (∫ ω, (R ω : ℝ) ∂X.law) := by
      rw [ofReal_integral_eq_lintegral_ofReal hi
        (Eventually.of_forall fun ω => Nat.cast_nonneg _)]
      simp only [ENNReal.ofReal_natCast]
    rw [h1]
    refine ENNReal.ofReal_le_ofReal (hD.2.2.2.1.trans_eq ?_)
    rw [hphys, hK]
    field_simp
  have hpt : ∀ᵐ z ∂(ν.prod X.law), ENNReal.ofReal
      |evolveAt X u n z.1 z.2 0 - evolveAt X u n (fun i => A z.1 * i) z.2 0| ≤
      F (Dm z.2) z.1 := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (search_event X.clocks.1),
      Measure.quasiMeasurePreserving_snd.ae hDe] with z hg hz
    rw [← hz]
    exact ENNReal.ofReal_le_ofReal (evolveAt_compare X hg.1 hg.2 u n z.1 _
      fun x hx => near_le_max (A z.1) (R z.2) z.1 x hx)
  calc _ ≤ ∫⁻ z, F (Dm z.2) z.1 ∂(ν.prod X.law) := lintegral_mono_ae hpt
    _ ≤ ENNReal.ofReal ε * ∫⁻ ω, (Dm ω : ℝ≥0∞) ∂X.law + ENNReal.ofReal C :=
        lintegral_indep_index_le hDm hFm hFb
    _ ≤ ENNReal.ofReal ε * ENNReal.ofReal (K * n) + ENNReal.ofReal C := by gcongr
    _ = ENNReal.ofReal (δ / 2 * n + C) := by
        rw [← ENNReal.ofReal_mul hεp.le, ← ENNReal.ofReal_add (by positivity) hC0]
        congr 1
        rw [hε]
        field_simp
    _ ≤ ENNReal.ofReal (δ * n) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : 2 * C / δ < n := hN.trans_le (by exact_mod_cast hn)
        rw [div_lt_iff₀ hδ] at h1
        linarith

end TetrominoDeposition.Speed
