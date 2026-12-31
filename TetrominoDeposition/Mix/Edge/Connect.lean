/-
Le Chen. The edge, module 6: the last connection of L:power-edge-pair.
`Cell.ConnectionBound` gives a path of weight at least zero and a rate chosen after the
fraction α. Over a physical time τ such a path loses about τ, which is (α τ)/α, and the
scale allows only 1/√α. The path here moves at the sticky rings and keeps the vertical
rings on its way, so its weight is at least (1 − α) τ − λ √τ, with absolute constants.
-/
module

public import TetrominoDeposition.Ages.NoiseProof
public import TetrominoDeposition.Ring.Join.LastStage
public import TetrominoDeposition.Cell.Edge.BoxClaim

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Mix.Edge

open Graphical Cell Chord Cell.Edge Ages Ages.Noise

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The greedy path makes its m moves within the time τ unless a Poisson variable with
mean α τ stays below half of its mean. -/
lemma top_fail (X : Diagram Ω) {τ : Time} (hτ : 0 < τ) {d : ℤ}
    (hd : |(d : ℝ)| ≤ (X.α : ℝ) * τ / 2) :
    X.law {ω | ¬ 0 < Noise.top (X.sticky ω) (Diagram.pathTo d) τ τ d.natAbs} ≤
      ENNReal.ofReal (Real.exp (-((X.α : ℝ) * τ / 8))) := by
  set m := d.natAbs
  set f := Diagram.pathTo d
  obtain ⟨-, -, hreg, hquiet⟩ := X.streams_spec
  have hsub : {ω | ¬ 0 < Noise.top (X.sticky ω) f τ τ m} ≤ᵐ[X.law]
      (orderEvent X.N X.B 0 m f τ)ᶜ := by
    filter_upwards [hreg, hquiet τ] with ω hr hq hω hs
    exact hω (stair_greedy_top (x := clocksOf X.N X.B ω) (fun _ => rfl) (hr.2 true) hτ
      ((hq (f 0)).2 true) hs)
  refine (measure_mono_ae hsub).trans ?_
  rw [prob_compl_eq_one_sub (orderEvent_meas X.clocks _ _ _ _),
    stair_mass X.clocks 0 τ m f (fun j => (0:ℤ) + j),
    ← prob_compl_eq_one_sub (orderEvent_meas X.clocks _ _ _ _),
    ← measure_congr (reaches_right_ae X.clocks (zero_le (a := τ)) m 0).compl]
  have hO := outward_law X.clocks (zero_le (a := τ)) 0 true
  rw [tsub_zero] at hO
  have e : ((fun ω => outward true (X.N ω) (X.B ω) 0 τ 0) ⁻¹' Ici m)ᶜ =
      (fun ω => outward true (X.N ω) (X.B ω) 0 τ 0) ⁻¹' Iio m := by
    ext ω; simp
  have hr : ((fraction X.α * τ : ℝ≥0) : ℝ) = (X.α : ℝ) * τ := by
    rw [NNReal.coe_mul]; rfl
  have hm : (m : ℝ) ≤ (fraction X.α * τ : ℝ≥0) / 2 := by
    rw [hr, Nat.cast_natAbs, Int.cast_abs]; exact hd
  rw [e, ← Measure.map_apply_of_aemeasurable hO.aemeasurable measurableSet_Iio, hO.map_eq]
  calc poissonMeasure (fraction X.α * τ) (Iio m)
      ≤ poissonMeasure (fraction X.α * τ) {n | n ≤ m} :=
        measure_mono fun n hn => le_of_lt (Set.mem_Iio.mp hn)
    _ = ENNReal.ofReal ((poissonMeasure (fraction X.α * τ)).real {n | n ≤ m}) :=
        (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by
        have := Ring.Join.poisson_lower _ m hm
        rwa [hr] at this)

/-- The number of vertical rings on the greedy path is centred at (1 − α) τ, with variance
at most τ. -/
lemma along_low (X : Diagram Ω) (τ : Time) (hτ : 0 < τ) (d : ℤ) {l : ℝ} (hl : 0 < l) :
    X.law {ω | (Noise.along (X.supported ω) (X.sticky ω) (Diagram.pathTo d) τ τ d.natAbs : ℝ) <
      (1 - (X.α : ℝ)) * τ - l * √(τ : ℝ)} ≤ ENNReal.ofReal (1 / l ^ 2) := by
  set f := Diagram.pathTo d
  set m := d.natAbs
  have hτ0 : (0:ℝ) < τ := by exact_mod_cast hτ
  set c0 := (1 - (X.α : ℝ)) * τ with hc0
  set W : Ω → ℝ := fun ω => (Noise.along (X.supported ω) (X.sticky ω) f τ τ m : ℝ) - c0 with hW
  have hinj : ∀ j ≤ m, ∀ k ≤ m, f j = f k → j = k := fun j _ k _ => Diagram.pathTo_inj d j k
  have hd := X.d_pos
  have hWL : MemLp W 2 X.law := by
    have h := (X.noise_memLp f τ m (X.d * c0)).const_mul (1 / X.d)
    refine h.ae_eq (Eventually.of_forall fun ω => ?_)
    simp only [W]
    field_simp
  have hΦ : Measurable fun p : Counts × Counts =>
      ((Noise.along p.2 p.1 f τ τ m : ℝ) - c0) ^ 2 :=
    ((measurable_from_top.comp (Noise.measurable_along measurable_snd measurable_fst
      measurable_const f τ m)).sub measurable_const).pow_const 2
  have hint : ∫ ω, W ω ^ 2 ∂X.law = c0 := by
    have := X.noise_fubini hΦ (c := c0) (fun e => (X.along_moments e f m hinj τ).2.2.2)
      hWL.integrable_sq MeasurableSet.univ
    simpa using this
  have hmark := mul_meas_ge_le_integral_of_nonneg (μ := X.law)
    (Eventually.of_forall fun ω => sq_nonneg (W ω)) hWL.integrable_sq (l ^ 2 * τ)
  rw [hint] at hmark
  have hsub : {ω | (Noise.along (X.supported ω) (X.sticky ω) f τ τ m : ℝ) < c0 - l * √(τ : ℝ)} ⊆
      {ω | l ^ 2 * τ ≤ W ω ^ 2} := by
    intro ω hω
    have h1 : l * √(τ : ℝ) ≤ -W ω := by
      have : (Noise.along (X.supported ω) (X.sticky ω) f τ τ m : ℝ) < c0 - l * √(τ : ℝ) := hω
      simp only [W]; linarith
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    rw [mul_pow, Real.sq_sqrt hτ0.le, neg_sq] at h2
    exact h2
  refine (measure_mono hsub).trans ?_
  rw [← ENNReal.ofReal_toReal (measure_ne_top X.law _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hc1 : c0 ≤ τ := by
    have := mul_nonneg X.pos.le hτ0.le
    rw [hc0]; linarith
  have h3 : l ^ 2 * τ * X.law.real {ω | l ^ 2 * τ ≤ W ω ^ 2} ≤ τ := hmark.trans hc1
  change X.law.real {ω | l ^ 2 * τ ≤ W ω ^ 2} ≤ 1 / l ^ 2
  rw [le_div_iff₀ (by positivity)]
  nlinarith

variable {α : unitInterval} {P : Measure Film} [IsProbabilityMeasure P]

/-- **The last connection with its stays.** From d to 0 over a time τ with |d| ≤ α τ/2, a path
of weight at least w ≤ (1 − α) τ − l √τ, outside a set of mass exp(−α τ/8) + 1/l². -/
theorem last_conn (hc : MarkedClocks α P frames flags) (hα : 0 < (α : ℝ)) {τ : Time}
    (hτ : 0 < τ) {d w : ℤ} (hd : |(d : ℝ)| ≤ (α : ℝ) * τ / 2) {l : ℝ} (hl : 0 < l)
    (hw : (w : ℝ) ≤ (1 - (α : ℝ)) * τ - l * √(τ : ℝ)) :
    P {f | ¬ probe (initialWindow τ) d 0 w (tape (early τ f))} ≤
      ENNReal.ofReal (Real.exp (-((α : ℝ) * τ / 8)) + 1 / l ^ 2) := by
  let X : Diagram Film := ⟨α, hα, P, inferInstance, frames, flags, hc⟩
  have hsub : {f | ¬ probe (initialWindow τ) d 0 w (tape (early τ f))} ⊆
      {f | ¬ readyFilm f} ∪
      {f | ¬ 0 < Noise.top (X.sticky f) (Diagram.pathTo d) τ τ d.natAbs} ∪
      {f | (Noise.along (X.supported f) (X.sticky f) (Diagram.pathTo d) τ τ d.natAbs : ℝ) <
        (1 - (X.α : ℝ)) * τ - l * √(τ : ℝ)} := by
    intro f hf
    by_contra hn
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, not_lt] at hn
    obtain ⟨⟨hr, ht⟩, ha⟩ := hn
    apply hf
    show probe (initialWindow τ) d 0 w (tape (early τ f))
    obtain ⟨cs, q, hR, hq⟩ := greedy_route (n := frames f) (b := flags f) (T := τ) hr.1.1
      (Diagram.dir_cases d) d.natAbs (Diagram.pathTo d) τ (Ioc 0 τ) (Diagram.pathTo_step d)
      (lt_of_not_ge ht) le_rfl Subset.rfl (fun t ht s hs => ⟨hs.1, hs.2.le.trans ht.2⟩)
          Ioo_subset_Ioc_self
    rw [Diagram.pathTo_zero, Diagram.pathTo_end] at hR
    rw [probe_early_iff hr, flags_marks f]
    have h1 : (q : WithBot ℤ) ≤ passage (frames f) (marks (flags f)) 0 τ d 0 :=
      best_weight hr.1 (zero_le (a := τ)) ⟨cs, hR⟩
    refine le_trans ?_ h1
    have h2 : (w : ℝ) ≤ q := by
      have h3 : ((Noise.along (stream false (frames f) (flags f)) (stream true (frames f) (flags f))
        (Diagram.pathTo d) τ τ d.natAbs : ℤ) : ℝ) ≤ q := by exact_mod_cast hq
      push_cast at h3
      exact hw.trans (ha.trans h3)
    exact_mod_cast h2
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [ENNReal.ofReal_add (Real.exp_pos _).le (by positivity)]
  refine add_le_add ((measure_union_le _ _).trans ?_) (along_low X τ hτ d hl)
  rw [ae_iff.mp (film_ready hc), zero_add]
  exact top_fail X hτ hd

end TetrominoDeposition.Mix.Edge
