/-
Le Chen. L:exit-band on the sticky clock, proved for every centred noise.
Book, Chapter 12.
-/
module

public import TetrominoDeposition.Mix.BandBounds
public import TetrominoDeposition.Mix.ExitBandTarget

@[expose] public section
noncomputable section

open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Mix

open Graphical (Counts Time)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {W : Ω → Noise} {v r : ℝ}

/-- A positive time is a whole number of short steps. -/
lemma mesh_steps {s : Time} (hs : 0 < s) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (m : ℕ) (d : Time), 0 < d ∧ (d : ℝ) ≤ δ ∧ (m : Time) * d = s := by
  obtain ⟨m, hm⟩ := exists_nat_gt ((s : ℝ) / δ)
  have hs' : (0 : ℝ) < s := NNReal.coe_pos.2 hs
  have m0 : (0 : ℝ) < m := lt_of_le_of_lt (by positivity) hm
  have m1 : (0 : Time) < m := by exact_mod_cast m0
  refine ⟨m, s / m, div_pos hs m1, ?_, mul_div_cancel₀ _ m1.ne'⟩
  rw [NNReal.coe_div, NNReal.coe_natCast, div_le_iff₀ m0]
  rw [div_lt_iff₀ hδ] at hm
  linarith

/-- The heights start at zero. -/
lemma flat_zero (h : StickyNoise P N W) (x : ℤ) : ∀ᵐ ω ∂P, flat r N W x 0 ω = 0 := by
  filter_upwards [(Graphical.depth_and_good h.clocks).2, h.cadlag] with ω hn hw
  exact (flow_path hn hw r (fun _ => 0) x).1

lemma step_time (k : ℕ) (d : Time) : ((k + 1 : ℕ) : Time) * d = (k : Time) * d + d := by
  push_cast; ring

lemma step_le {k m : ℕ} (hk : k < m) {d s : Time} (hs : (m : Time) * d = s) :
    (k : Time) * d + d ≤ s := by
  rw [← step_time, ← hs]
  gcongr
  exact hk

theorem flat_upper (h : CentredNoise (1 - r ^ 2) P N W) (hr : 0 ≤ r) (hr' : r ≤ 1) (x : ℤ)
    {s : Time} (hs : 0 < s) {η : ℝ} (hη : 0 < η) :
    variance (flat r N W x s) P ≤ (1 + η) * ((Real.exp (2 * s) - 1) / 2) := by
  obtain ⟨δ, hδ, step⟩ := step_upper h hr hr' s hη
  obtain ⟨m, d, hd, hdδ, hm⟩ := mesh_steps hs hδ
  have main := iterate_upper (w := fun i k => aboutLine P r N W i ((k : Time) * d)) (δ := d)
    (c := 1 + η) d.coe_nonneg (by linarith) (fun i => by
      simp only [Nat.cast_zero, zero_mul, aboutLine, NNReal.coe_zero, mul_zero, sub_zero]
      refine le_of_eq ((integral_congr_ae ?_).trans (integral_zero Ω ℝ))
      filter_upwards [flat_zero (r := r) h.toStickyNoise i] with ω hω
      simp [hω]) m
    (fun i k hk => by
      have := step d hd hdδ ((k : Time) * d) (step_le hk hm) i
      rwa [← step_time] at this) m le_rfl x
  have e : ((m : ℝ) * d) = s := by rw [← hm]; push_cast; ring
  rw [e] at main
  simp only [hm] at main
  refine le_trans ?_ main
  have q := square_shift (flat_square h hr hr' x s) (r * s)
  unfold aboutLine
  rw [q]
  linarith [sq_nonneg ((∫ ω, flat r N W x s ω ∂P) - r * s)]

theorem flat_lower (h : CentredNoise (1 - r ^ 2) P N W) (hr : 0 ≤ r) (hr' : r ≤ 1) (x : ℤ)
    {s : Time} (hs : 0 < s) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1) :
    (1 - η) * (1 - Real.exp (-(s : ℝ))) ≤ variance (flat r N W x s) P := by
  obtain ⟨δ, hδ, step⟩ := step_lower h hr hr' s hη
  obtain ⟨m, d, hd, hdδ, hm⟩ := mesh_steps hs (lt_min hδ one_pos)
  have main := iterate_lower (v := fun k => variance (flat r N W x ((k : Time) * d)) P) (δ := d)
    (c := 1 - η) (hdδ.trans (min_le_right _ _)) (by linarith) (variance_nonneg _ _) m
    (fun k hk => by
      have := step d hd (hdδ.trans (min_le_left _ _)) ((k : Time) * d) (step_le hk hm) x
      rwa [← step_time] at this) m le_rfl
  have e : ((m : ℝ) * d) = s := by rw [← hm]; push_cast; ring
  rw [e] at main
  simpa only [hm] using main

/-- **L:exit-band on the sticky clock.** -/
theorem stickyBand.{w} : StickyBand.{w} := by
  intro r hr hr' Ω _ P _ N W h H hH i s
  have eq : (fun ω => H ω i s) =ᵐ[P] flat r N W i s := by
    obtain ⟨U, -, hU⟩ := noiseConstruction r
    filter_upwards [hH, (Graphical.depth_and_good h.clocks).2, h.cadlag] with ω p hn hw
    have u := (hU (N ω) hn (W ω) hw (fun _ => 0)).2.1
    exact congrFun (congrFun ((u _ p).trans (u _ (flow_path hn hw r fun _ => 0)).symm) i) s
  have L := flat_square h hr hr' i s
  intro X
  refine ⟨(memLp_congr_ae eq).2 L, ?_⟩
  rw [variance_congr eq]
  rcases eq_or_ne s 0 with rfl | hs
  · have z : variance (flat r N W i 0) P = 0 := by
      rw [variance_congr (Y := fun _ => (0 : ℝ)) (flat_zero h.toStickyNoise i)]
      exact variance_zero P
    rw [z]; simp
  have hs' : 0 < s := pos_iff_ne_zero.2 hs
  constructor
  · have t : Tendsto (fun η : ℝ => (1 - η) * (1 - Real.exp (-(s : ℝ)))) (𝓝[>] 0)
        (𝓝 ((1 - 0) * (1 - Real.exp (-(s : ℝ))))) :=
      ((tendsto_const_nhds.sub tendsto_id).mul_const _).mono_left nhdsWithin_le_nhds
    rw [sub_zero, one_mul] at t
    refine le_of_tendsto t ?_
    filter_upwards [Ioc_mem_nhdsGT one_pos] with η hη
    exact flat_lower h hr hr' i hs' hη.1 hη.2
  · have t : Tendsto (fun η : ℝ => (1 + η) * ((Real.exp (2 * s) - 1) / 2)) (𝓝[>] 0)
        (𝓝 ((1 + 0) * ((Real.exp (2 * s) - 1) / 2))) :=
      ((tendsto_const_nhds.add tendsto_id).mul_const _).mono_left nhdsWithin_le_nhds
    rw [add_zero, one_mul] at t
    refine ge_of_tendsto t ?_
    filter_upwards [self_mem_nhdsWithin] with η hη
    exact flat_upper h hr hr' i hs' hη

end TetrominoDeposition.Mix
