/-
Le Chen. Proof of `NoiseSupply` with J = 16. The final elementary connection of the
steering argument, Book, Chapter 14: on a deterministic interval of length 16 D (in sticky
units), move towards the target at successive E points and stay thereafter. The reach event
depends on E only and has probability at least 11/12 by Chebyshev for the Poisson reach; the
centred supported count along the path is the additive noise, with conditional mean zero and
conditional second moment (1-α)τ ≤ τ, and it lies below the score because every supported
point on the path is a stay paying one.
-/
module

public import TetrominoDeposition.Ages.NoiseMoments

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Ages

universe v

namespace Diagram

open Graphical Cell _root_.TetrominoDeposition.Ages.Noise

/-- Direction from the output towards the start `x`. -/
def dir (x : ℤ) : ℤ := if 0 ≤ x then 1 else -1

/-- Sites of the greedy path from the output `0` towards `x`. -/
def pathTo (x : ℤ) : ℕ → ℤ := fun j => dir x * j

lemma dir_cases (x : ℤ) : dir x = 1 ∨ dir x = -1 := by
  unfold dir
  split_ifs <;> simp

lemma pathTo_step (x : ℤ) (j : ℕ) : pathTo x (j+1) = pathTo x j + dir x := by
  simp only [pathTo, Nat.cast_add, Nat.cast_one]
  ring

lemma pathTo_zero (x : ℤ) : pathTo x 0 = 0 := by
  simp [pathTo]

lemma pathTo_end (x : ℤ) : pathTo x x.natAbs = x := by
  unfold pathTo dir
  split_ifs with h
  · rw [one_mul, Int.natCast_natAbs, abs_of_nonneg h]
  · rw [Int.natCast_natAbs, abs_of_neg (lt_of_not_ge h)]
    ring

lemma pathTo_inj (x : ℤ) (j k : ℕ) (h : pathTo x j = pathTo x k) : j = k := by
  unfold pathTo at h
  rcases dir_cases x with hd | hd <;> rw [hd] at h <;> omega

variable {Ω : Type*} [MeasurableSpace Ω] (X : Diagram Ω)

lemma physical_coe {τ : ℝ} (hτ : 0 ≤ τ) : (X.physical τ : ℝ) = τ / X.α :=
  Real.coe_toNNReal _ (div_nonneg hτ X.pos.le)

/-- The mean supported reward over the physical duration is the drift. -/
lemma drift_physical {τ : ℝ} (hτ : 0 ≤ τ) :
    X.d * ((1 - (X.α:ℝ)) * X.physical τ) = X.drift * τ := by
  rw [X.physical_coe hτ, drift]
  field_simp [X.pos.ne']

lemma d_sq : X.d ^ 2 = X.α := Real.sq_sqrt X.pos.le

/-- The greedy path reaches the start with probability at least 11/12. -/
lemma reach_prob {D : ℝ} (hD : 1 ≤ D) {x : ℤ} (hx : |(x:ℝ)| ≤ D) :
    11/12 ≤ X.law.real (X.sticky ⁻¹' {e | 0 < Noise.top e (pathTo x) (X.physical (16*D))
      (X.physical (16*D)) x.natAbs}) := by
  set T := X.physical (16*D) with hTdef
  set m := x.natAbs
  have hD0 : (0:ℝ) < D := by linarith
  have hT : (T:ℝ) = 16*D / X.α := X.physical_coe (by linarith)
  have hT0 : 0 < T := by
    rw [← NNReal.coe_pos, hT]
    exact div_pos (by linarith) X.pos
  have hm : (m:ℝ) ≤ D := by
    rw [Nat.cast_natAbs, Int.cast_abs]
    exact hx
  let O := fun ω => outward true (X.N ω) (X.B ω) 0 T 0
  have hO := outward_law X.clocks (zero_le (a := T)) 0 true
  have hlam : ((fraction X.α * (T - 0) : ℝ≥0) : ℝ) = 16*D := by
    rw [tsub_zero, NNReal.coe_mul, hT]
    change (X.α:ℝ) * (16*D / X.α) = 16*D
    field_simp [X.pos.ne']
  -- Chebyshev for the Poisson reach
  obtain ⟨-, -, hint, hvar⟩ := poisson_centred hO
  have hmark := mul_meas_ge_le_integral_of_nonneg (μ := X.law)
    (Eventually.of_forall fun ω => sq_nonneg (((O ω:ℕ):ℝ) - (fraction X.α * (T - 0) : ℝ≥0)))
    hint ((15*D)^2)
  rw [hvar, hlam] at hmark
  have hsub : {ω | (O ω:ℝ) < m} ⊆ {ω | (15*D)^2 ≤ ((O ω:ℝ) - 16*D)^2} := by
    intro ω hω
    simp only [mem_ofPred_eq] at hω ⊢
    nlinarith
  have hsmall : X.law.real {ω | (O ω:ℝ) < m} ≤ 1/12 := by
    have h1 := measureReal_mono hsub (μ := X.law)
    have h2 : (15*D)^2 * X.law.real {ω | (O ω:ℝ) < m} ≤ 16*D := by
      calc (15*D)^2 * X.law.real {ω | (O ω:ℝ) < m}
          ≤ (15*D)^2 * X.law.real {ω | (15*D)^2 ≤ ((O ω:ℝ) - 16*D)^2} := by gcongr
        _ ≤ 16*D := hmark
    have h3 : 0 ≤ X.law.real {ω | (O ω:ℝ) < m} := measureReal_nonneg
    nlinarith
  have hbig : 11/12 ≤ X.law.real {ω | m ≤ O ω} := by
    have hu : (univ : Set Ω) ⊆ {ω | m ≤ O ω} ∪ {ω | (O ω:ℝ) < m} := by
      intro ω _
      by_cases h : m ≤ O ω
      · exact Or.inl h
      · exact Or.inr (by exact_mod_cast lt_of_not_ge h)
    have h1 := (measureReal_mono hu (μ := X.law)).trans (measureReal_union_le _ _)
    rw [probReal_univ] at h1
    linarith
  -- the reach event is the staircase event, of the same mass for every path
  have hreach : X.law.real {ω | m ≤ O ω} =
      X.law.real (orderEvent X.N X.B 0 m (pathTo x) T) := by
    rw [show {ω | m ≤ O ω} = O ⁻¹' Ici m from rfl,
      measureReal_congr (reaches_right_ae X.clocks (zero_le (a := T)) m 0), measureReal_def,
      measureReal_def, stair_mass X.clocks 0 T m _ (pathTo x)]
  -- a staircase lets the greedy path make all its moves
  obtain ⟨-, -, hreg, hquiet⟩ := X.streams_spec
  have hle : orderEvent X.N X.B 0 m (pathTo x) T ≤ᵐ[X.law]
      X.sticky ⁻¹' {e | 0 < Noise.top e (pathTo x) T T m} := by
    filter_upwards [hreg, hquiet T] with ω hr hq hs
    have hq' : ¬ ring (X.sticky ω) (pathTo x 0) T := (hq (pathTo x 0)).2 true
    exact stair_greedy_top (x := clocksOf X.N X.B ω) (fun _ => rfl) (hr.2 true) hT0 hq' hs
  have hmono : X.law.real (orderEvent X.N X.B 0 m (pathTo x) T) ≤
      X.law.real (X.sticky ⁻¹' {e | 0 < Noise.top e (pathTo x) T T m}) :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hle)
  linarith

/-- On the reach event the noise lies below a score. -/
lemma noise_score (h : LineInput.{v}) (τ : ℝ) (x : ℤ) :
    ∀ᵐ ω ∂X.law, X.sticky ω ∈ {e | 0 < Noise.top e (pathTo x) (X.physical τ) (X.physical τ)
        x.natAbs} →
      ∃ q, X.HasScore 0 τ 0 x 0 ω q ∧
        X.d * (along (X.supported ω) (X.sticky ω) (pathTo x) (X.physical τ) (X.physical τ)
          x.natAbs : ℝ) - X.drift * τ ≤ q := by
  set T := X.physical τ
  filter_upwards [X.kernel_search] with ω hω hA
  obtain ⟨U, -, hU⟩ := h.1
  have hpass := (hU (X.N ω) hω.1 (marks (X.B ω))).2 _ _ (X.slab 0 τ).property 0
  have e1 : (X.slab 0 τ).val.1 = 0 := by
    simp [slab, moveWindow, initialWindow, physical]
  have e2 : (X.slab 0 τ).val.2 = T := by
    simp [T, slab, moveWindow, initialWindow, physical]
  obtain ⟨cs, q0, hR, hq0⟩ := greedy_route (n := X.N ω) (b := X.B ω) (T := T) hω.1.1
    (dir_cases x) x.natAbs (pathTo x) T (Ioc 0 T) (pathTo_step x) hA le_rfl Subset.rfl
    (fun t ht s hs => ⟨hs.1, hs.2.le.trans ht.2⟩) Ioo_subset_Ioc_self
  rw [pathTo_zero, pathTo_end] at hR
  have hmem : q0 ∈ weightsAt (X.N ω) (marks (X.B ω)) (X.slab 0 τ).val.1 (X.slab 0 τ).val.2 x 0 := by
    rw [e1, e2]
    exact ⟨cs, hR⟩
  have hb : passage (X.N ω) (marks (X.B ω)) (X.slab 0 τ).val.1 (X.slab 0 τ).val.2 x 0 ≠ ⊥ :=
    fun hb => ((hpass.2.2.1 x).1.mp hb ▸ hmem : q0 ∈ (∅ : Set ℤ))
  obtain ⟨k, hk⟩ := WithBot.ne_bot_iff_exists.mp hb
  have hg := ((hpass.2.2.1 x).2.1 k).mp hk.symm
  have hqk : q0 ≤ k := hg.2 hmem
  refine ⟨X.d * k - X.drift * τ + 0 * ((x:ℝ) - ((0:ℤ):ℝ)), ⟨k, hk.symm, rfl⟩, ?_⟩
  have hle : (along (X.supported ω) (X.sticky ω) (pathTo x) T T x.natAbs : ℝ) ≤ k := by
    have : (along (X.supported ω) (X.sticky ω) (pathTo x) T T x.natAbs : ℤ) ≤ k :=
      hq0.trans hqk
    exact_mod_cast this
  have hd := X.d_pos
  nlinarith

end Diagram

/-- `NoiseSupply`, with `J = 16`. -/
theorem noiseSupply : NoiseSupply.{v} := by
  intro α h
  refine ⟨16, by norm_num, fun Ω _ X _ => ?_⟩
  intro D hD x hx τ
  have hτ : 0 < τ := by
    change 0 < 16 * D
    linarith
  set T := X.physical τ
  set m := x.natAbs
  set f := Diagram.pathTo x
  have hinj : ∀ j ≤ m, ∀ k ≤ m, f j = f k → j = k := fun j _ k _ => Diagram.pathTo_inj x j k
  let W : Ω → ℝ := fun ω => X.d * (Noise.along (X.supported ω) (X.sticky ω) f T T m : ℝ) -
    X.drift * τ
  have hW := X.noise_memLp f T m (X.drift * τ)
  have hΦ : Measurable fun p : Graphical.Counts × Graphical.Counts =>
      X.d * (Noise.along p.2 p.1 f T T m : ℝ) - X.drift * τ :=
    ((measurable_from_top.comp (Noise.measurable_along measurable_snd measurable_fst
      measurable_const f T m)).const_mul X.d).sub measurable_const
  have hpt (e : Graphical.Counts) (ω : Ω) :
      X.d * (Noise.along (X.supported ω) e f T T m : ℝ) - X.drift * τ =
        X.d * ((Noise.along (X.supported ω) e f T T m : ℝ) - (1 - (X.α:ℝ)) * T) := by
    rw [mul_sub, X.drift_physical hτ.le]
  refine ⟨{e | 0 < Noise.top e f T T m},
    measurableSet_lt measurable_const (Noise.measurable_top measurable_id measurable_const f T m),
    X.reach_prob hD hx, W, hW.integrable one_le_two, hW.integrable_sq, fun U hU => ⟨?_, ?_⟩,
    X.noise_score h τ x⟩
  · have := X.noise_fubini hΦ (c := 0) (fun e => by
      obtain ⟨i1, -, a1, -⟩ := X.along_moments e f m hinj T
      simp only [hpt]
      rw [integral_const_mul, a1, mul_zero]) (hW.integrable one_le_two) hU
    rw [zero_mul] at this
    exact this
  · have := X.noise_fubini (hΦ.pow_const 2) (c := (1 - (X.α:ℝ)) * τ) (fun e => by
      obtain ⟨-, -, -, a2⟩ := X.along_moments e f m hinj T
      simp only [hpt, mul_pow]
      rw [integral_const_mul, a2, X.d_sq, X.physical_coe hτ.le]
      field_simp [X.pos.ne']) hW.integrable_sq hU
    have key : (∫ ω in X.sticky ⁻¹' U, (W ω)^2 ∂X.law) =
        (1 - (X.α:ℝ)) * τ * X.law.real (X.sticky ⁻¹' U) := this
    change (∫ ω in X.sticky ⁻¹' U, (W ω)^2 ∂X.law) ≤ τ * X.law.real (X.sticky ⁻¹' U)
    rw [key]
    have h1 : 0 ≤ X.law.real (X.sticky ⁻¹' U) := measureReal_nonneg
    have h2 : (0:ℝ) ≤ X.α := X.pos.le
    nlinarith [mul_nonneg (mul_nonneg h2 hτ.le) h1]

end TetrominoDeposition.Ages
