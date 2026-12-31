/-
Le Chen. The step comparison, third part: the telescope when the second evolution composes only at
dyadic durations. The end lengths are powers of 1/2 and the interval between them is divided into
2^i equal parts, so every step of the second evolution is dyadic. The proofs follow
`EqualEnds.lean` and `EqualTelescope.lean`; the lemmas that use no composition are taken from there.
-/
module

public import TetrominoDeposition.Goe.StepEqualCompose
public import TetrominoDeposition.Goe.EqualTelescope

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Goe.StepEqual

open Equal hiding mixed_self late_end join_second singles_eq

variable {m : ℕ} {θ φ : (Fin m → ℝ) → ℝ} {ψ : ℝ → ℝ} {M L : ℝ}
  {Ω Ω₁ Ω₂ S : Type} [MeasurableSpace Ω] [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
  [MeasurableSpace S] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {Q : Measure S} [IsProbabilityMeasure P₁]
  [IsProbabilityMeasure P₂] [IsProbabilityMeasure Q] {K₁ : Ω₁ → Field} {K₂ : Ω₂ → Field}
  {B : S → ℝ → ℝ}

/-- Two steps of one evolution test as one step. -/
lemma mixed_self {P : Measure Ω} [IsProbabilityMeasure P] {K : Ω → Field} {s t : ℝ}
    (jn : Joins P (stepsOf K) s t) (hB : TwoSidedMotion Q B) (T : Test θ M L) (v : Fin m → ℝ) :
    mixed P K P K Q B θ v s t = single P K Q B θ v (s + t) := by
  have c := jn S Q B (Level.of_motion hB) hB.measurable
  have mF : Measurable fun w : S × (ℝ → ℝ) => θ fun i => B w.1 (v i) - w.2 0 :=
    T.cont.measurable.comp (measurable_pi_iff.2 fun i =>
      ((measurable_pi_apply (v i)).comp (hB.measurable.comp measurable_fst)).sub
        ((measurable_pi_apply 0).comp measurable_snd))
  exact (c.comp mF).integral_eq

/-- **The late end.** -/
theorem late_end (sh₁ : Steps P₁ (stepsOf K₁))
    (sh₂ : Steps P₂ (stepsOf K₂)) (hB : TwoSidedMotion Q B) (T : Test θ M L) :
    ∃ C : ℝ, 0 < C ∧ ∀ (v : Fin m → ℝ) (s : ℝ), 0 < s → s < 1 → Joins P₂ (stepsOf K₂) s (1 - s) →
      |mixed P₁ K₁ P₂ K₂ Q B θ v s (1 - s) - single P₂ K₂ Q B θ v 1| ≤
        C * (1 - s) ^ (1 / 3 : ℝ) := by
  obtain ⟨C₁, h1, d₁⟩ := drop_last sh₁
  obtain ⟨C₂, h2, d₂⟩ := drop_last sh₂
  refine ⟨L * C₁ + L * C₂ + 1, by have := T.nonneg; positivity, fun v s s0 s1 jn => ?_⟩
  have lR := (Level.of_motion hB).step sh₂ s0 s1.le |>.1
  have mR := motion_out_meas hB sh₂ s0 s1.le
  have mZ : Measurable fun p : Ω₂ × S => fun i => B p.2 (v i) :=
    (sites_meas hB v).comp measurable_snd
  have a₁ := d₁ _ (P₂.prod Q) _ lR mR m θ M L T _ mZ (1 - s) (by linarith) (by linarith)
  have a₂ := d₂ _ (P₂.prod Q) _ lR mR m θ M L T _ mZ (1 - s) (by linarith) (by linarith)
  have c := mixed_self jn hB T v
  rw [show s + (1 - s) = 1 by ring] at c
  rw [← c]
  have p : 0 ≤ (1 - s) ^ (1 / 3 : ℝ) := by have := s1.le; exact Real.rpow_nonneg (by linarith) _
  have t := abs_sub_le_of_le_of_le a₁ a₂
  refine t.trans ?_
  nlinarith
where
  abs_sub_le_of_le_of_le {x y z a b : ℝ} (h₁ : |x - z| ≤ a) (h₂ : |y - z| ≤ b) :
      |x - y| ≤ a + b := by
    have := abs_sub_le x z y
    rw [abs_sub_comm z y] at this
    linarith

omit [IsProbabilityMeasure P₁] in
/-- The middle step belongs to the second evolution. -/
lemma join_second (sh₁ : Steps P₁ (stepsOf K₁))
    (sh₂ : Steps P₂ (stepsOf K₂)) (hB : TwoSidedMotion Q B) (T : Test θ M L) (v : Fin m → ℝ)
    {s h t : ℝ} (jn : Joins P₂ (stepsOf K₂) s h) (s0 : 0 < s) (h0 : 0 < h) (hs : s + h ≤ 1)
    (t0 : 0 < t) (t1 : t ≤ 1) :
    ∫ z : Ω₁ × (Ω₂ × (Ω₂ × S)), θ (fun i => B z.2.2.2 (v i) - fullOutput (stepsOf K₁ t z.1)
        (fullOutput (stepsOf K₂ h z.2.1) (fullOutput (stepsOf K₂ s z.2.2.1) (B z.2.2.2))) 0)
        ∂P₁.prod (P₂.prod (P₂.prod Q)) = mixed P₁ K₁ P₂ K₂ Q B θ v (s + h) t := by
  have ev := (sh₁ S Q B hB).kernel
  have ck := ev.continuous t t0 t1
  have mk := ev.measurable t t0 t1
  have l0 := Level.of_motion hB
  have l1 := (l0.step sh₂ s0 (by linarith)).1
  have l2 := (l1.step sh₂ h0 (by linarith)).1
  have l3 := (l0.step sh₂ (add_pos s0 h0) hs).1
  have c := jn S Q B l0 hB.measurable
  let F : Ω₁ × (S × (ℝ → ℝ)) → ℝ := fun w =>
    θ fun i => B w.2.1 (v i) - out (stepsOf K₁ t w.1) w.2.2 0
  have mF : Measurable F := T.cont.measurable.comp (measurable_pi_iff.2 fun i =>
    ((measurable_pi_apply (v i)).comp (hB.measurable.comp (measurable_fst.comp
      measurable_snd))).sub ((measurable_pi_apply 0).comp (out_meas (mk.comp measurable_fst)
        (measurable_snd.comp measurable_snd))))
  let f : Ω₂ × (Ω₂ × S) → S × (ℝ → ℝ) := fun q => (q.2.2, fullOutput (stepsOf K₂ h q.1)
    (fullOutput (stepsOf K₂ s q.2.1) (B q.2.2)))
  let g : Ω₂ × S → S × (ℝ → ℝ) := fun p => (p.2, fullOutput (stepsOf K₂ (s + h) p.1) (B p.2))
  have af : AEMeasurable f (P₂.prod (P₂.prod Q)) := c.aemeasurable_fst
  have ag : AEMeasurable g (P₂.prod Q) := c.aemeasurable_snd
  have law : (P₁.prod (P₂.prod (P₂.prod Q))).map (Prod.map id f) =
      (P₁.prod (P₂.prod Q)).map (Prod.map id g) := by
    have a := Measure.map_prod_map_of_aemeasurable (μa := P₁) (μc := P₂.prod (P₂.prod Q))
      aemeasurable_id af
    have b := Measure.map_prod_map_of_aemeasurable (μa := P₁) (μc := P₂.prod Q)
      aemeasurable_id ag
    rw [← a, ← b, c.map_eq]
  have id₁ : IdentDistrib (Prod.map id f) (Prod.map id g) (P₁.prod (P₂.prod (P₂.prod Q)))
      (P₁.prod (P₂.prod Q)) :=
    ⟨measurable_fst.aemeasurable.prodMk af.comp_snd, measurable_fst.aemeasurable.prodMk ag.comp_snd,
      law⟩
  have r := (id₁.comp mF).integral_eq
  refine (integral_congr_ae ?_).trans (r.trans (integral_congr_ae ?_))
  · filter_upwards [ae_snd (P := P₁) l2.cont] with z hz
    simp only [Function.comp_apply, F, f, Prod.map, id]
    rw [full_eq_out (ck z.1) hz]
  · filter_upwards [ae_snd (P := P₁) l3.cont] with z hz
    simp only [Function.comp_apply, F, g, Prod.map, id]
    rw [full_eq_out (ck z.1) hz]

/-- **The telescope at dyadic parts.** The bound on the change is needed only at the points that
divide the interval into 2^i equal parts. -/
lemma constant_of_parts {J : ℝ → ℝ} {C h₀ a b : ℝ} (hh : 0 < h₀)
    (st : ∀ i j : ℕ, j + 1 ≤ 2 ^ i → (b - a) / 2 ^ i ≤ h₀ →
      |J (a + j * ((b - a) / 2 ^ i)) - J (a + j * ((b - a) / 2 ^ i) + (b - a) / 2 ^ i)| ≤
        C * ((b - a) / 2 ^ i) ^ (11 / 10 : ℝ) * (1 + |Real.log ((b - a) / 2 ^ i)|) ^ C)
    (hab : a < b) :
    J a = J b := by
  have d0 : 0 < b - a := sub_pos.2 hab
  have t1 : Tendsto (fun n : ℕ => (b - a) / (2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have t0 : Tendsto (fun n : ℕ => (b - a) / (2 : ℝ) ^ n) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨t1, .of_forall fun n => div_pos d0 (by positivity)⟩
  have t := ((error_small C).comp t0).const_mul (b - a)
  rw [mul_zero] at t
  have key : ∀ᶠ n : ℕ in atTop, |J a - J b| ≤ (b - a) * ((fun h : ℝ => C * h ^ (1 / 10 : ℝ) *
      (1 + |Real.log h|) ^ C) ∘ fun n : ℕ => (b - a) / (2 : ℝ) ^ n) n := by
    filter_upwards [t1.eventually_le_const hh] with p h1
    set n : ℕ := 2 ^ p with ndef
    have nc : (n : ℝ) = 2 ^ p := by rw [ndef]; push_cast; rfl
    have st := st p
    have n0 : (0 : ℝ) < n := by rw [nc]; positivity
    simp only [Function.comp_apply, ← nc] at st h1 ⊢
    set h := (b - a) / (n : ℝ) with hdef
    have hpos : 0 < h := div_pos d0 n0
    have nh : n * h = b - a := by rw [hdef]; field_simp
    set r := C * h ^ (11 / 10 : ℝ) * (1 + |Real.log h|) ^ C
    have ind : ∀ i : ℕ, i ≤ n → |J a - J (a + i * h)| ≤ i * r := by
      intro i
      induction i with
      | zero => intro _; simp
      | succ i ih =>
        intro hi
        have ih := ih (by omega)
        have s := st i hi h1
        have e : a + i * h + h = a + ((i + 1 : ℕ) : ℝ) * h := by push_cast; ring
        rw [e] at s
        have := abs_sub_le (J a) (J (a + i * h)) (J (a + ((i + 1 : ℕ) : ℝ) * h))
        push_cast at *
        linarith
    have fin := ind n le_rfl
    rw [nh, show a + (b - a) = b by ring] at fin
    refine fin.trans_eq ?_
    have p : h ^ (11 / 10 : ℝ) = h * h ^ (1 / 10 : ℝ) := by
      rw [show (11 / 10 : ℝ) = 1 + 1 / 10 by norm_num, Real.rpow_add hpos, Real.rpow_one]
    simp only [r]
    rw [p]
    calc (n : ℝ) * (C * (h * h ^ (1 / 10 : ℝ)) * (1 + |Real.log h|) ^ C)
        = n * h * (C * h ^ (1 / 10 : ℝ) * (1 + |Real.log h|) ^ C) := by ring
      _ = _ := by rw [nh]
  have z := ge_of_tendsto t key
  exact sub_eq_zero.1 (abs_nonpos_iff.1 z)

/-- **Equal tests.** From a Brownian profile, both evolutions give the same joint tests of the
profile at rational sites and the output at zero at time one. -/
theorem singles_eq (e₁ : Evolution P₁ K₁ 2) (e₂ : StepEvolution P₂ (stepsOf K₂) 2)
    (sh₁ : Steps P₁ (stepsOf K₁)) (sh₂ : Steps P₂ (stepsOf K₂)) (hB : TwoSidedMotion Q B)
    (pr : ReversiblePair P₂ (stepsOf K₂) Q B)
    (cr : ConfinedMaxima P₂ (transposed (stepsOf K₂)) Q fun σ x => -B σ x)
    (sc : StepComparison P₁ (stepsOf K₁) P₂ (stepsOf K₂) Q B) (hm : 1 ≤ m)
    (hψ : ∃ L : ℝ≥0, LipschitzWith L ψ) (cψ : HasCompactSupport ψ)
    (hφ : ∃ L : ℝ≥0, LipschitzWith L φ) (cφ : HasCompactSupport φ) (x : Fin m → ℚ) :
    single P₁ K₁ Q B (overLevel φ ψ) (fun i => (x i : ℝ)) 1 =
      single P₂ K₂ Q B (overLevel φ ψ) (fun i => (x i : ℝ)) 1 := by
  obtain ⟨M, L, T⟩ := overLevel_test hψ cψ hφ cφ
  set θ := overLevel φ ψ
  let v : Fin m → ℝ := fun i => x i
  have c₁ := single_cont sh₁ hB T v
  have c₂ := single_cont sh₂ hB T v
  suffices H : ∀ j : ℕ, 1 ≤ j →
      ∫ δ, single P₁ K₁ Q B θ (fun i => v i + δ) 1 ∂shiftLaw j =
        ∫ δ, single P₂ K₂ Q B θ (fun i => v i + δ) 1 ∂shiftLaw j by
    have z := zero_of_average (c₁.sub c₂) fun j hj => by
      have := integral_sub (shift_int j c₁) (shift_int j c₂)
      rw [H j hj, sub_self] at this
      exact this
    simpa [v, sub_eq_zero] using z
  intro j hj
  let J : ℝ → ℝ := fun s =>
    ∫ δ, mixed P₁ K₁ P₂ K₂ Q B θ (fun i => v i + δ) s (1 - s) ∂shiftLaw j
  -- the pairing is constant in the time of the change
  have const (p : ℕ) (hp : 1 ≤ p) (ε : ℝ) (hε : ε = 1 / 2 ^ (p + 1)) (ε0 : 0 < ε)
      (ε1 : ε < 1 / 2) : J ε = J (1 - ε) := by
    obtain ⟨C, h₀, hh, st⟩ := sc ψ m φ x j ε hm hj ε0 ε1 hψ cψ hφ cφ
    refine constant_of_parts (C := C) (h₀ := h₀) hh (fun i n hn h1 => ?_) (by linarith)
    have len : IsDyadic (1 - ε - ε) := by
      have : 1 - ε - ε = 1 - 1 / 2 ^ p := by rw [hε, pow_succ]; field_simp; ring
      rw [this]; exact dyadic_sub_pow p
    set h := (1 - ε - ε) / 2 ^ i with hdef
    have dh : IsDyadic h := dyadic_div i len
    have h0 : 0 < h := div_pos (by linarith) (by positivity)
    have tot : 2 ^ i * h = 1 - ε - ε := by rw [hdef]; field_simp
    have hn' : (n : ℝ) + 1 ≤ 2 ^ i := by exact_mod_cast hn
    have hs : ε ≤ ε + n * h := le_add_of_nonneg_right (by positivity)
    have hs' : ε + n * h ≤ 1 - ε - h := by nlinarith
    have ds : IsDyadic (ε + n * h) := dyadic_add (hε ▸ dyadic_pow _) (dyadic_mul n dh)
    set s := ε + n * h
    have jn := joins e₂ sh₂ ds dh (by linarith) h0 (by linarith)
    obtain ⟨i₁, i₂, b⟩ := st h s h0 h1 hs hs'
    rw [pairing_eq hB sh₁ sh₁ sh₂ (by linarith) (by linarith) h0 (by linarith) (by linarith)
        (by linarith) x hj i₁,
      pairing_eq hB sh₁ sh₂ sh₂ (by linarith) (by linarith) h0 (by linarith) (by linarith)
        (by linarith) x hj i₂] at b
    have a₁ (δ : ℝ) := join_first e₁ sh₁ sh₂ hB T (fun i => v i + δ) (s := s) (h := h)
      (t := 1 - s - h) (by linarith) (by linarith) h0 (by linarith) (by linarith)
    have a₂ (δ : ℝ) := join_second sh₁ sh₂ hB T (fun i => v i + δ) (s := s) (h := h)
      (t := 1 - s - h) jn (by linarith) h0 (by linarith) (by linarith) (by linarith)
    simp only [v, show h + (1 - s - h) = 1 - s by ring] at a₁
    simp only [v, show 1 - s - h = 1 - (s + h) by ring] at a₂ b
    simp only [show 1 - (s + h) = 1 - s - h by ring] at a₁ a₂ b
    simp only [θ] at a₁ a₂
    simp only [a₁, a₂] at b
    simpa only [J, v, θ, show 1 - (s + h) = 1 - s - h by ring] using b
  -- the two ends
  refine sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_forall_pos_le_add fun η hη => ?_))
  have M0 := T.pos
  have L0 := T.nonneg
  let c := L + 2 * M * m + 2
  have c0 : 0 < c := by positivity
  obtain ⟨s₀, a0, a1, early⟩ := early_end e₁ sh₁ sh₂ hB pr cr T (η := η / c) (by positivity)
  obtain ⟨C, hC, late⟩ := late_end (K₁ := K₁) (P₁ := P₁) (K₂ := K₂) (P₂ := P₂) sh₁ sh₂ hB T
  obtain ⟨p, hp, ε, hε, ε0, ε1, ε2, ε3⟩ : ∃ p : ℕ, 1 ≤ p ∧ ∃ ε : ℝ, ε = 1 / 2 ^ (p + 1) ∧
      0 < ε ∧ ε < 1 / 2 ∧ ε ≤ s₀ ∧ C * ε ^ (1 / 3 : ℝ) ≤ η / c := by
    set u := min (min (1 / 4) s₀) ((η / c / C) ^ (3 : ℝ)) with hu
    have u0 : 0 < u := by positivity
    have u1 : u ≤ 1 / 4 := (min_le_left _ _).trans (min_le_left _ _)
    obtain ⟨p, hp⟩ := exists_pow_lt_of_lt_one u0 (by norm_num : (1 / 2 : ℝ) < 1)
    have le : (1 : ℝ) / 2 ^ (p + 1) ≤ u := by
      rw [one_div_pow] at hp
      refine le_trans ?_ hp.le
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by omega))
    refine ⟨p, ?_, _, rfl, by positivity, by linarith,
      le.trans ((min_le_left _ _).trans (min_le_right _ _)), ?_⟩
    · by_contra h
      obtain rfl : p = 0 := by omega
      norm_num at hp
      linarith
    · have := Real.rpow_le_rpow (z := 1 / 3) (by positivity)
        (le.trans (min_le_right (min (1 / 4) s₀) ((η / c / C) ^ (3 : ℝ)))) (by norm_num)
      rw [← Real.rpow_mul (by positivity), show (3 : ℝ) * (1 / 3) = 1 by norm_num,
        Real.rpow_one, le_div_iff₀ hC] at this
      linarith
  have jl := joins e₂ sh₂ (hε ▸ dyadic_sub_pow (p + 1) : IsDyadic (1 - ε))
    (hε ▸ dyadic_pow (p + 1) : IsDyadic ε) (by linarith) ε0 (by linarith)
  have b₁ := shift_close hj (mixed_cont sh₁ sh₂ hB T v ε0 (by linarith)
    (show 0 < 1 - ε by linarith) (by linarith)) c₁ fun δ _ => early (fun i => v i + δ) ε ε0 ε2
  have b₂ := shift_close hj (mixed_cont sh₁ sh₂ hB T v (show 0 < 1 - ε by linarith)
    (by linarith) (show 0 < 1 - (1 - ε) by linarith) (by linarith)) c₂ fun δ _ =>
      late (fun i => v i + δ) (1 - ε) (by linarith) (by linarith)
        (by rwa [show 1 - (1 - ε) = ε by ring])
  rw [show 1 - (1 - ε) = ε by ring] at b₂
  have k := const p hp ε hε ε0 ε1
  simp only [J, show 1 - (1 - ε) = ε by ring] at k
  rw [k] at b₁
  have tot : (L + 2 * M * m) * (η / c) + η / c + η / c = η := by
    rw [show (L + 2 * M * m) * (η / c) + η / c + η / c = c * (η / c) by simp only [c]; ring]
    field_simp
  have z := abs_sub_le (∫ δ, single P₁ K₁ Q B θ (fun i => v i + δ) 1 ∂shiftLaw j)
    (∫ δ, mixed P₁ K₁ P₂ K₂ Q B θ (fun i => v i + δ) (1 - ε) ε ∂shiftLaw j)
    (∫ δ, single P₂ K₂ Q B θ (fun i => v i + δ) 1 ∂shiftLaw j)
  rw [abs_sub_comm] at b₁
  linarith

end TetrominoDeposition.Goe.StepEqual
