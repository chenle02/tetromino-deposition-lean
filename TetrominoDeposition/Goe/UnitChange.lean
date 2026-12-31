/-
Le Chen. The change to the final units, proof of Goe.UnitChangeTarget: an evolution of rate D
with mean current h Λ p² / 2 becomes one of rate two with mean current h p² / 4 after division
of the rewards by σ and of the sites by ℓ. Each property is proved for every σ, ℓ > 0. Book,
Chapter 18.
-/
module

public import TetrominoDeposition.Goe.EvolutionTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped NNReal

namespace TetrominoDeposition.Goe.Units

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {K : Ω → Field} {σ ℓ : ℝ}

/-! ### The change of a kernel and of a field -/

/-- A kernel in the new units. -/
def unitKernel (σ ℓ : ℝ) (k : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ := fun x y => σ⁻¹ * k (ℓ * x) (ℓ * y)

lemma kernel_meas (σ ℓ : ℝ) : Measurable (unitKernel σ ℓ) := by
  refine measurable_pi_iff.2 fun x => measurable_pi_iff.2 fun y => ?_
  have h : Measurable fun k : ℝ → ℝ → ℝ => k (ℓ * x) (ℓ * y) :=
    (measurable_pi_apply (ℓ * y)).comp (measurable_pi_apply (ℓ * x))
  exact h.const_mul σ⁻¹

lemma field_meas (σ ℓ : ℝ) : Measurable (unitField σ ℓ) := by
  refine measurable_pi_iff.2 fun s => measurable_pi_iff.2 fun x => measurable_pi_iff.2 fun t =>
    measurable_pi_iff.2 fun y => ?_
  have h : Measurable fun K : Field => K s (ℓ * x) t (ℓ * y) :=
    (measurable_pi_apply (ℓ * y)).comp ((measurable_pi_apply t).comp
      ((measurable_pi_apply (ℓ * x)).comp (measurable_pi_apply s)))
  exact h.const_mul σ⁻¹

lemma slab_unit (a b : ℝ) (K : Field) :
    slab a b (unitField σ ℓ K) = unitField σ ℓ (slab a b K) := by
  funext s x t y
  simp only [slab, unitField]
  split_ifs <;> simp

/-- The composition law in the new units. -/
lemma greatest_unit (hσ : 0 < σ) (hℓ : 0 < ℓ) {f : ℝ → ℝ} {g : ℝ → ℝ} {v : ℝ}
    (h : IsGreatest (range fun w => f w + g w) v) :
    IsGreatest (range fun w => σ⁻¹ * f (ℓ * w) + σ⁻¹ * g (ℓ * w)) (σ⁻¹ * v) := by
  obtain ⟨⟨w, hw⟩, up⟩ := h
  refine ⟨⟨w / ℓ, ?_⟩, ?_⟩
  · simp only [mul_div_cancel₀ w hℓ.ne', ← hw, mul_add]
  · rintro _ ⟨w, rfl⟩
    have := up ⟨ℓ * w, rfl⟩
    simp only [← mul_add]
    exact mul_le_mul_of_nonneg_left this (inv_pos.2 hσ).le

/-- The forward action in the new units. The input σ H(x/ℓ) in the old units is H in the new. -/
lemma forward_unit (hσ : 0 < σ) (hℓ : 0 < ℓ) (k : ℝ → ℝ → ℝ) (H : ℝ → ℝ) (y : ℝ) :
    forward (unitKernel σ ℓ k) H y = σ⁻¹ * forward k (fun x => σ * H (x / ℓ)) (ℓ * y) := by
  unfold forward unitKernel
  rw [Real.mul_iSup_of_nonneg (inv_pos.2 hσ).le]
  refine (Equiv.mulLeft₀ ℓ hℓ.ne').iSup_congr fun x => ?_
  change σ⁻¹ * (σ * H (ℓ * x / ℓ) + k (ℓ * x) (ℓ * y)) = H x + σ⁻¹ * k (ℓ * x) (ℓ * y)
  rw [mul_div_cancel_left₀ x hℓ.ne', mul_add, inv_mul_cancel_left₀ hσ.ne']

/-! ### The Brownian input -/

/-- Rewards times σ and sites times ℓ: the rate V' becomes V with V ℓ = σ² V'. -/
lemma line_unit {S : Type*} [MeasurableSpace S] {Q : Measure S} {V V' : ℝ≥0} {B : S → ℝ → ℝ}
    (hℓ : 0 < ℓ) (hV : (V : ℝ) * ℓ = σ ^ 2 * V') (hB : LineBrownian Q V' B) :
    LineBrownian Q V fun s x => σ * B s (x / ℓ) where
  measurable := measurable_pi_iff.2 fun x =>
    ((measurable_pi_apply (x / ℓ)).comp hB.measurable).const_mul _
  continuous s := continuous_const.mul ((hB.continuous s).comp (continuous_id.div_const ℓ))
  pinned s := by simp [hB.pinned]
  independent n t ht := by
    have := (hB.independent n (fun i => t i / ℓ) fun i j h =>
      div_le_div_of_nonneg_right (ht h) hℓ.le).comp (fun _ x => σ * x)
        fun _ => measurable_const.mul measurable_id
    convert this using 2 with i
    ext s
    simp [mul_sub]
  gaussian x y h := by
    have g := hB.gaussian (x / ℓ) (y / ℓ) (div_le_div_of_nonneg_right h hℓ.le)
    refine ⟨?_, ?_⟩
    · exact (g.aemeasurable.const_mul σ).congr (.of_forall fun s => by simp [mul_sub])
    · have e : (fun s => σ * B s (y / ℓ) - σ * B s (x / ℓ)) =
          (σ * ·) ∘ fun s => B s (y / ℓ) - B s (x / ℓ) := by ext s; simp [mul_sub]
      rw [e, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) g.aemeasurable, g.map_eq,
        gaussianReal_map_const_mul, mul_zero]
      congr 1
      ext
      have h1 : 0 ≤ y - x := sub_nonneg.2 h
      have h2 : 0 ≤ y / ℓ - x / ℓ := by rw [← sub_div]; positivity
      push_cast [Real.coe_toNNReal _ h1, Real.coe_toNNReal _ h2]
      field_simp
      linear_combination (x - y) * hV

/-! ### The strip -/

theorem strip_unit {k : ℝ → Ω → ℝ → ℝ → ℝ} (hσ : 0 < σ) (hℓ : 0 < ℓ) (h : QuadraticStrip P k) :
    QuadraticStrip P fun t ω => unitKernel σ ℓ (k t ω) := by
  obtain ⟨c, C, n, hc, hC, H⟩ := h
  have hN : 0 < ⌈ℓ⌉₊ := Nat.ceil_pos.2 hℓ
  refine ⟨c * ℓ ^ 2 / σ, C * ℓ ^ 2 / σ + C / σ + ⌈ℓ⌉₊ * C, n, by positivity, by positivity, ?_⟩
  intro t a u ht hu
  set r := t ^ (2 / 3 : ℝ) with hr
  have r0 : 0 < r := by positivity
  refine (measure_mono (t := ⋃ j ∈ Finset.range ⌈ℓ⌉₊, {ω | ¬ ∀ y ∈ Icc (ℓ * a + j * r)
    (ℓ * a + j * r + r), ∀ x : ℝ,
      -(C * ((y - x) ^ 2 / t)) - C * t ^ (1 / 3 : ℝ) * u ^ n ≤ k t ω x y ∧
      k t ω x y ≤ -(c * ((y - x) ^ 2 / t)) + C * t ^ (1 / 3 : ℝ) * u ^ n}) ?_).trans ?_
  · intro ω hω
    by_contra hn
    simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_not, Finset.mem_range] at hn
    refine hω fun y hy x => ?_
    -- the piece of the output ℓ y
    let z := ℓ * (y - a) / r
    have z0 : 0 ≤ z := by have := sub_nonneg.2 hy.1; positivity
    have z1 : z ≤ ℓ := by
      rw [div_le_iff₀ r0]; exact mul_le_mul_of_nonneg_left (by linarith [hy.2]) hℓ.le
    have hz : ℓ * y = ℓ * a + z * r := by simp only [z]; field_simp; ring
    obtain ⟨j, hj, lo, hi⟩ : ∃ j < ⌈ℓ⌉₊, (j : ℝ) ≤ z ∧ z ≤ j + 1 := by
      rcases z0.eq_or_lt with e | p
      · exact ⟨0, hN, by simp [← e], by simp [← e]⟩
      · have q : 0 < ⌈z⌉₊ := Nat.ceil_pos.2 p
        have e : ((⌈z⌉₊ - 1 : ℕ) : ℝ) = ⌈z⌉₊ - 1 := by push_cast [Nat.cast_sub q]; ring
        refine ⟨⌈z⌉₊ - 1, by have := Nat.ceil_mono z1; omega, ?_, ?_⟩
        · rw [e]; linarith [Nat.ceil_lt_add_one z0]
        · rw [e]; linarith [Nat.le_ceil z]
    have b := hn j hj (ℓ * y) ⟨by rw [hz]; gcongr, by rw [hz]; nlinarith⟩ (ℓ * x)
    have sq : (ℓ * y - ℓ * x) ^ 2 / t = ℓ ^ 2 * ((y - x) ^ 2 / t) := by ring
    rw [sq] at b
    have A : 0 ≤ (y - x) ^ 2 / t := by positivity
    have E : 0 ≤ t ^ (1 / 3 : ℝ) * u ^ n := by positivity
    have s := inv_pos.2 hσ
    have lo' := mul_le_mul_of_nonneg_left b.1 s.le
    have hi' := mul_le_mul_of_nonneg_left b.2 s.le
    have w1 : 0 ≤ (C / σ + ⌈ℓ⌉₊ * C) * ((y - x) ^ 2 / t) := by positivity
    have w2 : 0 ≤ (C * ℓ ^ 2 / σ + ⌈ℓ⌉₊ * C) * (t ^ (1 / 3 : ℝ) * u ^ n) := by positivity
    simp only [unitKernel]
    constructor
    · refine le_trans ?_ lo'
      simp only [div_eq_mul_inv] at w1 w2 ⊢
      linarith
    · refine hi'.trans ?_
      simp only [div_eq_mul_inv] at w1 w2 ⊢
      linarith
  · have H' (j : ℕ) := H t (ℓ * a + j * r) u ht hu
    simp only [← hr] at H'
    refine (measure_biUnion_finset_le _ _).trans
      ((Finset.sum_le_sum fun j _ => H' j).trans ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity), ← mul_assoc]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    have : 0 ≤ C * ℓ ^ 2 / σ + C / σ := by positivity
    linarith

/-! ### The agreement -/

theorem agreement_unit {k : ℝ → Ω → ℝ → ℝ → ℝ} (hℓ : 0 < ℓ) (σ : ℝ) (h : RectangleAgreement P k) :
    RectangleAgreement P fun t ω => unitKernel σ ℓ (k t ω) := by
  obtain ⟨C, c, τ, hC, hc, h0, h1, H⟩ := h
  have cont {f : ℝ → ℝ → ℝ} (hf : Continuous (uncurry f)) :
      Continuous (uncurry (unitKernel σ ℓ f)) :=
    continuous_const.mul (hf.comp ((continuous_const.mul continuous_fst).prodMk
      (continuous_const.mul continuous_snd)))
  let L := max 1 ℓ
  have L1 : 1 ≤ L := le_max_left _ _
  have L0 : 0 < L := one_pos.trans_le L1
  -- from the parameter R₀ on, the old statement applies at ℓ R
  let R₀ := max (L ^ (2 / τ)) ℓ⁻¹
  let c' := min c (c * ℓ ^ c)
  have hc' : 0 < c' := lt_min hc (by positivity)
  refine ⟨C * L + Real.exp (c' * R₀ ^ c'), c', τ / 2, by positivity, hc', by positivity,
    by linarith, ?_⟩
  intro t M R ht ht1 hM hR n a b hn len sep
  set r := t ^ (2 / 3 : ℝ) with hr
  have r0 : 0 < r := by positivity
  have R0 : 0 < R := one_pos.trans_le hR
  rcases le_or_gt R₀ R with big | small
  · have lR : 1 ≤ ℓ * R := by
      have : ℓ⁻¹ ≤ R := (le_max_right _ _).trans big
      calc (1 : ℝ) = ℓ * ℓ⁻¹ := (mul_inv_cancel₀ hℓ.ne').symm
        _ ≤ ℓ * R := mul_le_mul_of_nonneg_left this hℓ.le
    obtain ⟨T, mT, U, pU, κ, copy, cκ, cc, lκ, lc, ind, cost⟩ :=
      H t (L * M) (ℓ * R) ht ht1 (one_le_mul_of_one_le_of_one_le L1 hM) lR n
        (fun i => ℓ * a i) (fun i => ℓ * b i) hn
        (fun i => ⟨mul_le_mul_of_nonneg_left (len i).1 hℓ.le, by
          calc ℓ * b i - ℓ * a i = ℓ * (b i - a i) := by ring
            _ ≤ L * (M * r) := mul_le_mul (le_max_right _ _) (len i).2
                (sub_nonneg.2 (len i).1) L0.le
            _ = L * M * r := by ring⟩)
        (fun i j hij => by
          have d := Set.disjoint_left.1 (sep hij)
          refine Set.disjoint_left.2 fun z hz hz' => ?_
          have back {u v : ℝ} (hz : z ∈ Icc (ℓ * u - ℓ * R * r) (ℓ * v + ℓ * R * r)) :
              z / ℓ ∈ Icc (u - R * r) (v + R * r) :=
            ⟨by rw [le_div_iff₀ hℓ]; linarith [hz.1], by rw [div_le_iff₀ hℓ]; linarith [hz.2]⟩
          exact d (back hz) (back hz'))
    refine ⟨T, mT, U, pU, fun θ => unitKernel σ ℓ (κ θ), fun i θ => unitKernel σ ℓ (copy i θ),
      fun θ => cont (cκ θ), fun i θ => cont (cc i θ), lκ.comp (kernel_meas σ ℓ),
      fun i => (lc i).comp (kernel_meas σ ℓ), ind.comp (fun _ => unitKernel σ ℓ)
        fun _ => kernel_meas σ ℓ, ?_⟩
    refine (measure_mono ?_).trans (cost.trans (ENNReal.ofReal_le_ofReal ?_))
    · intro θ hθ hall
      refine hθ fun i y hy x hx => ?_
      have := hall i (ℓ * y) ⟨mul_le_mul_of_nonneg_left hy.1 hℓ.le,
        mul_le_mul_of_nonneg_left hy.2 hℓ.le⟩ (ℓ * x) ?_
      · simp only [unitKernel, this]
      · have e1 : L ≤ R ^ (τ / 2) := by
          have : L ^ (2 / τ) ≤ R := (le_max_left _ _).trans big
          calc L = (L ^ (2 / τ)) ^ (τ / 2) := by
                rw [← Real.rpow_mul L0.le, show 2 / τ * (τ / 2) = 1 by field_simp, Real.rpow_one]
            _ ≤ R ^ (τ / 2) := Real.rpow_le_rpow (by positivity) this (by positivity)
        have e2 : ℓ ≤ ℓ ^ τ * L := by
          calc ℓ = ℓ ^ τ * ℓ ^ (1 - τ) := by rw [← Real.rpow_add hℓ]; simp
            _ ≤ ℓ ^ τ * L := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              calc ℓ ^ (1 - τ) ≤ L ^ (1 - τ) :=
                    Real.rpow_le_rpow hℓ.le (le_max_right _ _) (by linarith)
                _ ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le L1 (by linarith)
                _ = L := Real.rpow_one L
        have e3 : ℓ * R ^ (τ / 2) ≤ (ℓ * R) ^ τ := by
          calc ℓ * R ^ (τ / 2) ≤ ℓ ^ τ * L * R ^ (τ / 2) := by gcongr
            _ ≤ ℓ ^ τ * R ^ (τ / 2) * R ^ (τ / 2) := by gcongr
            _ = (ℓ * R) ^ τ := by
              rw [mul_assoc, ← Real.rpow_add R0, add_halves, Real.mul_rpow hℓ.le R0.le]
        calc |ℓ * x - ℓ * y| = ℓ * |x - y| := by rw [← mul_sub, abs_mul, abs_of_pos hℓ]
          _ ≤ ℓ * (R ^ (τ / 2) * r) := mul_le_mul_of_nonneg_left hx hℓ.le
          _ = ℓ * R ^ (τ / 2) * r := by ring
          _ ≤ (ℓ * R) ^ τ * r := by gcongr
    · have e : c' * R ^ c' ≤ c * (ℓ * R) ^ c := by
        calc c' * R ^ c' ≤ c * ℓ ^ c * R ^ c :=
              mul_le_mul (min_le_right _ _) (Real.rpow_le_rpow_of_exponent_le hR (min_le_left _ _))
                (by positivity) (by positivity)
          _ = c * (ℓ * R) ^ c := by rw [Real.mul_rpow hℓ.le R0.le]; ring
      have e' : Real.exp (-(c * (ℓ * R) ^ c)) ≤ Real.exp (-(c' * R ^ c')) :=
        Real.exp_le_exp.2 (neg_le_neg e)
      have f : C * (L * M + 1) ≤ (C * L + Real.exp (c' * R₀ ^ c')) * (M + 1) := by
        have : 0 ≤ Real.exp (c' * R₀ ^ c') * (M + 1) := by positivity
        nlinarith
      exact mul_le_mul f e' (Real.exp_pos _).le (by positivity)
  · -- for small R any coupling will do: take the one for points far apart
    obtain ⟨T, mT, U, pU, κ, copy, cκ, cc, lκ, lc, ind, -⟩ :=
      H t 1 1 ht ht1 le_rfl le_rfl n (fun i => (i : ℝ) * (4 * r)) (fun i => (i : ℝ) * (4 * r)) hn
        (fun i => ⟨le_rfl, by simp only [sub_self]; positivity⟩)
        (fun i j hij => by
          refine Set.disjoint_left.2 fun z hz hz' => ?_
          have ne : (i : ℕ) ≠ j := fun e => hij (Fin.ext e)
          rcases Nat.lt_or_gt_of_ne ne with l | l
          · have : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast l
            nlinarith [hz.2, hz'.1]
          · have : ((j : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast l
            nlinarith [hz.1, hz'.2])
    refine ⟨T, mT, U, pU, fun θ => unitKernel σ ℓ (κ θ), fun i θ => unitKernel σ ℓ (copy i θ),
      fun θ => cont (cκ θ), fun i θ => cont (cc i θ), lκ.comp (kernel_meas σ ℓ),
      fun i => (lc i).comp (kernel_meas σ ℓ), ind.comp (fun _ => unitKernel σ ℓ)
        fun _ => kernel_meas σ ℓ, ?_⟩
    refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : c' * R ^ c' ≤ c' * R₀ ^ c' :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow R0.le small.le hc'.le) hc'.le
    calc (1 : ℝ) ≤ Real.exp (c' * R₀ ^ c' + -(c' * R ^ c')) := Real.one_le_exp (by linarith)
      _ = Real.exp (c' * R₀ ^ c') * 1 * Real.exp (-(c' * R ^ c')) := by rw [Real.exp_add]; ring
      _ ≤ (C * L + Real.exp (c' * R₀ ^ c')) * (M + 1) * Real.exp (-(c' * R ^ c')) := by
        have : 0 ≤ C * L := by positivity
        gcongr <;> linarith

/-! ### The evolution and the mean current -/

/-- An evolution in new units, for V ℓ = σ² V'. -/
theorem evolution_unit {V V' : ℝ≥0} (hσ : 0 < σ) (hℓ : 0 < ℓ) (hV : (V : ℝ) * ℓ = σ ^ 2 * V')
    (h : Evolution P K V) : Evolution P (fun ω => unitField σ ℓ (K ω)) V' where
  measurable := (field_meas σ ℓ).comp h.measurable
  off ω s x t y hts := by simp [unitField, h.off ω s _ t _ hts]
  continuous ω := by
    have g : Continuous fun p : (ℝ × ℝ) × ℝ × ℝ => ((p.1.1, ℓ * p.1.2), (p.2.1, ℓ * p.2.2)) := by
      fun_prop
    exact continuousOn_const.mul ((h.continuous ω).comp g.continuousOn fun p hp => hp)
  translation a b := by
    have := (h.translation a (ℓ * b)).comp (field_meas σ ℓ)
    convert this using 1
    · funext ω s x t y
      simp [unitField, mul_add]
    · rfl
  slabs n r hr := by
    have := (h.slabs n r hr).comp (fun _ => unitField σ ℓ) fun _ => field_meas σ ℓ
    convert this using 2 with i
    funext ω
    exact slab_unit _ _ _
  composition s r t hsr hrt := by
    filter_upwards [h.composition s r t hsr hrt] with ω hω x y
    exact greatest_unit (f := fun w => K ω s (ℓ * x) r w) (g := fun w => K ω r w t (ℓ * y)) hσ hℓ
      (hω (ℓ * x) (ℓ * y))
  strip := strip_unit hσ hℓ h.strip
  agreement := agreement_unit hℓ σ h.agreement
  zeroDrift t ht S _ Q _ B hB := by
    have m : Measurable fun (G : ℝ → ℝ) y => σ⁻¹ * G (ℓ * y) :=
      measurable_pi_iff.2 fun y => (measurable_pi_apply (ℓ * y)).const_mul _
    have := (h.zeroDrift t ht S Q _ (line_unit hℓ hV hB)).comp m
    convert this using 1
    · funext q y
      have e (z : ℝ) := forward_unit hσ hℓ (step t (K q.1)) (B q.2) z
      change forward (unitKernel σ ℓ (step t (K q.1))) (B q.2) y -
        forward (unitKernel σ ℓ (step t (K q.1))) (B q.2) 0 = _
      rw [e, e, mul_zero, ← mul_sub]
      rfl
    · funext s y
      simp [mul_div_cancel_left₀ y hℓ.ne', inv_mul_cancel_left₀ hσ.ne']

/-- The mean current in new units: m becomes m σ / ℓ². -/
theorem mean_unit {V V' : ℝ≥0} {m : ℝ} (hσ : 0 < σ) (hℓ : 0 < ℓ)
    (hV : (V : ℝ) * ℓ = σ ^ 2 * V') (h : MeanCurrent P K V m) :
    MeanCurrent P (fun ω => unitField σ ℓ (K ω)) V' (m * σ / ℓ ^ 2) := by
  intro t p ht S _ Q _ B hB
  obtain ⟨i, v⟩ := h t (σ * p / ℓ) ht S Q _ (line_unit hℓ hV hB)
  have e (q : Ω × S) :
      forward (step t (unitField σ ℓ (K q.1))) (fun x => B q.2 x + p * x) 0 =
        σ⁻¹ * forward (step t (K q.1)) (fun x => σ * B q.2 (x / ℓ) + σ * p / ℓ * x) 0 := by
    have := forward_unit hσ hℓ (step t (K q.1)) (fun x => B q.2 x + p * x) 0
    rw [mul_zero] at this
    refine this.trans ?_
    congr 2
    funext x
    ring
  simp only [e]
  refine ⟨i.const_mul _, ?_⟩
  rw [integral_const_mul, v]
  field_simp

/-- **The change of units.** -/
theorem unitChange : UnitChangeTarget := by
  intro Ω _ P _ K D Λ hD hΛ he hm
  have d0 : (0 : ℝ) < D := hD
  have s0 : 0 < flatScale D Λ := by unfold flatScale; positivity
  have l0 : 0 < unitLength D Λ := by unfold unitLength; positivity
  have cube : flatScale D Λ ^ 3 = Λ * (D : ℝ) ^ 2 / 2 := by
    unfold flatScale
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have rate : (D : ℝ) * unitLength D Λ = flatScale D Λ ^ 2 * (2 : ℝ≥0) := by
    unfold unitLength
    push_cast
    field_simp
  refine ⟨evolution_unit s0 l0 rate he, ?_⟩
  have := mean_unit s0 l0 rate hm
  have e : Λ / 2 * flatScale D Λ / unitLength D Λ ^ 2 = 1 / 4 := by
    unfold unitLength
    field_simp
    nlinarith [cube]
  rwa [e] at this

end TetrominoDeposition.Goe.Units
