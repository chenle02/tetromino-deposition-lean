/-
Le Chen. T:sh-order. The cost of the event, the moments of the gain, distant
inputs and the grid of integer times. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Gains.Safe

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory Set Filter

namespace TetrominoDeposition.Sh

open Graphical Cell Endgame

universe u

namespace Gains

variable {ρ v A z m r : ℝ} {s : Time} {y : ℤ}
variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {μ : Gaussian.Law} [IsProbabilityMeasure μ] {b : ℝ → ℝ} {C c t₀ : ℝ}

lemma good_ae (hN : Clocks P N) (μ : Gaussian.Law) [IsProbabilityMeasure μ] :
    ∀ᵐ w ∂μ.prod P, good (N w.2) :=
  Measure.quasiMeasurePreserving_snd.ae (depth_and_good hN).2

omit [IsProbabilityMeasure P] in
lemma record_meas (hN : Clocks P N) :
    Measurable fun w : Profile ℝ × Ω => (((N w.2, full), w.1) : (Counts × Bits) × Profile ℝ) :=
  ((hN.1.comp measurable_snd).prodMk measurable_const).prodMk measurable_fst

lemma run_ae (hN : Clocks P N) (hρ : ρ ∈ Icc (0 : ℝ) 1) (s : Time) (y : ℤ) :
    AEMeasurable (fun w : Profile ℝ × Ω => run ρ (N w.2) full 0 w.1 s y) (μ.prod P) := by
  obtain ⟨⟨R, hR, he⟩, -⟩ := slabPaths.2.2.2.2.1 ρ hρ s y
  refine (hR.comp (record_meas hN)).aemeasurable.congr ?_
  filter_upwards [good_ae hN μ] with w hw using he _ _ _ hw

lemma gain_ae (hN : Clocks P N) (hρ : ρ ∈ Icc (0 : ℝ) 1) (s : Time) (y : ℤ) :
    AEMeasurable (gainAt ρ v N s y) (μ.prod P) := by
  have h := ((run_ae (μ := μ) hN hρ s y).sub_const (s * v)).sub
    (measurable_fst.eval (a := y) : Measurable fun w : Profile ℝ × Ω => w.1 y).aemeasurable
  exact h.congr (.of_forall fun w => (gain_eq (ρ := ρ) (v := v)).symm)

lemma loss_ae (hN : Clocks P N) (hρ : ρ ∈ Icc (0 : ℝ) 1) (k : Cut) (s : Time) (y : ℤ)
    (hr : 0 ≤ r) : AEMeasurable (lossAt ρ N k s y r) (μ.prod P) := by
  obtain ⟨-, h⟩ := slabPaths.2.2.2.2.1 ρ hρ s y
  obtain ⟨⟨R, hR, he⟩, -⟩ := h k r hr
  refine (run_ae hN hρ s y).sub ((hR.comp (record_meas hN)).aemeasurable.congr ?_)
  filter_upwards [good_ae hN μ] with w hw using he _ _ _ hw

/-- The event fails with probability at most K z^(-M), uniformly in the clock space. -/
def SafeCost (ρ v : ℝ) (b : ℝ → ℝ) (A C c t₀ : ℝ) (μ : Gaussian.Law) : Prop :=
  ∀ M : ℝ, 0 < M → ∃ K t₁ : ℝ, 0 < K ∧
    OnSlabs.{u} ρ v b C c t₀ t₁ fun _ _ P N t s y =>
      Sized A (b t) (b (2 * t)) ∧ b t ≤ t ∧ ∀ z : ℝ, 1 ≤ z →
        (μ.prod P).real {w | ¬Safe ρ v A (b t) (b (2 * t)) (N w.2) s y z w.1} ≤ K * z ^ (-M)

lemma safe_cost (hA : 1 ≤ A) (hC : 0 < C) (hc : 0 < c) (hb : SlabScale b A t₀)
    (ho : Oscillation μ) : SafeCost.{u} ρ v b A C c t₀ μ := by
  intro M hM
  obtain ⟨G, hG, hg⟩ := profile_tail ho hA hM
  obtain ⟨K, hK, hk⟩ := exp_price hc hM
  refine ⟨G + (C * K + C * K), t₀, by positivity, ?_⟩
  intro Ω _ P _ N hN hT t ht s hs y
  obtain ⟨h1, h2, h3, h4⟩ := hb t ht
  refine ⟨⟨h1, h3, h4⟩, h2, fun z hz => ?_⟩
  let U := {ω | excess ρ v (N ω) s y (b (2 * t)) z}
  let V := {ω | z * b (2 * t) < s * v - run ρ (N ω) full 0 0 s y}
  let G' := {X : Profile ℝ | ¬linearProfile A (b t) z y X}
  have cov : (μ.prod P).real {w | ¬Safe ρ v A (b t) (b (2 * t)) (N w.2) s y z w.1} ≤
      (μ.prod P).real ((G' ×ˢ univ) ∪ (univ ×ˢ (U ∪ V))) := by
    apply real_cover
    filter_upwards [good_ae hN μ] with w hw he
    by_contra h
    exact he ⟨hw, Classical.byContradiction fun h' => h (.inl ⟨h', trivial⟩),
      fun h' => h (.inr ⟨trivial, .inl h'⟩),
      le_of_not_gt fun h' => h (.inr ⟨trivial, .inr h'⟩)⟩
  refine (cov.trans (measureReal_union_le _ _)).trans ?_
  rw [measureReal_prod_prod, measureReal_prod_prod, probReal_univ, probReal_univ, one_mul,
    mul_one, add_mul, add_mul, mul_assoc C]
  have hx : C * Real.exp (-(c * z)) ≤ C * (K * z ^ (-M)) := by
    rw [← neg_mul]; exact mul_le_mul_of_nonneg_left (hk z hz) hC.le
  obtain ⟨p1, p2⟩ := hT t ht s hs y z hz
  exact add_le_add (hg _ _ h1 hz _) (real_union_two (p1.trans hx) (p2.trans hx))

lemma moments (hρ : ρ ∈ Icc (0 : ℝ) 1) (hA : 1 ≤ A) (hsafe : SafeCost.{u} ρ v b A C c t₀ μ) :
    GainMoments.{u} ρ v b C c t₀ μ := by
  intro q hq
  have hq' := zero_lt_one.trans_le hq
  obtain ⟨K, t₁, hK, h⟩ := hsafe (2 * q) (by positivity)
  have hw := zero_lt_one.trans_le (wide_one A)
  refine ⟨2 * (K + 1) * wide A ^ q, t₁, by positivity, ?_⟩
  intro Ω _ P _ N hN hT t ht s hs y
  obtain ⟨hb, -, h⟩ := h Ω P N hN hT t ht s hs y
  have hp := zero_lt_one.trans_le hb.1
  have hm := power_moment (gain_ae (v := v) hN hρ s y) hq' hK (mul_pos hw hp)
    (fun z hz => le_trans (measureReal_mono
      (s₂ := {w | ¬Safe ρ v A (b t) (b (2 * t)) (N w.2) s y z w.1}) fun w hu hs' =>
        (not_lt_of_ge (norm hρ hA hb hz hs' : |gainAt ρ v N s y w| ≤ _)) hu) (h z hz))
  refine ⟨hm.1, hm.2.1, hm.2.2.trans_eq ?_⟩
  rw [Real.mul_rpow hw.le hp.le, ← mul_assoc (2 * (K + 1))]

lemma distant (hρ : ρ ∈ Icc (0 : ℝ) 1) (hA : 1 ≤ A) (hsafe : SafeCost.{u} ρ v b A C c t₀ μ) :
    DistantInputs.{u} ρ v b C c t₀ μ := by
  intro M hM
  obtain ⟨F, t₁, hF, h⟩ := hsafe M hM
  let K := 2 * wide A
  have hk : 0 < K := mul_pos (by norm_num) (zero_lt_one.trans_le (wide_one A))
  refine ⟨(F + 1) * K ^ M, t₁, by positivity, ?_⟩
  intro Ω _ P _ N hN hT t ht s hs y m hm
  obtain ⟨hb, -, h⟩ := h Ω P N hN hT t ht s hs y
  have hm' := zero_lt_one.trans_le hm
  rw [mul_assoc, ← div_power hm' hk]
  by_cases hz : 1 ≤ m / K
  · refine (le_trans (measureReal_mono ?_) (h _ hz)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    exact fun _ he hw => start_stays hρ hA hb hz hw (mul_div_cancel₀ _ hk.ne').le he
  · refine (real_one _ _).trans (one_le_mul_of_one_le_of_one_le (by linarith) ?_)
    rw [Real.rpow_neg (by positivity)]
    exact (one_le_inv₀ (by positivity)).mpr
      (Real.rpow_le_one (by positivity) (le_of_not_ge hz) hM.le)

/-- The union over the integer times up to 2t and the two sites next to the boundary. -/
lemma grid (hρ : ρ ∈ Icc (0 : ℝ) 1) (hA : 1 ≤ A) {t : ℕ} {F : ℝ} (hb : Sized A (b t) (b (2 * t)))
    (ht : b t ≤ t) (hF : 0 < F)
    (hp : ∀ s : Time, s ≤ 2 * (t : Time) → ∀ y : ℤ,
      (μ.prod P).real {w | ¬Safe ρ v A (b t) (b (2 * t)) (N w.2) s y z w.1} ≤ F)
    (hs : s ≤ 2 * (t : Time)) (hz : 1 ≤ z) (hm : reach A v * z ≤ m) (k : Cut) :
    (μ.prod P).real (exitAt ρ N k s y (m * b t ^ 2)) ≤ 7 * t * F := by
  let R : ℤ := (⌊m * b t ^ 2⌋₊ + 1 : ℕ)
  let bad (j : ℕ) (i : ℤ) : Set (Profile ℝ × Ω) :=
    {w | ¬Safe ρ v A (b t) (b (2 * t)) (N w.2) j i z w.1}
  let V (j : ℕ) := bad j (y + R) ∪ bad j (y - R)
  let I := Finset.range (2 * t + 1)
  have sub : exitAt ρ N k s y (m * b t ^ 2) ⊆
      {w | ¬Safe ρ v A (b t) (b (2 * t)) (N w.2) s y z w.1} ∪ ⋃ j ∈ I, V j := by
    intro w hex
    by_contra he
    refine path_stays hρ hA hb hs hz (Classical.byContradiction fun h => he (.inl h)) hm ?_ k hex
    intro j hj i hd
    by_contra hv
    apply he
    refine .inr (mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj), ?_⟩)
    rcases hd with rfl | rfl
    · exact .inl hv
    · exact .inr hv
  have step (j : ℕ) (hj : j ∈ I) : (μ.prod P).real (V j) ≤ F + F := by
    have hh : j ≤ 2 * t := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have h : (j : Time) ≤ 2 * (t : Time) := by exact_mod_cast hh
    exact real_union_two (hp _ h _) (hp _ h _)
  refine (measureReal_mono sub).trans ((real_union_two (hp s hs y)
    ((measureReal_biUnion_finset_le I V).trans (Finset.sum_le_sum step))).trans ?_)
  simp only [I, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_one]
  nlinarith [hb.1.trans ht]

end Gains
end TetrominoDeposition.Sh
