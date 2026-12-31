/-
Le Chen. T:sh-order. Confined paths, and the proof of SlabRestriction. Book,
Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Gains.Cost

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

def WideExit (ρ v : ℝ) (b : ℝ → ℝ) (C c t₀ : ℝ) (μ : Gaussian.Law) (a ε M : ℝ) : Prop :=
  ∃ K t₁ : ℝ, 0 < K ∧ OnSlabs.{u} ρ v b C c t₀ t₁ fun _ _ P N t s y =>
    ∀ m : ℝ, a * (t : ℝ) ^ ε ≤ m → ∀ k : Cut,
      (μ.prod P).real (exitAt ρ N k s y (m * b t ^ 2)) ≤ K * (t : ℝ) ^ (-M)

lemma wide_exit (hρ : ρ ∈ Icc (0 : ℝ) 1) (hA : 1 ≤ A) (hsafe : SafeCost.{u} ρ v b A C c t₀ μ)
    {a ε M : ℝ} (ha : 0 < a) (he : 0 < ε) (hM : 0 < M) :
    WideExit.{u} ρ v b C c t₀ μ a ε M := by
  let K := reach A v
  have hk : 0 < K := zero_lt_one.trans_le (reach_one hA v)
  obtain ⟨F, t₁, hF, h⟩ := hsafe ((M + 1) / ε) (by positivity)
  obtain ⟨T, hT⟩ := eventually_atTop.1 ((tendsto_rpow_atTop he).eventually_ge_atTop (K / a))
  refine ⟨7 * F * (a / K) ^ (-((M + 1) / ε)), max t₁ T, by positivity, ?_⟩
  intro Ω _ P _ N hN hTail t ht s hs y m hm k
  have h := h Ω P N hN hTail t ((le_max_left ..).trans ht)
  obtain ⟨hb, hbt, -⟩ := h s hs y
  have hp : (0 : ℝ) < t := zero_lt_one.trans_le (hb.1.trans hbt)
  have hl : K ≤ m := le_trans ((div_le_iff₀ ha).mp (hT t ((le_max_right ..).trans ht)))
    (by rw [mul_comm]; exact hm)
  have hz := (one_le_div hk).mpr hl
  refine (grid hρ hA hb hbt (by positivity : 0 < F * (m / K) ^ (-((M + 1) / ε)))
    (fun u hu i => (h u hu i).2.2 _ hz) hs hz (mul_div_cancel₀ _ hk.ne').le k).trans ?_
  linarith only [mul_le_mul_of_nonneg_left (radius_decay ha he hk hM hp hm) hF.le]

lemma loss_cover (hN : Clocks P N) (hρ : ρ ∈ Icc (0 : ℝ) 1) (hz : 0 ≤ z) (hr : 0 ≤ r) (k : Cut) :
    (μ.prod P).real {w | z < |lossAt ρ N k s y r w|} ≤ (μ.prod P).real (exitAt ρ N k s y r) := by
  apply real_cover
  filter_upwards [good_ae hN μ] with w hw he
  by_contra h
  change z < |lossAt ρ N k s y r w| at he
  have e := ((slabPaths.2.1 ρ hρ _ hw full w.1 s y r hr).1 k).2.2.2 h
  unfold lossAt at he
  rw [e, sub_self, abs_zero] at he
  exact he.not_ge hz

lemma crude_loss (hρ : ρ ∈ Icc (0 : ℝ) 1) (hA : 1 ≤ A) (hsafe : SafeCost.{u} ρ v b A C c t₀ μ)
    {p : ℝ} (hp : 0 < p) : ∃ K t₁ : ℝ, 0 < K ∧
      OnSlabs.{u} ρ v b C c t₀ t₁ fun _ _ P N t s y => ∀ r : ℝ, 0 ≤ r → ∀ (k : Cut) (u : ℝ),
        0 < u → (μ.prod P).real {w | u < |lossAt ρ N k s y r w|} ≤ K * (t : ℝ) ^ p * u ^ (-p) := by
  let K := crude A v
  have hk : 0 < K := crude_pos _ _
  obtain ⟨F, t₁, hF, h⟩ := hsafe p hp
  refine ⟨(F + 1) * K ^ p, t₁, by positivity, ?_⟩
  intro Ω _ P _ N hN hT t ht s hs y r hr k u hu
  obtain ⟨hb, hbt, h⟩ := h Ω P N hN hT t ht s hs y
  have ht' : (0 : ℝ) < t := zero_lt_one.trans_le (hb.1.trans hbt)
  rw [mul_assoc (F + 1), ← Real.mul_rpow hk.le ht'.le, mul_assoc, ← div_power hu (by positivity)]
  by_cases hz : 1 ≤ u / (K * t)
  · refine (le_trans (measureReal_mono ?_) (h _ hz)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    intro w he hw
    have hl := loss_bound hρ hA hb hbt hs hz hw hr k
    exact (not_lt_of_ge (hl.trans_eq (mul_div_cancel₀ _ (by positivity : K * t ≠ 0)))) he
  · refine (real_one _ _).trans (one_le_mul_of_one_le_of_one_le (by linarith) ?_)
    rw [Real.rpow_neg (by positivity)]
    exact (one_le_inv₀ (by positivity)).mpr
      (Real.rpow_le_one (by positivity) (le_of_not_ge hz) hp.le)

lemma confined (hρ : ρ ∈ Icc (0 : ℝ) 1) (hA : 1 ≤ A) (hsafe : SafeCost.{u} ρ v b A C c t₀ μ) :
    ConfinedPaths.{u} ρ v b C c t₀ μ := by
  intro a ε q M ha he hq hM
  let p := 2 * q
  have hq' := zero_lt_one.trans_le hq
  have hp : 0 < p := by unfold p; positivity
  obtain ⟨F, t₁, hF, h₁⟩ := crude_loss hρ hA hsafe (by positivity : 0 < 2 * p)
  obtain ⟨H, t₂, hH, h₂⟩ := wide_exit hρ hA hsafe ha he (by positivity : 0 < (M + 1) * (2 * p))
  obtain ⟨G, t₃, hG, h₃⟩ := wide_exit hρ hA hsafe ha he hM
  refine ⟨max G (2 * (H + F + 1)), max (max t₁ t₂) (max t₃ 1), by positivity, ?_⟩
  intro Ω _ P _ N hN hT t ht s hs y m hm k
  have h₁ := h₁ Ω P N hN hT t ((le_max_left ..).trans ((le_max_left ..).trans ht)) s hs y
  have h₂ := h₂ Ω P N hN hT t ((le_max_right ..).trans ((le_max_left ..).trans ht)) s hs y
  have h₃ := h₃ Ω P N hN hT t ((le_max_left ..).trans ((le_max_right ..).trans ht)) s hs y
  have ht' : (0 : ℝ) < t :=
    zero_lt_one.trans_le ((le_max_right ..).trans ((le_max_right ..).trans ht))
  have hr : 0 ≤ m * b t ^ 2 :=
    mul_nonneg ((by positivity : 0 ≤ a * (t : ℝ) ^ ε).trans hm) (sq_nonneg _)
  refine ⟨(h₃ m hm k).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)), ?_⟩
  have tail (u : ℝ) (hu : 1 ≤ u) :
      (μ.prod P).real {w | (t : ℝ) ^ (-M) * u < |lossAt ρ N k s y (m * b t ^ 2) w|} ≤
        (H + F) * u ^ (-p) := by
    apply combine_prices ht' (by positivity : 0 < u) hF hH measureReal_nonneg (M := M)
    · exact (loss_cover hN hρ (by positivity) hr k).trans (h₂ m hm k)
    · exact h₁ _ hr k _ (by positivity)
  have hm' := power_moment (loss_ae hN hρ k s y hr) hq' (add_pos hH hF)
    (by positivity : 0 < (t : ℝ) ^ (-M)) tail
  exact ⟨hm'.1, hm'.2.1, hm'.2.2.trans
    (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))⟩

end Gains

/-- **W4.** -/
theorem slabRestriction : SlabRestriction.{u} := by
  intro ρ hρ v b A C c t₀ hA hC hc hb μ _ ho
  have h := Gains.safe_cost.{u} (ρ := ρ) (v := v) hA hC hc hb ho
  exact ⟨Gains.moments hρ hA h, Gains.distant hρ hA h, Gains.confined hρ hA h⟩

end TetrominoDeposition.Sh
