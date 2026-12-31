/-
Le Chen. The mass at far sites and the mass of the discarded sets, with
constants common to all fractions. The sizes and the price at a cut come from unit D2, where
they are proved. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Determinant.Bulk
public import TetrominoDeposition.Mix.CutWitness.Sizes
public import TetrominoDeposition.Mix.CutWitness.Price

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace TetrominoDeposition.Mix.Determinant

open Ages (Diagram)
open Exchange

variable {S : Type*} [MeasurableSpace S]

/-! ### Norms and probabilities -/

lemma real_le {P : Measure S} [IsFiniteMeasure P] {E : Set S} {x : ℝ} (h : P.real E ≤ x) :
    P E ≤ ENNReal.ofReal x := by
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal h

lemma lp_one {P : Measure S} {Z : S → ℝ≥0∞} {x : ℝ}
    (h : lpSize P 1 Z ≤ ENNReal.ofReal x) : ∫⁻ ω, Z ω ∂P ≤ ENNReal.ofReal x := by
  simpa [lpSize] using h

lemma lp_two {P : Measure S} {Z : S → ℝ≥0∞} {x : ℝ} (hx : 0 ≤ x)
    (h : lpSize P 2 Z ≤ ENNReal.ofReal x) :
    ∫⁻ ω, Z ω ^ (2*1 : ℝ) ∂P ≤ ENNReal.ofReal (x ^ 2) := by
  have k := ENNReal.rpow_le_rpow h (show (0:ℝ) ≤ 2 by norm_num)
  rw [lpSize, ← ENNReal.rpow_mul, ENNReal.ofReal_rpow_of_nonneg hx (by norm_num)] at k
  norm_num at k ⊢
  exact k

/-! ### The starts -/

/-- With the singleton or one start at zero, all sites of an allowed list are at most 4 n^g A². -/
lemma starts_in {l : Ordered.Offers} {n W g T : ℝ} (h : l.allowed n W g)
    (hT : 4 * n ^ g * W ≤ T) : StartsIn T l := by
  obtain ⟨z, h⟩ := h
  have i₀ : Fin l.size := ⟨0, l.nonempty⟩
  have p i : (0:ℝ) < l.j - l.site i := by
    have : (l.site i : ℝ) < l.j := by exact_mod_cast (h i).1
    linarith
  have hj : (0:ℝ) ≤ l.j ∧ (l.j:ℝ) ≤ T := by
    rcases z with z | ⟨i, z⟩
    · rw [z, Int.cast_zero]
      have := p i₀
      exact ⟨le_rfl, by linarith [(h i₀).2.2]⟩
    · have h1 := p i
      have h2 := (h i).2.2
      rw [z, Int.cast_zero, sub_zero] at h1 h2
      exact ⟨h1.le, h2.trans hT⟩
  refine ⟨by rw [abs_of_nonneg hj.1]; exact hj.2, fun k => ⟨(h k).1, abs_le.2 ?_⟩⟩
  have h1 := p k
  have h2 := (h k).2.2
  exact ⟨by linarith, by linarith⟩

/-! ### Far sites -/

/-- Exponential decay against the horizon, below n^(-4). -/
lemma horizon_tail : ∀ᶠ n : ℕ in atTop, ∀ T : ℝ, (n:ℝ) ≤ T →
    300 * (1 + (T + 0)) * Real.exp (-3 * (T + 0)) ≤ 300 * (n:ℝ) ^ (-4:ℝ) := by
  filter_upwards [Family.exp_power (c := 2) (by norm_num) 4] with n hn T hT
  have e1 : 1 + T ≤ Real.exp T := by linarith [Real.add_one_le_exp T]
  have e2 : Real.exp T * Real.exp (-3 * T) ≤ Real.exp (-2 * n) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have e3 : (1 + T) * Real.exp (-3 * T) ≤ Real.exp T * Real.exp (-3 * T) :=
    mul_le_mul_of_nonneg_right e1 (Real.exp_pos _).le
  rw [add_zero, mul_assoc]
  linarith

/-- No weight beyond n^4 except on a rare event, so the mass there is below 1/n. The constant
depends on the second moment of the total mass only. -/
lemma far_sites.{v} {ζ : ℝ} (hζ : 0 ≤ ζ) (hζ' : ζ ≤ 1/2) : ∃ n₀ : ℕ, 1 ≤ n₀ ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (good : Set S),
      GoodSetP X.law X.N X.B (stickyHor X ζ) good → ∀ (n : ℕ), n₀ ≤ n →
      ∀ l : Ordered.Offers, StartsIn ((n:ℝ) ^ (1+ζ)) l →
        let s := scaled X ((stickyFamily X (stickyHor X ζ) good).sample n l)
        let ν := cuts X.α (stickyHor X ζ n)
        s.Regular → ∀ W : ℝ, 0 ≤ W →
          ∫⁻ ω, s.mass ν univ ω ^ (2*1 : ℝ) ∂X.law ≤ ENNReal.ofReal (W * (n:ℝ) ^ (2:ℝ)) →
          ∫⁻ ω, s.mass ν {o | (n:ℝ) ^ (4:ℝ) < |(o.2:ℝ)|} ω ∂X.law ≤
            ENNReal.ofReal ((300 * W) ^ (1/2 : ℝ) * (n:ℝ) ^ (-1:ℝ)) := by
  obtain ⟨n₁, h₁⟩ := eventually_atTop.1 horizon_tail
  refine ⟨max 6 n₁, (by norm_num : 1 ≤ 6).trans (le_max_left _ _), ?_⟩
  intro S _ X good hG n hn l hl s ν hs W hW hm
  have n6 : (6:ℝ) ≤ n := by exact_mod_cast (le_max_left _ _).trans hn
  have n0 : (0:ℝ) < n := by linarith
  set T := (n:ℝ) ^ (1+ζ) with hT
  have T1 : (n:ℝ) ≤ T := by
    conv_lhs => rw [← Real.rpow_one (n:ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have T2 : T ≤ (n:ℝ) ^ 2 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num; linarith)
  have small := CutWitness.cutSizes S X T 0 (by linarith) le_rfl (by linarith) l hl
  set E := {ω | ¬ (PriceSample.reachVal (X.N ω) (X.B ω) (X.physical T) (T / X.α) l ≤
            31 * (T + 0) ∧
          ∀ s ∈ Icc 0 T, ∀ x : ℤ, |(x : ℝ)| ≤ 32 * (T + 0) + 5 →
            |X.score 0 s 0 x ω| ≤ 50 * (T + 0))} with hE
  have pE : X.law (toMeasurable X.law E) ≤ ENNReal.ofReal (300 * (n:ℝ) ^ (-4:ℝ)) := by
    rw [measure_toMeasurable]
    exact real_le (small.trans (h₁ n ((le_max_right _ _).trans hn) T T1))
  have k := event_power (p := 1) X.law (toMeasurable X.law E)
    (hs.mass_meas X.α (stickyHor X ζ n) univ) n0 (by norm_num) hW pE hm
  simp only [ENNReal.rpow_one] at k
  rw [show ((-4:ℝ) + 2) / 2 = -1 by norm_num] at k
  refine le_trans ?_ k
  rw [← lintegral_indicator (measurableSet_toMeasurable _ _)]
  refine lintegral_mono_ae ?_
  filter_upwards [CutWitness.cutPrice S X (stickyHor X ζ) good hG n l fun k => (hl.2 k).1,
    hG.2.1] with ω hω hgood
  by_cases hb : ω ∈ toMeasurable X.law E
  · rw [indicator_of_mem hb]
    exact s.mass_mono _ _ ω
  · have hr : PriceSample.reachVal (X.N ω) (X.B ω) (X.physical T) (T / X.α) l ≤ 31 * (T + 0) := by
      by_contra h
      exact hb (subset_toMeasurable _ _ fun k => h k.1)
    refine (Sample.mass_zero (far_meas _) ?_).trans_le zero_le
    filter_upwards [hω] with o ho hf
    by_contra hw
    have pos : 0 < ((stickyFamily X (stickyHor X ζ) good).sample n l).weight o ω := by
      by_contra h0
      have r := hs.price_nonneg o ω
      have m := hs.meeting_nonneg o ω
      have r' : 0 ≤ ((stickyFamily X (stickyHor X ζ) good).sample n l).price o ω :=
        nonneg_of_mul_nonneg_right r X.pos
      have m' : 0 ≤ ((stickyFamily X (stickyHor X ζ) good).sample n l).meeting o ω := m
      unfold Sample.weight at h0
      have z : ((stickyFamily X (stickyHor X ζ) good).sample n l).price o ω = 0 := by linarith
      have z' : ((stickyFamily X (stickyHor X ζ) good).sample n l).meeting o ω = 0 := by linarith
      apply hw
      change X.α * ((stickyFamily X (stickyHor X ζ) good).sample n l).price o ω +
        ((stickyFamily X (stickyHor X ζ) good).sample n l).meeting o ω ≤ 0
      rw [z, z', mul_zero, zero_add]
    have q := ho.2.2 pos
    have e : ((stickyFamily X (stickyHor X ζ) good).sample n l).reach ω =
        PriceSample.reachVal (X.N ω) (X.B ω) (X.physical T) (T / X.α) l := ite_eq_left hgood
    rw [e] at q
    have h3 : (n:ℝ) ^ (4:ℝ) < |(o.2:ℝ)| := hf
    rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast] at h3
    have h4 : 32 * (n:ℝ) ^ 2 ≤ (n:ℝ) ^ 4 := by
      have h6 : (32:ℝ) ≤ (n:ℝ) ^ 2 :=
        (by norm_num : (32:ℝ) ≤ 6 ^ 2).trans (pow_le_pow_left₀ (by norm_num) n6 2)
      calc 32 * (n:ℝ) ^ 2 ≤ (n:ℝ) ^ 2 * (n:ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right h6 (sq_nonneg _)
        _ = (n:ℝ) ^ 4 := by ring
    have h5 : (1:ℝ) ≤ (n:ℝ) ^ 2 := one_le_pow₀ ((by norm_num : (1:ℝ) ≤ 6).trans n6)
    linarith only [q, hr, T2, h3, h4, h5]

/-! ### Discarded sets -/

/-- The mass of a discarded set on the bulk, before normalization: one event of small probability,
and at almost every cut an event of probability O(n^(-20)). -/
lemma discarded_sets {α N : ℝ} {s : Sample S} (hs : s.Regular) {P : Measure S}
    [IsProbabilityMeasure P] {n : ℕ} (hn : 1 ≤ n) {B : Set Cut} (hB : MeasurableSet B)
    (up : cuts α N B ≤ ENNReal.ofReal (3 * (n:ℝ) ^ (11/2 : ℝ))) {L M κ K W c : ℝ} (hL : 0 < L)
    (hK : 0 ≤ K) (hW : 0 ≤ W) (hκ : 0 ≤ κ)
    (hcap : ∀ o ω, s.capped L o ω + s.meeting o ω ≤ M) (hM : M ≤ κ * n)
    (h2 : ∫⁻ ω, s.mass (cuts α N) univ ω ^ (2*1 : ℝ) ∂P ≤ ENNReal.ofReal (W * (n:ℝ) ^ (c/2)))
    {bad : Set (Cut × S)} (hbad : MeasurableSet bad) {E : Set S} (hE : MeasurableSet E)
    (hPE : P E ≤ ENNReal.ofReal (K * (n:ℝ) ^ (-c)))
    (hsec : ∀ᵐ o ∂(cuts α N).restrict B,
      P {ω | (o, ω) ∈ bad ∧ ω ∉ E} ≤ ENNReal.ofReal (K * (n:ℝ) ^ (-20:ℝ))) :
    ∫⁻ z in bad ∩ B ×ˢ univ, ENNReal.ofReal (s.capped L z.1 z.2 + s.meeting z.1 z.2)
        ∂(cuts α N).prod P ≤
      ENNReal.ofReal ((K*W) ^ (1/2 : ℝ) * (n:ℝ) ^ (-(c/4)) + 3*K*κ * (n:ℝ) ^ (-1:ℝ)) := by
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (0:ℝ) < n := by linarith
  let f : Cut × S → ℝ≥0∞ := fun z => ENNReal.ofReal (s.capped L z.1 z.2 + s.meeting z.1 z.2)
  let U : Set (Cut × S) := univ ×ˢ E
  let V : Set (Cut × S) := (bad ∩ univ ×ˢ Eᶜ) ∩ B ×ˢ univ
  have hsub : bad ∩ B ×ˢ univ ⊆ U ∪ V := by
    rintro ⟨o, ω⟩ ⟨h, h'⟩
    by_cases hω : ω ∈ E
    · exact Or.inl ⟨mem_univ _, hω⟩
    · exact Or.inr ⟨⟨h, mem_univ _, hω⟩, h'⟩
  have hU : ∫⁻ z in U, f z ∂(cuts α N).prod P ≤
      ENNReal.ofReal ((K*W) ^ (1/2 : ℝ) * (n:ℝ) ^ (-(c/4))) := by
    have k := event_power (p := 1) P E (hs.mass_meas α N univ) n0 hK hW hPE h2
    rw [show (-c + c/2) / 2 = -(c/4) by ring] at k
    refine le_trans ?_ k
    calc _ ≤ ∫⁻ z in U, ENNReal.ofReal (Function.uncurry s.weight z) ∂(cuts α N).prod P := by
          refine lintegral_mono fun z => ENNReal.ofReal_le_ofReal ?_
          exact add_le_add_left (hs.capped_le _ z.1 z.2 hL) _
      _ = _ := by
          simp only [U]
          rw [← Measure.prod_restrict, Measure.restrict_univ,
            lintegral_prod_symm' _ hs.weight_meas.ennreal_ofReal]
          simp only [ENNReal.rpow_one, Sample.mass, Measure.restrict_univ]
          rfl
  have hVm : MeasurableSet V :=
    (hbad.inter (MeasurableSet.univ.prod hE.compl)).inter (hB.prod MeasurableSet.univ)
  have hPV : (cuts α N).prod P V ≤
      ENNReal.ofReal (K * (n:ℝ) ^ (-20:ℝ)) * ENNReal.ofReal (3 * (n:ℝ) ^ (11/2 : ℝ)) := by
    rw [Measure.prod_apply hVm]
    calc _ ≤ ∫⁻ o, B.indicator (fun _ => ENNReal.ofReal (K * (n:ℝ) ^ (-20:ℝ))) o ∂cuts α N := by
          refine lintegral_mono_ae ?_
          filter_upwards [(ae_restrict_iff' hB).mp hsec] with o ho
          by_cases hoB : o ∈ B
          · rw [indicator_of_mem hoB]
            refine (measure_mono ?_).trans (ho hoB)
            rintro ω ⟨⟨h, h'⟩, -⟩
            exact ⟨h, h'.2⟩
          · rw [indicator_of_notMem hoB]
            refine le_of_eq (measure_mono_null (t := ∅) ?_ measure_empty)
            rintro ω ⟨-, h⟩
            exact hoB h.1
      _ = ENNReal.ofReal (K * (n:ℝ) ^ (-20:ℝ)) * cuts α N B := lintegral_indicator_const hB _
      _ ≤ _ := by gcongr
  have hV : ∫⁻ z in V, f z ∂(cuts α N).prod P ≤
      ENNReal.ofReal (3*K*κ * (n:ℝ) ^ (-1:ℝ)) := by
    calc _ ≤ ∫⁻ _ in V, ENNReal.ofReal (κ * n) ∂(cuts α N).prod P :=
          lintegral_mono fun z => ENNReal.ofReal_le_ofReal ((hcap z.1 z.2).trans hM)
      _ = ENNReal.ofReal (κ * n) * (cuts α N).prod P V := by
          rw [lintegral_const, Measure.restrict_apply_univ]
      _ ≤ ENNReal.ofReal (κ * n) * (ENNReal.ofReal (K * (n:ℝ) ^ (-20:ℝ)) *
            ENNReal.ofReal (3 * (n:ℝ) ^ (11/2 : ℝ))) := by gcongr
      _ = ENNReal.ofReal (3*K*κ *
            ((n:ℝ) ^ (1:ℝ) * (n:ℝ) ^ (-20:ℝ) * (n:ℝ) ^ (11/2 : ℝ))) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            Real.rpow_one]
          congr 1; ring
      _ ≤ _ := by
          rw [← Real.rpow_add n0, ← Real.rpow_add n0]
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))
          exact Real.rpow_le_rpow_of_exponent_le n1 (by norm_num)
  refine (lintegral_mono_set hsub).trans ((lintegral_union_le _ _ _).trans
    ((add_le_add hU hV).trans_eq ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]

end TetrominoDeposition.Mix.Determinant
