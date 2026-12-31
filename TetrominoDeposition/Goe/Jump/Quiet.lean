/-
Le Chen. The event on which all profiles of one short step are within t^35 of the input has a
complement of probability below every power of t. Book, Chapter 18.
-/
module

public import TetrominoDeposition.Goe.Jump.Supply
public import TetrominoDeposition.Goe.Jump.Oscillation

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal NNReal

namespace TetrominoDeposition.Goe.Jump

/-- The level of the exceptional events: a small power of 1/t. -/
lemma level_exists (k : ℕ) : ∃ ξ : ℝ → ℝ, (∀ t ∈ Small, 1 ≤ ξ t ∧ (ξ t ^ k) ^ 2 ≤ t⁻¹) ∧
    ∀ N : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ t ∈ Small, Real.exp (-ξ t) ≤ D * t ^ N := by
  let c : ℝ := 1 / (8 * (k + 1))
  have c0 : 0 < c := by positivity
  have c1 : c ≤ 1 := by
    simp only [c]
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ k := by positivity
    linarith
  have un : Unit01 Small (id : ℝ → ℝ) := fun t ht => ⟨ht.1, small_le ht⟩
  have R1 {t : ℝ} (ht : t ∈ Small) : 1 ≤ 1 / 4 * t⁻¹ ^ 4 := by
    have h1 := four_small ht
    have h2 : 0 < t ^ 4 := pow_pos ht.1 _
    rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ h2]
    linarith
  refine ⟨fun t => (1 / 4 * t⁻¹ ^ 4) ^ c, fun t ht => ⟨Real.one_le_rpow (R1 ht) c0.le, ?_⟩,
    fun N => ?_⟩
  · have r0 := R1 ht
    have i0 : 0 < t⁻¹ := inv_pos.2 ht.1
    rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    calc (1 / 4 * t⁻¹ ^ 4) ^ (c * ((k * 2 : ℕ) : ℝ)) ≤ (1 / 4 * t⁻¹ ^ 4) ^ (1 / 4 : ℝ) := by
          refine Real.rpow_le_rpow_of_exponent_le r0 ?_
          simp only [c]
          push_cast
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          have : (0 : ℝ) ≤ k := by positivity
          linarith
      _ ≤ (t⁻¹ ^ 4) ^ (1 / 4 : ℝ) := by
          refine Real.rpow_le_rpow (by linarith) ?_ (by norm_num)
          have : 0 < t⁻¹ ^ 4 := by positivity
          linarith
      _ = t⁻¹ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul i0.le]
          norm_num
  · obtain ⟨D, d0, hD⟩ := bad_negl un (poly_const (0 : ℝ)) (C := 1) c0 N
    refine ⟨D, d0, fun t ht => le_trans ?_ ((Real.le_norm_self _).trans (hD t ht))⟩
    have x0 : 0 ≤ (1 / 4 * t⁻¹ ^ 4) ^ c := Real.rpow_nonneg (by linarith [R1 ht]) _
    simp only [bad, id, zero_add, one_mul]
    exact Real.exp_le_exp.2 (by nlinarith)

/-- The points of an interval by cells of length l. -/
lemma cover {A T l x : ℝ} (hl : 0 < l) (hx : x ∈ Icc A (A + T)) :
    ∃ j < ⌈T / l⌉₊ + 1, x ∈ Icc (A + j * l) (A + j * l + l) := by
  have h0 : 0 ≤ (x - A) / l := div_nonneg (by linarith [hx.1]) hl.le
  refine ⟨⌊(x - A) / l⌋₊, ?_, ?_, ?_⟩
  · have h1 : (⌊(x - A) / l⌋₊ : ℝ) ≤ (x - A) / l := Nat.floor_le h0
    have h2 : (x - A) / l ≤ T / l := by gcongr; linarith [hx.2]
    have h3 : (⌊(x - A) / l⌋₊ : ℝ) ≤ ⌈T / l⌉₊ := h1.trans (h2.trans (Nat.le_ceil _))
    have h4 : ⌊(x - A) / l⌋₊ ≤ ⌈T / l⌉₊ := by exact_mod_cast h3
    omega
  · have h1 := Nat.floor_le h0
    rw [le_div_iff₀ hl] at h1
    linarith
  · have h1 := (Nat.lt_floor_add_one ((x - A) / l)).le
    rw [div_le_iff₀ hl] at h1
    linarith

lemma cover_card {T l : ℝ} (hl : 0 < l) (hT : 0 ≤ T) : ((⌈T / l⌉₊ + 1 : ℕ) : ℝ) ≤ T / l + 2 := by
  have := (Nat.ceil_lt_add_one (div_nonneg hT hl.le)).le
  push_cast
  linarith

lemma union_small {X : Type*} [MeasurableSpace X] {μ : Measure X} {n : ℕ} {E : ℕ → Set X} {b c : ℝ}
    (hb : 0 ≤ b) (h : ∀ j < n, μ (E j) ≤ ENNReal.ofReal b) (hc : n * b ≤ c) :
    μ (⋃ j ∈ Finset.range n, E j) ≤ ENNReal.ofReal c := by
  refine (measure_biUnion_finset_le _ _).trans ?_
  refine (Finset.sum_le_sum fun j hj => h j (Finset.mem_range.1 hj)).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hc

section Near

variable {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S] {P : Measure Ω} {Q : Measure S}
  {K : ℝ → Ω → ℝ → ℝ → ℝ} {B : S → ℝ → ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

/-- The output is close to the input on the outer sites. -/
theorem near_order (hB : TwoSidedMotion Q B) (cf : ConfinedMaxima P K Q B)
    (mK : ∀ t ∈ Small, Measurable (K (t ^ 120)))
    (cK : ∀ t ∈ Small, ∀ ω, Continuous (uncurry (K (t ^ 120) ω)))
    (fin : ∀ t ∈ Small, Finite (kerLaw P K t) (pathLaw Q B)) (N : ℕ) :
    ∃ C t₀ : ℝ, 0 ≤ C ∧ 0 < t₀ ∧ ∀ t ∈ Small, t ≤ t₀ →
      ((kerLaw P K t).prod (pathLaw Q B)) {z | ¬ Close t⁻¹ (t ^ 35) (out z.1 z.2) z.2} ≤
        ENNReal.ofReal (C * t ^ N) := by
  obtain ⟨C, k, hC, H⟩ := cf
  obtain ⟨ξ, h1, h2⟩ := level_exists k
  obtain ⟨D, d0, hD⟩ := h2 (N + 81)
  refine ⟨6 * C * D, 1 / (2 * C), by positivity, by positivity, fun t ht hs => ?_⟩
  obtain ⟨x1, x2⟩ := h1 t ht
  have t0 := ht.1
  have t1 := small_le ht
  have i1 : 1 ≤ t⁻¹ := (one_le_inv₀ t0).2 t1
  have x3 : 1 ≤ ξ t ^ k := one_le_pow₀ x1
  have x4 : ξ t ^ k ≤ t⁻¹ := by nlinarith
  have e1 : (t ^ 120) ^ (2 / 3 : ℝ) = t ^ 80 := scale_rpow t0 80 _ (by norm_num)
  have e2 : (t ^ 120) ^ (1 / 3 : ℝ) = t ^ 40 := scale_rpow t0 40 _ (by norm_num)
  have l0 : 0 < t ^ 80 := by positivity
  have h0 : 0 < t ^ 120 := by positivity
  have small : C * t ^ 40 * ξ t ^ k ≤ t ^ 35 / 2 := by
    have a1 : C * t ≤ 1 / 2 := by
      calc C * t ≤ C * (1 / (2 * C)) := by gcongr
        _ = 1 / 2 := by field_simp
    calc C * t ^ 40 * ξ t ^ k ≤ C * t ^ 40 * t⁻¹ := by gcongr
      _ = (C * t) * t ^ 38 * (t * t⁻¹) := by ring
      _ = (C * t) * t ^ 38 := by rw [mul_inv_cancel₀ t0.ne', mul_one]
      _ ≤ 1 / 2 * t ^ 35 := by
          exact mul_le_mul a1 (pow_le_pow_of_le_one t0.le t1 (by norm_num)) (by positivity)
            (by norm_num)
      _ = t ^ 35 / 2 := by ring
  let n := ⌈4 * t⁻¹ / t ^ 80⌉₊ + 1
  let E : ℕ → Set (Ω × S) := fun j => {p | ¬ ∀ y ∈ Icc (-(2 * t⁻¹) + j * t ^ 80)
      (-(2 * t⁻¹) + j * t ^ 80 + (t ^ 120) ^ (2 / 3 : ℝ)),
        (∃ x, IsMaxOn (fun x => B p.2 x + K (t ^ 120) p.1 x y) univ x) ∧
        |fullOutput (K (t ^ 120) p.1) (B p.2) y - B p.2 y| ≤
          C * (t ^ 120) ^ (1 / 3 : ℝ) * ξ t ^ k ∧
        ∀ x, IsMaxOn (fun x => B p.2 x + K (t ^ 120) p.1 x y) univ x →
          |x - y| ≤ C * (t ^ 120) ^ (2 / 3 : ℝ) * ξ t ^ k}
  have un : (P.prod Q) (⋃ j ∈ Finset.range n, E j) ≤ ENNReal.ofReal (6 * C * D * t ^ N) := by
    refine union_small (b := C * Real.exp (-ξ t)) (by positivity)
      (fun j _ => H (t ^ 120) _ (ξ t) h0 (pow_le_one₀ t0.le t1) x1) ?_
    have c1 : (n : ℝ) ≤ 6 * t⁻¹ ^ 81 := by
      have a1 := cover_card (T := 4 * t⁻¹) l0 (by positivity)
      have a2 : 4 * t⁻¹ / t ^ 80 = 4 * t⁻¹ ^ 81 := by
        rw [div_eq_mul_inv, ← inv_pow]; ring
      have a3 : 1 ≤ t⁻¹ ^ 81 := one_le_pow₀ i1
      exact a1.trans (by linarith)
    calc (n : ℝ) * (C * Real.exp (-ξ t)) ≤ 6 * t⁻¹ ^ 81 * (C * (D * t ^ (N + 81))) := by
          gcongr
          exact hD t ht
      _ = 6 * C * D * t ^ N * (t⁻¹ * t) ^ 81 := by rw [pow_add, mul_pow]; ring
      _ = _ := by rw [inv_mul_cancel₀ t0.ne', one_pow, mul_one]
  have mp := point_meas (mK t ht) hB.measurable
  have pl : (kerLaw P K t).prod (pathLaw Q B) = (P.prod Q).map (point K B (t ^ 120)) :=
    (point_law (mK t ht) hB.measurable).symm
  have f := fin t ht
  rw [Finite, pl, ae_map_iff mp.aemeasurable finite_set] at f
  have mc : MeasurableSet {z : Ker × Path | ¬ Close t⁻¹ (t ^ 35) (out z.1 z.2) z.2} :=
    (close_meas (by fun_prop) measurable_snd _ _).compl
  rw [pl, Measure.map_apply mp mc]
  refine (measure_mono_ae ?_).trans un
  filter_upwards [f] with p hp hc
  by_contra hn
  refine hc fun q hq => ?_
  have hq' : (q : ℝ) ∈ Icc (-(2 * t⁻¹)) (-(2 * t⁻¹) + 4 * t⁻¹) := ⟨hq.1, by linarith [hq.2]⟩
  obtain ⟨j, hj, hm⟩ := cover l0 hq'
  have hE : p ∉ E j := fun h => hn (mem_biUnion (Finset.mem_range.2 hj) h)
  simp only [E, mem_ofPred_eq, not_not] at hE
  have g := (hE q (by rw [e1]; exact hm)).2.1
  rw [e2] at g
  have e := act_full (cK t ht p.1) (hB.continuous p.2) (hp q)
  change |act univ 0 (kerQ (K (t ^ 120) p.1)) (pathQ (B p.2)) q - B p.2 q| ≤ _
  rw [e]
  exact g.trans small

/-- The input oscillates little. -/
theorem steady_order (hB : TwoSidedMotion Q B) (N : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Small, ∀ w : ℚ,
    (w : ℝ) ≤ 2 * t ^ 72 → pathLaw Q B {G | ¬ Steady w t⁻¹ (t ^ 35) G} ≤
      ENNReal.ofReal (C * t ^ N) := by
  let p := N + 80
  obtain ⟨C, hC, H⟩ := oscillation hB (p := p) (by omega)
  refine ⟨3 * C.toReal * 2560 ^ p, by positivity, fun t ht w hw => ?_⟩
  have t0 := ht.1
  have t1 := small_le ht
  have i1 : 1 ≤ t⁻¹ := (one_le_inv₀ t0).2 t1
  have l0 : 0 < 20 * t ^ 72 := by positivity
  let n := ⌈6 * t⁻¹ / (20 * t ^ 72)⌉₊ + 1
  let E : ℕ → Set S := fun j => {σ | ∃ u ∈ Icc (-(3 * t⁻¹) + j * (20 * t ^ 72))
    (-(3 * t⁻¹) + j * (20 * t ^ 72) + 40 * t ^ 72),
      t ^ 35 / 8 < |B σ u - B σ (-(3 * t⁻¹) + j * (20 * t ^ 72))|}
  have one (j : ℕ) : Q (E j) ≤ ENNReal.ofReal (C.toReal * (2560 * t ^ 2) ^ p) := by
    refine (H _ (40 * t ^ 72) (t ^ 35 / 8) (by positivity) (by positivity)).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hC]
    congr 3
    field_simp
    ring
  have un : Q (⋃ j ∈ Finset.range n, E j) ≤ ENNReal.ofReal (3 * C.toReal * 2560 ^ p * t ^ N) := by
    refine union_small (by positivity) (fun j _ => one j) ?_
    have c1 : (n : ℝ) ≤ 3 * t⁻¹ ^ 73 := by
      have a1 := cover_card (T := 6 * t⁻¹) l0 (by positivity)
      have a2 : 6 * t⁻¹ / (20 * t ^ 72) = 6 / 20 * t⁻¹ ^ 73 := by
        rw [div_eq_mul_inv, mul_inv, ← inv_pow]; ring
      have a3 : 1 ≤ t⁻¹ ^ 73 := one_le_pow₀ i1
      exact a1.trans (by linarith)
    have e : (t ^ 2) ^ p = t ^ 73 * (t ^ N * t ^ (N + 87)) := by
      rw [← pow_mul, ← pow_add, ← pow_add]
      congr 1
      simp only [p]
      ring
    calc (n : ℝ) * (C.toReal * (2560 * t ^ 2) ^ p) ≤
          3 * t⁻¹ ^ 73 * (C.toReal * (2560 * t ^ 2) ^ p) := by gcongr
      _ = 3 * C.toReal * 2560 ^ p * (t⁻¹ * t) ^ 73 * (t ^ N * t ^ (N + 87)) := by
          rw [mul_pow 2560, e, mul_pow t⁻¹]; ring
      _ ≤ 3 * C.toReal * 2560 ^ p * (t⁻¹ * t) ^ 73 * (t ^ N * 1) := by
          gcongr
          exact pow_le_one₀ t0.le t1
      _ = _ := by rw [inv_mul_cancel₀ t0.ne', one_pow, mul_one, mul_one]
  have mB : Measurable fun σ => pathQ (B σ) := pathQ_meas.comp hB.measurable
  have mS' : MeasurableSet {G | Steady w t⁻¹ (t ^ 35) G} := by
    have : {G | Steady w t⁻¹ (t ^ 35) G} = ⋂ q ∈ box t⁻¹, ⋂ r ∈ box t⁻¹,
        ⋂ _ : |(q : ℝ) - r| ≤ 10 * w, {G : Path | |G q - G r| ≤ t ^ 35 / 2} := by
      ext G; simp [Steady]
    rw [this]
    refine .biInter (to_countable _) fun q _ => .biInter (to_countable _) fun r _ =>
      .iInter fun _ => measurableSet_le ?_ measurable_const
    have h : Measurable fun G : Path => G q - G r :=
      (measurable_pi_apply q).sub (measurable_pi_apply r)
    exact measurable_norm.comp h
  have mS : MeasurableSet {G | ¬ Steady w t⁻¹ (t ^ 35) G} := mS'.compl
  rw [pathLaw, Measure.map_apply mB mS]
  refine (measure_mono fun σ hσ => ?_).trans un
  by_contra hn
  have pt (q r : ℚ) (hq : q ∈ box t⁻¹) (h1 : (q : ℝ) ≤ r) (h2 : (r : ℝ) - q ≤ 10 * w) :
      |B σ q - B σ r| ≤ t ^ 35 / 2 := by
    have hq' : (q : ℝ) ∈ Icc (-(3 * t⁻¹)) (-(3 * t⁻¹) + 6 * t⁻¹) := ⟨hq.1, by linarith [hq.2]⟩
    obtain ⟨j, hj, m1, m2⟩ := cover l0 hq'
    have hE : σ ∉ E j := fun h => hn (mem_biUnion (Finset.mem_range.2 hj) h)
    simp only [E, mem_ofPred_eq, not_exists, not_and, not_lt] at hE
    have g1 := abs_le.1 (hE q ⟨m1, by linarith⟩)
    have g2 := abs_le.1 (hE r ⟨by linarith, by linarith⟩)
    have : 0 < t ^ 35 := by positivity
    rw [abs_le]
    constructor <;> linarith [g1.1, g1.2, g2.1, g2.2]
  refine hσ fun q hq r hr hd => ?_
  have hd' := abs_le.1 hd
  rcases le_total (q : ℝ) r with h | h
  · exact pt q r hq h (by linarith [hd'.1])
  · rw [abs_sub_comm]
    exact pt r q hr h (by linarith [hd'.2])

omit [IsProbabilityMeasure Q] in
lemma path_bdd (hB : TwoSidedMotion Q B) (M : ℝ) :
    ∀ᵐ G ∂pathLaw Q B, ∃ c, ∀ q ∈ box M, |G q| ≤ c := by
  have mB : Measurable fun σ => pathQ (B σ) := pathQ_meas.comp hB.measurable
  have ms : MeasurableSet {G : Path | ∃ c, ∀ q ∈ box M, |G q| ≤ c} := by
    have : {G : Path | ∃ c, ∀ q ∈ box M, |G q| ≤ c} =
        {G | BddAbove (range fun q : box M => ‖G q‖)} := by
      ext G
      simp only [mem_ofPred_eq, BddAbove, Set.Nonempty, upperBounds, mem_range]
      refine exists_congr fun c => ⟨?_, fun h q hq => h ⟨⟨q, hq⟩, rfl⟩⟩
      rintro h _ ⟨q, rfl⟩
      exact h q q.2
    rw [this]
    exact measurableSet_bddAbove_range fun q => (measurable_pi_apply _).norm
  rw [pathLaw, ae_map_iff mB.aemeasurable ms]
  refine .of_forall fun σ => ?_
  obtain ⟨c, hc⟩ := ((isCompact_Icc (a := -(3 * M)) (b := 3 * M)).image
    (hB.continuous σ).abs).bddAbove
  exact ⟨c, fun q hq => hc ⟨q, hq, rfl⟩⟩

end Near

end TetrominoDeposition.Goe.Jump
