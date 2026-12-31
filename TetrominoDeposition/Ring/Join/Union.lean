/-
Le Chen. Joins, stage J2 step 7 (e): the union for L:tt-join. Book, Chapter 16.

Fixed t, u ≥ 1, D ≥ 1 and centre z; W_h = B(h)². The ends are (s, y) and (r, x) with
s, r ∈ [0, D t], t/2 ≤ r − s ≤ 2t, and sites in [z − D W_t, z + D W_t]. Every event
below is at deterministic grid times and sites, so the union over real s, r is finite;
`joined_inner` (via `ends_joined`) handles the windows at the real ends.

(1) Levels j = 0..J: h_j = (t/32) 8^{−j} (`levelLen`), J the last level with
    h_j ≥ C₂ (u + j) (`last_level`, k₂ = 1). Level-j grid times are i h_j, i in
    `timeBox` (at most D t/h_j + 4 ≤ 36 D 8^j); grid sites are m M_j,
    M_j = max 1 ⌈W_{h_j}⌉ (`mesh`), m in `siteBox` (at most 2 D W_t / M_j + 4 ≤ 68 D 8^j,
    by W_t ≤ (t/h) W_h from the square-root clause of `Ratios`: `width_ratio`).
(2) Level-j links (j < J, either side: `topLinks`, `botLinks`), from a level-(j+1) grid
    point to a level-j one: at most A_D 8^{4j}, A_D = 36² 68² 64 D⁴ (`level_card`). Each
    gets `pair_route_cost` at parameter C₃ (u + j), C₃ = 12, fixed here; duration in
    [3h_j/4, 2h_j] (`up_gap`, `down_gap`), site gap ≤ 2 W_{h_j} + 2 ≤ D' W_d (`link_dist`).
(3) The central link (`centralLinks`): at most A_c = 36² 68² D⁴ (`central_card`),
    parameter u, duration in [3t/8, 2t] (`central_gap`), site gap ≤ (2D+1) W_t + 2.
(4) End walks (`topWalks`, `botWalks`): `last_fail` on windows of length h_J/2 next to
    each level-J grid time, for each end site: at most (D+4)(2 D W_{t₀} + 1)(1+t)² per end
    (`walk_count`), each failing with probability ≤ e^{−α h_J/16}; distance < M_J ≤ α h_J/4
    once h_J ≥ H (`width_small`, b < 1/2).
(5) Costs (`total_cost`): links Σ_j K B(2h_j) (12(u+j))^{k₀} ≤ K R 12^{k₀} B(t) S u^{k₀}
    (`link_width`, `level_sum`), each side; central ≤ 2 K B(t) u^{k₀} (`central_width`); end
    windows v((r−s) − (g₂−g₁)) ≤ max(v,0) 4 h_J ≤ A B(t) u (`end_cost`). Here k₀ = 1/(2a)
    and the final exponent is k = max(1/(2a), 1).

Order of the constants. From α, B (`Ratios`: t₀, a, b, R) and the selector (c, C, t₁):
k₂ = 1 and C₃ = 12 are fixed (e^{12} ≥ 5⁶ > 3·8⁴, so Σ_j A_D 8^{4j} Cst e^{−12(u+j)} ≤
2 A_D Cst e^{−u}: `level_fail`). After D: D' = (2D+1)(8/3) + 2/W_{t₀} (one distance constant
for the links and the central link), then K, Cst, ts of `pair_route_cost` at D', S of
`level_sum`, H of `width_small` at α/4, then C₂ = max(16 ts, 2t₀, 128/α, H, 1), then A of
`end_cost`. None of these depends on t, u, s, r, z or the sites.

The end sum. J is maximal, so level J + 1 does not fit:
    t / (32 · 8^{J+1}) = h_{J+1} < C₂ (u + J + 1), i.e. t ≤ 256 C₂ 8^J (u + J + 1);
then (1+t)² e^{−(α/16) C₂ (u+J)} ≤ 4 (257 C₂)² e^{−u} once (α/16) C₂ ≥ 8 (`end_sum`).
This is the log(2+t) ≤ C(1 + J + log(u+J)) line of the plan, used without logarithms.
-/
module

public import TetrominoDeposition.Ring.Join.Pieces

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace TetrominoDeposition.Ring.Join

open Graphical Cell

/-- The upper power ratio below t: B(s) ≤ R B(t) (s/t)^a for t₀ ≤ s ≤ t. -/
lemma ratio_up {B : ℝ → ℝ} {t₀ a b R : ℝ} (hR : Ratios B t₀ a b R) {s t : ℝ}
    (hs : t₀ ≤ s) (hst : s ≤ t) : B s ≤ R * B t * (s / t) ^ a := by
  obtain ⟨ht₀, -, -, -, hR1, hB, -, hrat⟩ := hR
  have h1 := (hrat s t hs hst).1
  have hbs := hB s hs
  have hs0 : 0 < s := by linarith
  have ht0 : 0 < t := by linarith
  have hRp : 0 < R := by linarith
  have hp : 0 < (t / s) ^ a := Real.rpow_pos_of_pos (div_pos ht0 hs0) a
  have e : (s / t) ^ a = ((t / s) ^ a)⁻¹ := by
    rw [← Real.inv_rpow (div_pos ht0 hs0).le, inv_div]
  rw [div_le_div_iff₀ hRp hbs] at h1
  rw [e, ← div_eq_mul_inv, le_div_iff₀ hp]
  linarith

/-- A polynomial against a geometric decay: Σ_{j<L} (1+j)^k 8^{−ja/2} ≤ S, uniformly in L. -/
lemma poly_geom {a k : ℝ} (ha : 0 < a) (hk : 0 ≤ k) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ L : ℕ,
      ∑ j ∈ Finset.range L, (1 + j : ℝ) ^ k * ((8 : ℝ) ^ (j : ℝ))⁻¹ ^ (a / 2) ≤ S := by
  -- (1+j)^k ≤ A 8^{ja/4}, so the term is ≤ A ρ^j with ρ = 8^{−a/4} < 1.
  set c := a * Real.log 8 / (4 * (k + 1)) with hc
  have hl8 : 0 < Real.log 8 := Real.log_pos (by norm_num)
  have hc0 : 0 < c := by positivity
  set A := (max 1 c⁻¹) ^ k with hA
  set ρ := ((8 : ℝ) ^ (a / 4))⁻¹ with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ < 1 := inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) (by positivity))
  refine ⟨A / (1 - ρ), div_nonneg (by positivity) (by linarith), fun L => ?_⟩
  have hterm : ∀ j : ℕ, (1 + j : ℝ) ^ k * ((8 : ℝ) ^ (j : ℝ))⁻¹ ^ (a / 2) ≤ A * ρ ^ j := by
    intro j
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    -- 1 + j ≤ max 1 (1/c) · e^{c j}
    have h1 : (1 + j : ℝ) ≤ max 1 c⁻¹ * Real.exp (c * j) := by
      have he := Real.add_one_le_exp (c * j)
      rcases le_total c 1 with hc1 | hc1
      · have : (1 : ℝ) ≤ c⁻¹ := one_le_inv₀ hc0 |>.mpr hc1
        have hm : max 1 c⁻¹ = c⁻¹ := max_eq_right this
        rw [hm]
        rw [le_inv_mul_iff₀ hc0]
        nlinarith
      · have hm : max 1 c⁻¹ = 1 := max_eq_left (inv_le_one_of_one_le₀ hc1)
        rw [hm, one_mul]
        nlinarith
    have h2 : (1 + j : ℝ) ^ k ≤ A * Real.exp (c * k * j) := by
      calc (1 + j : ℝ) ^ k ≤ (max 1 c⁻¹ * Real.exp (c * j)) ^ k :=
            Real.rpow_le_rpow (by positivity) h1 hk
        _ = A * Real.exp (c * k * j) := by
            rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul,
              mul_right_comm c]
    -- e^{c k j} ≤ 8^{a j / 4}, and 8^{a j/4} · 8^{−a j/2} = ρ^j
    have h3 : Real.exp (c * k * j) ≤ (8 : ℝ) ^ ((j : ℝ) * (a / 4)) := by
      rw [Real.rpow_def_of_pos (by norm_num)]
      apply Real.exp_le_exp.mpr
      have : c * k ≤ a * Real.log 8 / 4 := by
        rw [hc]
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [mul_pos ha hl8]
      nlinarith
    have h4 : (8 : ℝ) ^ ((j : ℝ) * (a / 4)) * ((8 : ℝ) ^ (j : ℝ))⁻¹ ^ (a / 2) = ρ ^ j := by
      rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 8), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 8),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 8), hρ, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 8),
        ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 8)]
      congr 1
      ring
    have hp : 0 ≤ ((8 : ℝ) ^ (j : ℝ))⁻¹ ^ (a / 2) := by positivity
    calc (1 + j : ℝ) ^ k * ((8 : ℝ) ^ (j : ℝ))⁻¹ ^ (a / 2)
        ≤ A * (8 : ℝ) ^ ((j : ℝ) * (a / 4)) * ((8 : ℝ) ^ (j : ℝ))⁻¹ ^ (a / 2) := by
          apply mul_le_mul_of_nonneg_right _ hp
          exact h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
      _ = A * ρ ^ j := by rw [mul_assoc, h4]
  have hg : ∑ j ∈ Finset.range L, ρ ^ j ≤ (1 - ρ)⁻¹ := by
    rw [geom_sum_eq hρ1.ne, ← neg_div_neg_eq, neg_sub, neg_sub, div_le_iff₀ (by linarith),
      inv_mul_cancel₀ (by linarith : (1 : ℝ) - ρ ≠ 0)]
    linarith [pow_nonneg hρ0 L]
  calc ∑ j ∈ Finset.range L, (1 + j : ℝ) ^ k * ((8 : ℝ) ^ (j : ℝ))⁻¹ ^ (a / 2)
      ≤ ∑ j ∈ Finset.range L, A * ρ ^ j := Finset.sum_le_sum fun j _ => hterm j
    _ = A * ∑ j ∈ Finset.range L, ρ ^ j := (Finset.mul_sum _ _ _).symm
    _ ≤ A * (1 - ρ)⁻¹ := mul_le_mul_of_nonneg_left
        hg (by positivity)
    _ = A / (1 - ρ) := (div_eq_mul_inv _ _).symm

/-- J2 step 7 (e), the cost sum over the levels: Σ_{j<L} (2h_j/t)^a (u + j)^k ≤ S u^k with S
independent of t, u, L (h_j = `levelLen t j`, so 2h_j/t = 1/(16·8^j)). With
B(t') ≤ R B(t) (2h_j/t)^a for a level-j link of duration t' ≤ 2h_j (`ratio_up`), the link
costs sum to at most C B(t) u^k. -/
lemma level_sum {a k : ℝ} (ha : 0 < a) (hk : 0 ≤ k) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ (t u : ℝ) (L : ℕ), 0 < t → 1 ≤ u →
      ∑ j ∈ Finset.range L, (2 * levelLen t j / t) ^ a * (u + j) ^ k ≤ S * u ^ k := by
  obtain ⟨S, hS, hsum⟩ := poly_geom ha hk
  refine ⟨S, hS, fun t u L ht hu => ?_⟩
  have huk : 0 ≤ u ^ k := Real.rpow_nonneg (by linarith) _
  have hterm : ∀ j : ℕ, (2 * levelLen t j / t) ^ a * (u + j) ^ k ≤
      u ^ k * ((1 + j : ℝ) ^ k * ((8 : ℝ) ^ (j : ℝ))⁻¹ ^ (a / 2)) := by
    intro j
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have h8 : (0 : ℝ) < (8 : ℝ) ^ (j : ℝ) := by positivity
    have e : 2 * levelLen t j / t = ((8 : ℝ) ^ (j : ℝ))⁻¹ / 16 := by
      unfold levelLen
      rw [Real.rpow_natCast]
      field_simp
      ring
    have hx0 : 0 < ((8 : ℝ) ^ (j : ℝ))⁻¹ := inv_pos.mpr h8
    have hx1 : ((8 : ℝ) ^ (j : ℝ))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (Real.one_le_rpow (by norm_num) hj)
    have h1 : (2 * levelLen t j / t) ^ a ≤ ((8 : ℝ) ^ (j : ℝ))⁻¹ ^ (a / 2) := by
      rw [e]
      calc (((8 : ℝ) ^ (j : ℝ))⁻¹ / 16) ^ a ≤ (((8 : ℝ) ^ (j : ℝ))⁻¹) ^ a :=
            Real.rpow_le_rpow (by positivity) (by linarith) ha.le
        _ ≤ ((8 : ℝ) ^ (j : ℝ))⁻¹ ^ (a / 2) :=
            Real.rpow_le_rpow_of_exponent_ge hx0 hx1 (by linarith)
    have h2 : (u + j) ^ k ≤ u ^ k * (1 + j : ℝ) ^ k := by
      rw [← Real.mul_rpow (by linarith) (by positivity)]
      exact Real.rpow_le_rpow (by linarith) (by nlinarith) hk
    have hp1 : 0 ≤ (2 * levelLen t j / t) ^ a := by
      rw [e]; positivity
    have hp2 : 0 ≤ ((8 : ℝ) ^ (j : ℝ))⁻¹ ^ (a / 2) := by positivity
    calc (2 * levelLen t j / t) ^ a * (u + j) ^ k
        ≤ ((8 : ℝ) ^ (j : ℝ))⁻¹ ^ (a / 2) * (u ^ k * (1 + j : ℝ) ^ k) :=
          mul_le_mul h1 h2 (Real.rpow_nonneg (by linarith) _) hp2
      _ = u ^ k * ((1 + j : ℝ) ^ k * ((8 : ℝ) ^ (j : ℝ))⁻¹ ^ (a / 2)) := by ring
  calc ∑ j ∈ Finset.range L, (2 * levelLen t j / t) ^ a * (u + j) ^ k
      ≤ ∑ j ∈ Finset.range L, u ^ k * ((1 + j : ℝ) ^ k * ((8 : ℝ) ^ (j : ℝ))⁻¹ ^ (a / 2)) :=
        Finset.sum_le_sum fun j _ => hterm j
    _ = u ^ k * ∑ j ∈ Finset.range L, (1 + j : ℝ) ^ k * ((8 : ℝ) ^ (j : ℝ))⁻¹ ^ (a / 2) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ u ^ k * S := mul_le_mul_of_nonneg_left (hsum L) huk
    _ = S * u ^ k := mul_comm _ _

/-- The union bound over a finite family. -/
lemma union_card {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (T : Finset ι)
    (A : ι → Set Ω) (ε : ℝ≥0∞) (h : ∀ i ∈ T, μ (A i) ≤ ε) :
    μ (⋃ i ∈ T, A i) ≤ T.card * ε := by
  calc μ (⋃ i ∈ T, A i) ≤ ∑ i ∈ T, μ (A i) := measure_biUnion_finset_le T A
    _ ≤ T.card • ε := Finset.sum_le_card_nsmul T _ ε h
    _ = T.card * ε := nsmul_eq_mul _ _

/-- The sum over the levels: with at most A 8^{4j} links at level j, each failing with
probability ≤ Cst e^{−12(u+j)}, the total is ≤ 2 A Cst e^{−u} (e^{12} ≥ 5^6 > 3·8^4). -/
lemma level_fail {A Cst u : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ Cst) (hu : 0 ≤ u) (L : ℕ) :
    ∑ j ∈ Finset.range L, A * (8 : ℝ) ^ (4 * j) * (Cst * exp (-(12 * (u + j)))) ≤
      2 * A * Cst * exp (-u) := by
  set ρ := (8 : ℝ) ^ 4 * exp (-12) with hρ
  have he2 : (5 : ℝ) ≤ exp 2 := by
    have := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num); norm_num at this ⊢
    linarith
  have he12 : (15625 : ℝ) ≤ exp 12 := by
    have e : exp 12 = exp 2 ^ 6 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [e]
    calc (15625 : ℝ) = 5 ^ 6 := by norm_num
      _ ≤ exp 2 ^ 6 := pow_le_pow_left₀ (by norm_num) he2 6
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ ≤ 1 / 2 := by
    rw [hρ, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    nlinarith
  have hterm : ∀ j : ℕ, A * (8 : ℝ) ^ (4 * j) * (Cst * exp (-(12 * (u + j)))) =
      A * Cst * exp (-(12 * u)) * ρ ^ j := by
    intro j
    rw [hρ, mul_pow, ← pow_mul, ← Real.exp_natCast_mul]
    have : -(12 * (u + j)) = -(12 * u) + ↑j * -12 := by ring
    rw [this, Real.exp_add]
    ring
  have hg : ∑ j ∈ Finset.range L, ρ ^ j ≤ 2 := by
    have hρne : ρ ≠ 1 := by linarith
    rw [geom_sum_eq hρne, ← neg_div_neg_eq, neg_sub, neg_sub, div_le_iff₀ (by linarith)]
    nlinarith [pow_nonneg hρ0 L]
  have hexp : exp (-(12 * u)) ≤ exp (-u) := Real.exp_le_exp.mpr (by linarith)
  calc ∑ j ∈ Finset.range L, A * (8 : ℝ) ^ (4 * j) * (Cst * exp (-(12 * (u + j))))
      = A * Cst * exp (-(12 * u)) * ∑ j ∈ Finset.range L, ρ ^ j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => hterm j
    _ ≤ A * Cst * exp (-(12 * u)) * 2 :=
        mul_le_mul_of_nonneg_left hg (by positivity)
    _ ≤ A * Cst * exp (-u) * 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp (by positivity)) (by norm_num)
    _ = 2 * A * Cst * exp (-u) := by ring

/-- The time indices of a level of mesh h: grid times i h with 0 ≤ i ≤ ⌈(D t + 2h)/h⌉. -/
def timeBox (D t h : ℝ) : Finset ℤ := Finset.Icc 0 ⌈(D * t + 2 * h) / h⌉

/-- The site indices of a level of mesh M around z, radius ρ: grid sites m M. -/
def siteBox (z ρ M : ℝ) : Finset ℤ := Finset.Icc (⌊(z - ρ) / M⌋ - 1) ⌈(z + ρ) / M⌉

/-- The grid time above an end a ≤ D t is i h for an index i in the time box. -/
lemma up_index {D t h a : ℝ} (hh : 0 < h) (ha : 0 ≤ a) (haD : a ≤ D * t) :
    ((⌊a / h⌋₊ + 2 : ℕ) : ℤ) ∈ timeBox D t h ∧
      gridUp h a = (((⌊a / h⌋₊ + 2 : ℕ) : ℤ) : ℝ) * h := by
  refine ⟨Finset.mem_Icc.mpr ⟨by positivity, ?_⟩, ?_⟩
  · have h1 := Nat.floor_le (div_nonneg ha hh.le)
    have h2 : a / h ≤ D * t / h := div_le_div_of_nonneg_right haD hh.le
    have h3 : D * t / h + 2 = (D * t + 2 * h) / h := by field_simp
    have h4 := Int.le_ceil ((D * t + 2 * h) / h)
    have : ((((⌊a / h⌋₊ + 2 : ℕ) : ℤ)) : ℝ) ≤ (⌈(D * t + 2 * h) / h⌉ : ℝ) := by
      push_cast; linarith
    exact_mod_cast this
  · unfold gridUp; push_cast; ring

/-- The grid time below an end b with 2h ≤ b ≤ D t is i h for an index i in the time box. -/
lemma down_index {D t h b : ℝ} (hh : 0 < h) (hb : 2 * h ≤ b) (hbD : b ≤ D * t) :
    ⌈b / h⌉ - 2 ∈ timeBox D t h ∧ gridDown h b = ((⌈b / h⌉ - 2 : ℤ) : ℝ) * h := by
  refine ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
  · have h1 : (2 : ℝ) ≤ b / h := by rw [le_div_iff₀ hh]; linarith
    have h2 := (Int.le_ceil (b / h))
    have : (2 : ℝ) ≤ (⌈b / h⌉ : ℝ) := h1.trans h2
    have : (2 : ℤ) ≤ ⌈b / h⌉ := by exact_mod_cast this
    omega
  · have h2 : b / h ≤ (D * t + 2 * h) / h :=
      div_le_div_of_nonneg_right (by linarith) hh.le
    have := Int.ceil_mono h2
    omega
  · unfold gridDown; push_cast; ring

/-- The grid site of x (`gridSite M x = M (x / M)`) has its index in the site box when
|x − z| ≤ ρ. -/
lemma site_index {M x : ℤ} {z ρ : ℝ} (hM : 0 < M) (hx : |(x : ℝ) - z| ≤ ρ) :
    x / M ∈ siteBox z ρ M := by
  obtain ⟨h1, h2⟩ := gridSite_near hM x
  unfold gridSite at h1 h2
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have r1 : (M : ℝ) * ((x / M : ℤ) : ℝ) ≤ x := by
    have : ((0 : ℤ) : ℝ) ≤ ((x - M * (x / M) : ℤ) : ℝ) := Int.cast_le.mpr h1
    push_cast at this; linarith
  have r2 : (x : ℝ) - M < M * ((x / M : ℤ) : ℝ) := by
    have : ((x - M * (x / M) : ℤ) : ℝ) < ((M : ℤ) : ℝ) := Int.cast_lt.mpr h2
    push_cast at this; linarith
  have hx1 := (abs_le.mp hx).1
  have hx2 := (abs_le.mp hx).2
  refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
  · have hq : (z - ρ) / M - 1 < ((x / M : ℤ) : ℝ) := by
      rw [div_sub_one hMr.ne', div_lt_iff₀ hMr]; linarith
    have hf := Int.floor_le ((z - ρ) / M)
    have : ((⌊(z - ρ) / M⌋ - 1 : ℤ) : ℝ) < ((x / M : ℤ) : ℝ) := by push_cast; linarith
    exact (Int.cast_lt.mp this).le
  · have hq : ((x / M : ℤ) : ℝ) ≤ (z + ρ) / M := by
      rw [le_div_iff₀ hMr]; linarith
    have := hq.trans (Int.le_ceil ((z + ρ) / M))
    exact_mod_cast this

lemma timeBox_card {D t h : ℝ} (hh : 0 < h) (hDt : 0 ≤ D * t) :
    ((timeBox D t h).card : ℝ) ≤ D * t / h + 4 := by
  unfold timeBox
  rw [Int.card_Icc, sub_zero]
  have hc : 0 ≤ ⌈(D * t + 2 * h) / h⌉ + 1 := by
    have : (0 : ℝ) ≤ (D * t + 2 * h) / h := div_nonneg (by linarith) hh.le
    have := Int.le_ceil ((D * t + 2 * h) / h)
    have : (0 : ℤ) ≤ ⌈(D * t + 2 * h) / h⌉ := Int.ceil_nonneg (by assumption)
    omega
  have e : (((⌈(D * t + 2 * h) / h⌉ + 1).toNat : ℕ) : ℝ) = ⌈(D * t + 2 * h) / h⌉ + 1 := by
    have : (((⌈(D * t + 2 * h) / h⌉ + 1).toNat : ℕ) : ℤ) = ⌈(D * t + 2 * h) / h⌉ + 1 :=
      Int.toNat_of_nonneg hc
    exact_mod_cast this
  rw [e]
  have h3 : (D * t + 2 * h) / h = D * t / h + 2 := by field_simp
  have := Int.ceil_lt_add_one ((D * t + 2 * h) / h)
  linarith

lemma siteBox_card {z ρ M : ℝ} (hM : 0 < M) (hρ : 0 ≤ ρ) :
    ((siteBox z ρ M).card : ℝ) ≤ 2 * ρ / M + 4 := by
  unfold siteBox
  rw [Int.card_Icc]
  have hf := Int.floor_le ((z - ρ) / M)
  have hf2 := Int.lt_floor_add_one ((z - ρ) / M)
  have hc := Int.le_ceil ((z + ρ) / M)
  have hc2 := Int.ceil_lt_add_one ((z + ρ) / M)
  have hle : (z - ρ) / M ≤ (z + ρ) / M := div_le_div_of_nonneg_right (by linarith) hM.le
  have hnn : 0 ≤ ⌈(z + ρ) / M⌉ + 1 - (⌊(z - ρ) / M⌋ - 1) := by
    have : (⌊(z - ρ) / M⌋ : ℝ) ≤ ⌈(z + ρ) / M⌉ := hf.trans (hle.trans hc)
    have : ⌊(z - ρ) / M⌋ ≤ ⌈(z + ρ) / M⌉ := by exact_mod_cast this
    omega
  have e : (((⌈(z + ρ) / M⌉ + 1 - (⌊(z - ρ) / M⌋ - 1)).toNat : ℕ) : ℝ) =
      ⌈(z + ρ) / M⌉ + 1 - (⌊(z - ρ) / M⌋ - 1) := by
    have : (((⌈(z + ρ) / M⌉ + 1 - (⌊(z - ρ) / M⌋ - 1)).toNat : ℕ) : ℤ) =
        ⌈(z + ρ) / M⌉ + 1 - (⌊(z - ρ) / M⌋ - 1) := Int.toNat_of_nonneg hnn
    exact_mod_cast this
  rw [e]
  have h3 : (z + ρ) / M - (z - ρ) / M = 2 * ρ / M := by field_simp; ring
  linarith

/-- Widths at two scales: W_t / W_h ≤ t / h for t₀ ≤ h ≤ t (the square-root clause of
`Ratios`), so a level-j site box has at most 2D t/h_j + 4 = 64 D 8^j + 4 sites. -/
lemma width_ratio {B : ℝ → ℝ} {t₀ a b R : ℝ} (hR : Ratios B t₀ a b R) {h t : ℝ}
    (hh : t₀ ≤ h) (hht : h ≤ t) : B t ^ 2 ≤ t / h * B h ^ 2 := by
  obtain ⟨ht₀, -, -, -, -, hB, -, hrat⟩ := hR
  have h1 := (hrat h t hh hht).2.2
  have hBh := hB h hh
  have hBt := hB t (hh.trans hht)
  have hh0 : 0 < h := by linarith
  have hq : 0 ≤ B t / B h := div_nonneg hBt.le hBh.le
  have hsq : (B t / B h) ^ 2 ≤ t / h := by
    have := pow_le_pow_left₀ hq h1 2
    rwa [Real.sq_sqrt (div_nonneg (by linarith) hh0.le)] at this
  rw [div_pow, div_le_iff₀ (by positivity)] at hsq
  exact hsq

/-- The end pieces' union bound. By maximality of J, t ≤ 256 C₂ 8^J (u + J + 1); then with
κ C₂ ≥ 8, (1+t)² e^{−κ C₂ (u+J)} ≤ 4 (257 C₂)² e^{−u} (64 ≤ e^6, (x+1)² ≤ 4 e^x). -/
lemma end_sum {C₂ κ u t : ℝ} {J : ℕ} (hC₂ : 1 ≤ C₂) (hu : 0 ≤ u) (ht : 0 ≤ t)
    (hmax : t ≤ 256 * C₂ * 8 ^ J * (u + J + 1)) (hκ : 8 ≤ κ * C₂) :
    (1 + t) ^ 2 * exp (-(κ * C₂ * (u + J))) ≤ 4 * (257 * C₂) ^ 2 * exp (-u) := by
  have hJ : (0 : ℝ) ≤ J := Nat.cast_nonneg J
  have h8 : (1 : ℝ) ≤ 8 ^ J := one_le_pow₀ (by norm_num)
  have hx : 0 ≤ u + J := by linarith
  have h1 : 1 + t ≤ 257 * C₂ * 8 ^ J * (u + J + 1) := by
    have : 1 ≤ C₂ * 8 ^ J * (u + J + 1) := by
      have := mul_le_mul hC₂ h8 (by norm_num) (by linarith)
      nlinarith
    nlinarith
  have he2 : (5 : ℝ) ≤ exp 2 := by
    have := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num); norm_num at this ⊢
    linarith
  have h64 : (64 : ℝ) ≤ exp 6 := by
    have e : exp 6 = exp 2 ^ 3 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [e]; nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5) he2 3]
  have hpow : (64 : ℝ) ^ J ≤ exp (6 * J) := by
    rw [show (6 : ℝ) * J = J * 6 by ring, Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (by norm_num) h64 J
  have hq : (u + J + 1) ^ 2 ≤ 4 * exp (u + J) := by
    have := Real.quadratic_le_exp_of_nonneg hx
    nlinarith
  have h2 : (1 + t) ^ 2 ≤ (257 * C₂) ^ 2 * (64 : ℝ) ^ J * (u + J + 1) ^ 2 := by
    have : (1 + t) ^ 2 ≤ (257 * C₂ * 8 ^ J * (u + J + 1)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) h1 2
    calc (1 + t) ^ 2 ≤ (257 * C₂ * 8 ^ J * (u + J + 1)) ^ 2 := this
      _ = (257 * C₂) ^ 2 * (64 : ℝ) ^ J * (u + J + 1) ^ 2 := by
          rw [show (64 : ℝ) = 8 ^ 2 by norm_num, ← pow_mul, mul_comm 2 J, pow_mul]; ring
  have h3 : (1 + t) ^ 2 ≤ 4 * (257 * C₂) ^ 2 * exp (u + 7 * J) := by
    calc (1 + t) ^ 2 ≤ (257 * C₂) ^ 2 * (64 : ℝ) ^ J * (u + J + 1) ^ 2 := h2
      _ ≤ (257 * C₂) ^ 2 * exp (6 * J) * (4 * exp (u + J)) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hpow (by positivity)) hq
            (by positivity) (by positivity)
      _ = 4 * (257 * C₂) ^ 2 * exp (u + 7 * J) := by
          have e : exp (u + 7 * J) = exp (6 * J) * exp (u + J) := by
            rw [← Real.exp_add]; ring_nf
          rw [e]; ring
  have h4 : exp (u + 7 * J) * exp (-(κ * C₂ * (u + J))) ≤ exp (-u) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith
  calc (1 + t) ^ 2 * exp (-(κ * C₂ * (u + J)))
      ≤ 4 * (257 * C₂) ^ 2 * exp (u + 7 * J) * exp (-(κ * C₂ * (u + J))) :=
        mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
    _ = 4 * (257 * C₂) ^ 2 * (exp (u + 7 * J) * exp (-(κ * C₂ * (u + J)))) := by ring
    _ ≤ 4 * (257 * C₂) ^ 2 * exp (-u) := mul_le_mul_of_nonneg_left h4 (by positivity)

/-- The ends' extra cost: with h_J ≤ 8 C₂ (u + J + 1) (maximality of J) and 2^J < t,
max(v,0) · 4 h_J ≤ A B(t) u (`count_pow`, `ratio_low`), as in `cost_absorb`. -/
lemma end_cost {B : ℝ → ℝ} {t₀ a b R : ℝ} (hR : Ratios B t₀ a b R) {v C₂ : ℝ}
    (hC₂ : 0 ≤ C₂) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (u t hJ : ℝ) (J : ℕ), 1 ≤ u → t₀ ≤ t → (2 : ℝ) ^ J < t →
      hJ ≤ 8 * C₂ * (u + J + 1) → max v 0 * (4 * hJ) ≤ A * B t * u := by
  have ht₀ : 1 ≤ t₀ := hR.1
  have ha : 0 < a := hR.2.1
  have hR1 : 1 ≤ R := hR.2.2.2.2.1
  have hB := hR.2.2.2.2.2.1
  set β := B t₀ / R with hβ_def
  have hβ : 0 < β := div_pos (hB t₀ le_rfl) (by linarith)
  have ht₀a : 0 < t₀ ^ a := Real.rpow_pos_of_pos (by linarith) a
  set E := (1 + 2 * 1 / a) ^ (1 : ℝ) with hE
  have hE0 : 0 ≤ E := Real.rpow_nonneg (by positivity) _
  refine ⟨max v 0 * 64 * C₂ * E * t₀ ^ a / β, by positivity, ?_⟩
  intro u t hJ J hu ht h2 hJle
  have ht0 : 0 < t := by linarith
  have hBt := ratio_low hR ht
  have hT : t ^ a * β ≤ t₀ ^ a * B t := by
    have h := hBt
    rw [Real.div_rpow ht0.le (by linarith), mul_div_assoc', div_le_iff₀ ht₀a] at h
    linarith
  have hc := count_pow ha one_pos (by linarith) h2
  rw [Real.rpow_one, Real.rpow_one] at hc
  rw [Real.rpow_one] at hE
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
  have hv : 0 ≤ max v 0 := le_max_right _ _
  -- u + J + 1 ≤ 2 u (1 + J) ≤ 2 u E t^a
  have h3 : u + J + 1 ≤ 2 * u * (E * t ^ a) := by
    have : u + J + 1 ≤ 2 * u * (1 + J) := by nlinarith
    have hE' : (1 + J : ℝ) ≤ E * t ^ a := by rw [hE]; exact hc
    nlinarith
  have h4 : 4 * hJ ≤ 64 * C₂ * u * E * t ^ a := by nlinarith
  have h5 : 64 * C₂ * u * E * t ^ a * β ≤ 64 * C₂ * u * E * (t₀ ^ a * B t) := by
    have : 0 ≤ 64 * C₂ * u * E := by positivity
    nlinarith
  have h6 : 64 * C₂ * u * E * t ^ a ≤ 64 * C₂ * E * t₀ ^ a / β * B t * u := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hβ]
    nlinarith
  calc max v 0 * (4 * hJ) ≤ max v 0 * (64 * C₂ * E * t₀ ^ a / β * B t * u) :=
        mul_le_mul_of_nonneg_left (h4.trans h6) hv
    _ = max v 0 * 64 * C₂ * E * t₀ ^ a / β * B t * u := by ring

/-- Distances at a link: a site gap e ≤ c W_h + 2 at a link of duration d ≥ θ h
(0 < θ ≤ 1, h, d ≥ t₀) is ≤ (c/θ + 2/W_{t₀}) W_d. -/
lemma link_dist {B : ℝ → ℝ} {t₀ a b R : ℝ} (hR : Ratios B t₀ a b R) {h d θ c e : ℝ}
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hh : t₀ ≤ h) (hd : θ * h ≤ d) (hd0 : t₀ ≤ d) (hc : 0 ≤ c)
    (he : e ≤ c * B h ^ 2 + 2) : e ≤ (c / θ + 2 / B t₀ ^ 2) * B d ^ 2 := by
  have ht₀ : 1 ≤ t₀ := hR.1
  have hB := hR.2.2.2.2.2.1
  have hmono := hR.2.2.2.2.2.2.1
  have hd0' : 0 < d := by linarith
  have hBd := hB d hd0
  have hBt := hB t₀ le_rfl
  have hW : B h ^ 2 ≤ B d ^ 2 / θ := by
    rcases le_total d h with hdh | hhd
    · have h1 := width_ratio hR hd0 hdh
      have h2 : h / d ≤ 1 / θ := by
        rw [div_le_div_iff₀ hd0' hθ]; linarith
      calc B h ^ 2 ≤ h / d * B d ^ 2 := h1
        _ ≤ 1 / θ * B d ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
        _ = B d ^ 2 / θ := by ring
    · have h1 : B h ≤ B d := hmono (mem_Ici.mpr hh) (mem_Ici.mpr hd0) hhd
      have h2 : B h ^ 2 ≤ B d ^ 2 := pow_le_pow_left₀ (hB h hh).le h1 2
      exact h2.trans (le_div_self (sq_nonneg _) hθ hθ1)
  have hW0 : B t₀ ^ 2 ≤ B d ^ 2 :=
    pow_le_pow_left₀ hBt.le (hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hd0) hd0) 2
  have hW0p : 0 < B t₀ ^ 2 := by positivity
  have h3 : 2 ≤ 2 / B t₀ ^ 2 * B d ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hW0p]; linarith
  have h4 : c * B h ^ 2 ≤ c / θ * B d ^ 2 := by
    calc c * B h ^ 2 ≤ c * (B d ^ 2 / θ) := mul_le_mul_of_nonneg_left hW hc
      _ = c / θ * B d ^ 2 := by ring
  linarith

/-- A link (s, top, x, y) is good: a route over (s, top] from x to y of cost
≤ K B(top−s) u'^k. -/
def linkOK (n : Counts) (b : Marks) (v K k u' : ℝ) (B : ℝ → ℝ) (τ : Time × Time × ℤ × ℤ) :
    Prop :=
  ∃ cs r, Route n b τ.1 τ.2.2.1 (Ioc τ.1 τ.2.1) cs τ.2.2.2 r ∧
    v * ((τ.2.1 : ℝ) - τ.1) - r ≤ K * B ((τ.2.1 : ℝ) - τ.1) * u' ^ k

/-- A link in range of the one-pair estimate at parameter u'. -/
def linkCond (ts D' : ℝ) (B : ℝ → ℝ) (u' : ℝ) (τ : Time × Time × ℤ × ℤ) : Prop :=
  τ.1 ≤ τ.2.1 ∧ u' * ts ≤ (τ.2.1 : ℝ) - τ.1 ∧
    |(τ.2.2.2 : ℝ) - τ.2.2.1| ≤ D' * B ((τ.2.1 : ℝ) - τ.1) ^ 2

/-- The level site mesh M_j = max 1 ⌈W_{h_j}⌉. -/
def mesh (B : ℝ → ℝ) (t : ℝ) (j : ℕ) : ℤ := siteMesh (B (levelLen t j) ^ 2)

open Classical in
/-- The level-j links on the side of the second end: from a level-(j+1) grid point (time
i' h_{j+1}, site m' M_{j+1}) down to a level-j one (time i h_j, site m M_j), in range. -/
def topLinks (D t z ρ ts D' : ℝ) (B : ℝ → ℝ) (u : ℝ) (j : ℕ) :
    Finset (Time × Time × ℤ × ℤ) :=
  (((timeBox D t (levelLen t j) ×ˢ timeBox D t (levelLen t (j + 1))) ×ˢ
      (siteBox z ρ (mesh B t j) ×ˢ siteBox z ρ (mesh B t (j + 1)))).image fun p =>
    (((p.1.1 : ℝ) * levelLen t j).toNNReal, ((p.1.2 : ℝ) * levelLen t (j + 1)).toNNReal,
      p.2.2 * mesh B t (j + 1), p.2.1 * mesh B t j)).filter
    (linkCond ts D' B (12 * (u + j)))

open Classical in
/-- The level-j links on the side of the first end: from a level-j grid point (time i h_j,
site m M_j) down to a level-(j+1) one (time i' h_{j+1}, site m' M_{j+1}), in range. -/
def botLinks (D t z ρ ts D' : ℝ) (B : ℝ → ℝ) (u : ℝ) (j : ℕ) :
    Finset (Time × Time × ℤ × ℤ) :=
  (((timeBox D t (levelLen t j) ×ˢ timeBox D t (levelLen t (j + 1))) ×ˢ
      (siteBox z ρ (mesh B t j) ×ˢ siteBox z ρ (mesh B t (j + 1)))).image fun p =>
    (((p.1.2 : ℝ) * levelLen t (j + 1)).toNNReal, ((p.1.1 : ℝ) * levelLen t j).toNNReal,
      p.2.1 * mesh B t j, p.2.2 * mesh B t (j + 1))).filter
    (linkCond ts D' B (12 * (u + j)))

/-- Two grid sites of x at meshes M, M' differ by less than M + M'. -/
lemma gridSite_close {M M' x : ℤ} (hM : 0 < M) (hM' : 0 < M') :
    |((gridSite M x : ℤ) : ℝ) - gridSite M' x| ≤ M + M' := by
  obtain ⟨h1, h2⟩ := gridSite_near hM x
  obtain ⟨h3, h4⟩ := gridSite_near hM' x
  have : |gridSite M x - gridSite M' x| ≤ M + M' := by
    rw [abs_le]; constructor <;> omega
  exact_mod_cast this

/-- The mesh at level j is ≥ 1 and ≤ W_{h_j} + 1. -/
lemma mesh_bounds (B : ℝ → ℝ) (t : ℝ) (j : ℕ) :
    1 ≤ mesh B t j ∧ (mesh B t j : ℝ) ≤ B (levelLen t j) ^ 2 + 1 :=
  siteMesh_bounds _ (sq_nonneg _)

/-- J2 step 7 (e), the chain on the side of the second end (r, x), deterministic. If every
level-j link family (j < J) is good, there is a route from the level-J grid point down to
the level-0 grid point, of cost ≤ the sum of the link costs. -/
lemma top_chain {B : ℝ → ℝ} {t₀ a b R : ℝ} (hR : Ratios B t₀ a b R)
    {v D t z ρ ts D' K k u C₂ : ℝ} {J : ℕ} {n : Counts} {bm : Marks}
    (hts : 0 < ts) (hC₂ : 16 * ts ≤ C₂) (hC₂t : 2 * t₀ ≤ C₂) (hu : 1 ≤ u) (ht : 0 < t)
    (hfit : ∀ j ≤ J, C₂ * (u + j) ≤ levelLen t j) (hD' : 8 / 3 + 2 / B t₀ ^ 2 ≤ D')
    (hgood : ∀ j < J, ∀ τ ∈ topLinks D t z ρ ts D' B u j, linkOK n bm v K k (12 * (u + j)) B τ)
    {r : ℝ} {x : ℤ} (hr1 : t / 2 ≤ r) (hr2 : r ≤ D * t) (hx : |(x : ℝ) - z| ≤ ρ) :
    ∃ cs q, Route n bm (gridDown (levelLen t 0) r).toNNReal (gridSite (mesh B t J) x)
        (Ioc (gridDown (levelLen t 0) r).toNNReal (gridDown (levelLen t J) r).toNNReal) cs
        (gridSite (mesh B t 0) x) q ∧
      v * (((gridDown (levelLen t J) r).toNNReal : ℝ) - (gridDown (levelLen t 0) r).toNNReal)
        - q ≤ ∑ i ∈ Finset.range J, K * B (((gridDown (levelLen t (i + 1)) r).toNNReal : ℝ) -
          (gridDown (levelLen t i) r).toNNReal) * (12 * (u + i)) ^ k := by
  have ht₀ : 1 ≤ t₀ := hR.1
  have hB := hR.2.2.2.2.2.1
  have hmono := hR.2.2.2.2.2.2.1
  set τ : ℕ → Time := fun i => (gridDown (levelLen t i) r).toNNReal with hτ
  set zz : ℕ → ℤ := fun i => gridSite (mesh B t i) x with hzz
  have hlen : ∀ i, levelLen t i ≤ t / 32 := fun i => by
    unfold levelLen; exact div_le_self (by positivity) (one_le_pow₀ (by norm_num))
  have hpos : ∀ i, 0 < levelLen t i := levelLen_pos ht
  have hτc : ∀ i, (τ i : ℝ) = gridDown (levelLen t i) r := fun i => by
    have := (gridDown_bounds (b := r) (hpos i)).1
    have := hlen i
    exact Real.coe_toNNReal _ (by linarith)
  have hchain := chain_route (n := n) (b := bm) (v := v) τ zz
    (fun i => K * B ((τ (i + 1) : ℝ) - τ i) * (12 * (u + i)) ^ k) J
    (fun i _ => Real.toNNReal_le_toNNReal (down_times_mono ht i)) ?_
  · exact hchain.2
  intro i hi
  have hi1 : i + 1 ≤ J := hi
  set h := levelLen t i with hh_def
  have hh8 : levelLen t (i + 1) = h / 8 := levelLen_succ t i
  have hgap := down_gap (b := r) (hpos i)
  rw [← hh8] at hgap
  have hdur : (τ (i + 1) : ℝ) - τ i = gridDown (levelLen t (i + 1)) r - gridDown h r := by
    rw [hτc, hτc]
  have hfi := hfit i hi.le
  have hfi1 := hfit (i + 1) hi1
  have hJi : (1 : ℝ) ≤ u + i := by linarith [Nat.cast_nonneg (α := ℝ) i]
  have hh_t₀ : 2 * t₀ ≤ h := by
    have : C₂ ≤ C₂ * (u + i) := le_mul_of_one_le_right (by linarith) hJi
    linarith
  have hh1_t₀ : t₀ ≤ levelLen t (i + 1) := by
    have : C₂ ≤ C₂ * (u + (i + 1 : ℕ)) :=
      le_mul_of_one_le_right (by linarith) (by push_cast; linarith)
    linarith
  -- the tuple of the link is in the family
  obtain ⟨hm0, hmb⟩ := mesh_bounds B t i
  obtain ⟨hm0', hmb'⟩ := mesh_bounds B t (i + 1)
  have hMi : (0 : ℤ) < mesh B t i := by omega
  have hMi' : (0 : ℤ) < mesh B t (i + 1) := by omega
  obtain ⟨hidx, heq⟩ := down_index (D := D) (t := t) (hpos i) (by linarith [hlen i]) hr2
  obtain ⟨hidx', heq'⟩ := down_index (D := D) (t := t) (hpos (i + 1))
    (by linarith [hlen (i + 1)]) hr2
  have hs := site_index hMi hx
  have hs' := site_index hMi' hx
  have hcond : linkCond ts D' B (12 * (u + i)) (τ i, τ (i + 1), zz (i + 1), zz i) := by
    refine ⟨Real.toNNReal_le_toNNReal (down_times_mono ht i), ?_, ?_⟩
    · show 12 * (u + i) * ts ≤ (τ (i + 1) : ℝ) - τ i
      rw [hdur]
      have : 16 * ts * (u + i) ≤ h := by nlinarith
      nlinarith [hgap.1]
    · show |((zz i : ℤ) : ℝ) - zz (i + 1)| ≤ D' * B ((τ (i + 1) : ℝ) - τ i) ^ 2
      rw [hdur]
      have hclose := gridSite_close (x := x) hMi hMi'
      have hW1 : B (levelLen t (i + 1)) ^ 2 ≤ B h ^ 2 :=
        pow_le_pow_left₀ (hB _ hh1_t₀).le
          (hmono (mem_Ici.mpr hh1_t₀) (mem_Ici.mpr (by linarith)) (by rw [hh8]; linarith [hpos i]))
          2
      have he : |((zz i : ℤ) : ℝ) - zz (i + 1)| ≤ 2 * B h ^ 2 + 2 := by
        simp only [hzz]; linarith
      have hd : 3 / 4 * h ≤ gridDown (levelLen t (i + 1)) r - gridDown h r := by linarith [hgap.1]
      have hdl := link_dist hR (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num) (by linarith) hd
        (by linarith) (by norm_num) he
      have : (2 : ℝ) / (3 / 4) = 8 / 3 := by norm_num
      rw [this] at hdl
      exact hdl.trans (mul_le_mul_of_nonneg_right hD' (sq_nonneg _))
  have hmem : (τ i, τ (i + 1), zz (i + 1), zz i) ∈ topLinks D t z ρ ts D' B u i := by
    simp only [topLinks, Finset.mem_filter, Finset.mem_image]
    refine ⟨⟨((⌈r / h⌉ - 2, ⌈r / levelLen t (i + 1)⌉ - 2), (x / mesh B t i, x / mesh B t (i + 1))),
      Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hidx, hidx'⟩,
        Finset.mem_product.mpr ⟨hs, hs'⟩⟩, ?_⟩, hcond⟩
    simp only [hτ, hzz, gridSite, heq, heq', mul_comm, hh_def]
  exact hgood i hi _ hmem

/-- J2 step 7 (e), the chain on the side of the first end (s, y), deterministic. If every
level-j link family on this side is good (j < J), there is a route from the level-0 grid
point down to the level-J grid point, of cost ≤ the sum of the link costs; the link with
index i is at level J − (i + 1). -/
lemma bot_chain {B : ℝ → ℝ} {t₀ a b R : ℝ} (hR : Ratios B t₀ a b R)
    {v D t z ρ ts D' K k u C₂ : ℝ} {J : ℕ} {n : Counts} {bm : Marks}
    (hts : 0 < ts) (hC₂ : 16 * ts ≤ C₂) (hC₂t : 2 * t₀ ≤ C₂) (hu : 1 ≤ u) (ht : 0 < t)
    (hfit : ∀ j ≤ J, C₂ * (u + j) ≤ levelLen t j) (hD' : 8 / 3 + 2 / B t₀ ^ 2 ≤ D')
    (hgood : ∀ j < J, ∀ τ ∈ botLinks D t z ρ ts D' B u j, linkOK n bm v K k (12 * (u + j)) B τ)
    {s : Time} {y : ℤ} (hs : (s : ℝ) ≤ D * t) (hy : |(y : ℝ) - z| ≤ ρ) :
    ∃ cs q, Route n bm (gridUp (levelLen t J) s).toNNReal (gridSite (mesh B t 0) y)
        (Ioc (gridUp (levelLen t J) s).toNNReal (gridUp (levelLen t 0) s).toNNReal) cs
        (gridSite (mesh B t J) y) q ∧
      v * (((gridUp (levelLen t 0) s).toNNReal : ℝ) - (gridUp (levelLen t J) s).toNNReal)
        - q ≤ ∑ i ∈ Finset.range J, K * B (((gridUp (levelLen t (J - (i + 1))) s).toNNReal : ℝ) -
          (gridUp (levelLen t (J - i)) s).toNNReal) * (12 * (u + (J - (i + 1) : ℕ))) ^ k := by
  have ht₀ : 1 ≤ t₀ := hR.1
  have hB := hR.2.2.2.2.2.1
  have hmono := hR.2.2.2.2.2.2.1
  have hs0 : (0 : ℝ) ≤ s := s.coe_nonneg
  set τ : ℕ → Time := fun i => (gridUp (levelLen t (J - i)) s).toNNReal with hτ
  set zz : ℕ → ℤ := fun i => gridSite (mesh B t (J - i)) y with hzz
  have hpos : ∀ i, 0 < levelLen t i := levelLen_pos ht
  have hτc : ∀ i, (τ i : ℝ) = gridUp (levelLen t (J - i)) s := fun i => by
    have := (gridUp_bounds (hpos (J - i)) hs0).1
    exact Real.coe_toNNReal _ (by linarith [hpos (J - i)])
  have hchain := chain_route (n := n) (b := bm) (v := v) τ zz
    (fun i => K * B ((τ (i + 1) : ℝ) - τ i) * (12 * (u + (J - (i + 1) : ℕ))) ^ k) J
    (fun i hi => Real.toNNReal_le_toNNReal (up_times_mono ht hs0 hi)) ?_
  · simpa [hτ, hzz] using hchain.2
  intro i hi
  set j := J - (i + 1) with hj
  have hji : J - i = j + 1 := by omega
  have hjJ : j < J := by omega
  set h := levelLen t j with hh_def
  have hh8 : levelLen t (j + 1) = h / 8 := levelLen_succ t j
  have hgap := up_gap (hpos j) hs0
  rw [← hh8] at hgap
  have hdur : (τ (i + 1) : ℝ) - τ i = gridUp h s - gridUp (levelLen t (j + 1)) s := by
    rw [hτc, hτc, hji]
  have hfi := hfit j hjJ.le
  have hfi1 := hfit (j + 1) hjJ
  have hJi : (1 : ℝ) ≤ u + j := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hh_t₀ : 2 * t₀ ≤ h := by
    have : C₂ ≤ C₂ * (u + j) := le_mul_of_one_le_right (by linarith) hJi
    linarith
  have hh1_t₀ : t₀ ≤ levelLen t (j + 1) := by
    have : C₂ ≤ C₂ * (u + (j + 1 : ℕ)) :=
      le_mul_of_one_le_right (by linarith) (by push_cast; linarith)
    linarith
  obtain ⟨hm0, hmb⟩ := mesh_bounds B t j
  obtain ⟨hm0', hmb'⟩ := mesh_bounds B t (j + 1)
  have hMi : (0 : ℤ) < mesh B t j := by omega
  have hMi' : (0 : ℤ) < mesh B t (j + 1) := by omega
  obtain ⟨hidx, heq⟩ := up_index (D := D) (t := t) (hpos j) hs0 hs
  obtain ⟨hidx', heq'⟩ := up_index (D := D) (t := t) (hpos (j + 1)) hs0 hs
  have hsi := site_index hMi hy
  have hsi' := site_index hMi' hy
  have hcond : linkCond ts D' B (12 * (u + j)) (τ i, τ (i + 1), zz (i + 1), zz i) := by
    refine ⟨Real.toNNReal_le_toNNReal (up_times_mono ht hs0 hi), ?_, ?_⟩
    · show 12 * (u + j) * ts ≤ (τ (i + 1) : ℝ) - τ i
      rw [hdur]
      have : 16 * ts * (u + j) ≤ h := by nlinarith
      nlinarith [hgap.1]
    · show |((zz i : ℤ) : ℝ) - zz (i + 1)| ≤ D' * B ((τ (i + 1) : ℝ) - τ i) ^ 2
      rw [hdur]
      have hclose := gridSite_close (x := y) hMi' hMi
      have hW1 : B (levelLen t (j + 1)) ^ 2 ≤ B h ^ 2 :=
        pow_le_pow_left₀ (hB _ hh1_t₀).le
          (hmono (mem_Ici.mpr hh1_t₀) (mem_Ici.mpr (by linarith)) (by rw [hh8]; linarith [hpos j]))
          2
      have he : |((zz i : ℤ) : ℝ) - zz (i + 1)| ≤ 2 * B h ^ 2 + 2 := by
        have e1 : zz i = gridSite (mesh B t (j + 1)) y := by simp only [hzz, hji]
        have e2 : zz (i + 1) = gridSite (mesh B t j) y := by simp only [hzz, hj]
        rw [e1, e2]; linarith
      have hd : 3 / 4 * h ≤ gridUp h s - gridUp (levelLen t (j + 1)) s := by linarith [hgap.1]
      have hdl := link_dist hR (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num) (by linarith) hd
        (by linarith) (by norm_num) he
      have : (2 : ℝ) / (3 / 4) = 8 / 3 := by norm_num
      rw [this] at hdl
      exact hdl.trans (mul_le_mul_of_nonneg_right hD' (sq_nonneg _))
  have hmem : (τ i, τ (i + 1), zz (i + 1), zz i) ∈ botLinks D t z ρ ts D' B u j := by
    simp only [botLinks, Finset.mem_filter, Finset.mem_image]
    refine ⟨⟨((((⌊(s : ℝ) / h⌋₊ + 2 : ℕ) : ℤ), ((⌊(s : ℝ) / levelLen t (j + 1)⌋₊ + 2 : ℕ) : ℤ)),
      (y / mesh B t j, y / mesh B t (j + 1))),
      Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hidx, hidx'⟩,
        Finset.mem_product.mpr ⟨hsi, hsi'⟩⟩, ?_⟩, hcond⟩
    rw [show τ i = (gridUp (levelLen t (j + 1)) s).toNNReal by simp only [hτ, hji],
      show τ (i + 1) = (gridUp h s).toNNReal by simp only [hτ, hh_def, hj],
      show zz (i + 1) = gridSite (mesh B t j) y by simp only [hzz, hj],
      show zz i = gridSite (mesh B t (j + 1)) y by simp only [hzz, hji], heq, heq']
    simp only [gridSite, mul_comm, hh_def]
  exact hgood j hjJ _ hmem

/-- Widths are sublinear (b < 1/2): for every c > 0 there is H ≥ t₀ with W_h + 1 ≤ c h for
h ≥ H. So the level-J site mesh is within reach of the end walks, of length h_J / 2. -/
lemma width_small {B : ℝ → ℝ} {t₀ a b R : ℝ} (hR : Ratios B t₀ a b R) {c : ℝ} (hc : 0 < c) :
    ∃ H : ℝ, t₀ ≤ H ∧ ∀ h : ℝ, H ≤ h → B h ^ 2 + 1 ≤ c * h := by
  obtain ⟨ht₀, ha, hab, hb2, hR1, hB, -, hrat⟩ := hR
  have ht0 : 0 < t₀ := by linarith
  have hb : 0 < b := by linarith
  set A := (R * B t₀) ^ 2 with hA
  have hA0 : 0 ≤ A := sq_nonneg _
  have he : 0 < 1 - 2 * b := by linarith
  set X := max (max 1 (2 / (c * t₀))) ((2 * A / (c * t₀)) ^ (1 - 2 * b)⁻¹) with hX
  have hX1 : 1 ≤ X := le_trans (le_max_left _ _) (le_max_left _ _)
  refine ⟨t₀ * X, le_mul_of_one_le_right ht0.le hX1, fun h hh => ?_⟩
  have hct : 0 < c * t₀ := mul_pos hc ht0
  set x := h / t₀ with hx
  have hxX : X ≤ x := by rw [hx, le_div_iff₀ ht0]; linarith
  have hx1 : 1 ≤ x := hX1.trans hxX
  have hx0 : 0 < x := by linarith
  have hht : h = t₀ * x := by rw [hx]; field_simp
  have hth : t₀ ≤ h := by rw [hht]; exact le_mul_of_one_le_right ht0.le hx1
  -- B(h) ≤ R B(t₀) x^b, so B(h)² ≤ A x^{2b}
  have hBh : B h ≤ R * B t₀ * x ^ b := by
    have h1 := (hrat t₀ h le_rfl hth).2.1
    rw [div_le_iff₀ (hB t₀ le_rfl)] at h1
    rw [hx]; linarith
  have hBsq : B h ^ 2 ≤ A * x ^ (2 * b) := by
    have h0 := (hB h hth).le
    have := pow_le_pow_left₀ h0 hBh 2
    calc B h ^ 2 ≤ (R * B t₀ * x ^ b) ^ 2 := this
      _ = A * x ^ (2 * b) := by
        rw [hA, mul_pow, ← Real.rpow_natCast (x ^ b), ← Real.rpow_mul hx0.le]; push_cast; ring_nf
  -- x^{1−2b} ≥ 2A/(c t₀)
  have hpow : 2 * A / (c * t₀) ≤ x ^ (1 - 2 * b) := by
    have h1 : (2 * A / (c * t₀)) ^ (1 - 2 * b)⁻¹ ≤ x := (le_max_right _ _).trans hxX
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) h1 he.le
    rwa [← Real.rpow_mul (by positivity), inv_mul_cancel₀ he.ne', Real.rpow_one] at h2
  have hsplit : x ^ (2 * b) * x ^ (1 - 2 * b) = x := by
    rw [← Real.rpow_add hx0]; norm_num
  have h3 : A * x ^ (2 * b) ≤ c * t₀ / 2 * x := by
    have hp : 0 ≤ x ^ (2 * b) := Real.rpow_nonneg hx0.le _
    have : 2 * A ≤ c * t₀ * x ^ (1 - 2 * b) := by
      rw [div_le_iff₀ hct] at hpow; linarith
    nlinarith
  have h4 : 1 ≤ c * t₀ / 2 * x := by
    have h1 : 2 / (c * t₀) ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hxX
    rw [div_le_iff₀ hct] at h1; linarith
  have hch : c * h = c * t₀ / 2 * x + c * t₀ / 2 * x := by rw [hht]; ring
  linarith

/-- The boxes of level j: at most 36 D 8^j grid times and 68 D 8^j grid sites
(radius D W_t, mesh M_j ≥ W_{h_j}, W_t ≤ (t/h_j) W_{h_j}). -/
lemma box_bound {B : ℝ → ℝ} {t₀ a b R : ℝ} (hR : Ratios B t₀ a b R) {D t z : ℝ}
    (hD : 1 ≤ D) (ht : 0 < t) (j : ℕ) (hj : t₀ ≤ levelLen t j) (hjt : levelLen t j ≤ t) :
    ((timeBox D t (levelLen t j)).card : ℝ) ≤ 36 * D * 8 ^ j ∧
      ((siteBox z (D * B t ^ 2) (mesh B t j)).card : ℝ) ≤ 68 * D * 8 ^ j := by
  have hB := hR.2.2.2.2.2.1
  have ht₀ : 1 ≤ t₀ := hR.1
  have hh := levelLen_pos ht j
  have h8 : (1 : ℝ) ≤ 8 ^ j := one_le_pow₀ (by norm_num)
  have e : D * t / levelLen t j = 32 * D * 8 ^ j := by unfold levelLen; field_simp
  have et : t / levelLen t j = 32 * 8 ^ j := by unfold levelLen; field_simp
  have hWh := hB _ hj
  have hWh2 : 0 < B (levelLen t j) ^ 2 := by positivity
  have hMW : B (levelLen t j) ^ 2 ≤ (mesh B t j : ℝ) := by
    unfold mesh siteMesh; push_cast; exact le_max_of_le_right (Int.le_ceil _)
  have hM : (0 : ℝ) < mesh B t j := hWh2.trans_le hMW
  constructor
  · have := timeBox_card (D := D) (t := t) hh (by positivity)
    rw [e] at this; nlinarith
  · have hρ : 0 ≤ D * B t ^ 2 := by positivity
    have h1 := siteBox_card (z := z) hM hρ
    have h2 : 2 * (D * B t ^ 2) / mesh B t j ≤ 2 * (D * B t ^ 2) / B (levelLen t j) ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) hWh2 hMW
    have h3 : B t ^ 2 / B (levelLen t j) ^ 2 ≤ t / levelLen t j := by
      rw [div_le_iff₀ hWh2]; exact width_ratio hR hj hjt
    rw [et] at h3
    have h4 : 2 * (D * B t ^ 2) / B (levelLen t j) ^ 2 = 2 * D * (B t ^ 2 / B (levelLen t j) ^ 2) := by
      ring
    have h5 : 2 * D * (B t ^ 2 / B (levelLen t j) ^ 2) ≤ 2 * D * (32 * 8 ^ j) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    nlinarith

/-- The level-j link families have at most A_D 8^{4j} members, A_D = 36² 68² 64 D⁴. -/
lemma level_card {B : ℝ → ℝ} {t₀ a b R : ℝ} (hR : Ratios B t₀ a b R) {D t z ts D' u : ℝ}
    (hD : 1 ≤ D) (ht : 0 < t) (j : ℕ) (hj : t₀ ≤ levelLen t (j + 1)) :
    ((topLinks D t z (D * B t ^ 2) ts D' B u j).card : ℝ) ≤
        36 ^ 2 * 68 ^ 2 * 64 * D ^ 4 * (8 : ℝ) ^ (4 * j) ∧
      ((botLinks D t z (D * B t ^ 2) ts D' B u j).card : ℝ) ≤
        36 ^ 2 * 68 ^ 2 * 64 * D ^ 4 * (8 : ℝ) ^ (4 * j) := by
  have hlen : ∀ i, levelLen t i ≤ t := fun i => by
    unfold levelLen
    exact (div_le_self (by positivity) (one_le_pow₀ (by norm_num))).trans
      (div_le_self ht.le (by norm_num))
  have hj0 : t₀ ≤ levelLen t j := hj.trans (by rw [levelLen_succ]; linarith [levelLen_pos ht j])
  obtain ⟨a1, a2⟩ := box_bound hR (z := z) hD ht j hj0 (hlen j)
  obtain ⟨b1, b2⟩ := box_bound hR (z := z) hD ht (j + 1) hj (hlen (j + 1))
  set T := ((timeBox D t (levelLen t j) ×ˢ timeBox D t (levelLen t (j + 1))) ×ˢ
      (siteBox z (D * B t ^ 2) (mesh B t j) ×ˢ siteBox z (D * B t ^ 2) (mesh B t (j + 1))))
  have hT : (T.card : ℝ) ≤ 36 ^ 2 * 68 ^ 2 * 64 * D ^ 4 * (8 : ℝ) ^ (4 * j) := by
    simp only [T, Finset.card_product, Nat.cast_mul]
    have e : 36 ^ 2 * 68 ^ 2 * 64 * D ^ 4 * (8 : ℝ) ^ (4 * j) =
        (36 * D * 8 ^ j) * (36 * D * 8 ^ (j + 1)) * ((68 * D * 8 ^ j) * (68 * D * 8 ^ (j + 1))) := by
      ring
    rw [e]
    apply mul_le_mul (mul_le_mul a1 b1 (by positivity) (by positivity))
      (mul_le_mul a2 b2 (by positivity) (by positivity)) (by positivity) (by positivity)
  constructor
  · refine le_trans ?_ hT
    unfold topLinks
    classical
    exact_mod_cast (Finset.card_filter_le _ _).trans Finset.card_image_le
  · refine le_trans ?_ hT
    unfold botLinks
    classical
    exact_mod_cast (Finset.card_filter_le _ _).trans Finset.card_image_le

open Classical in
/-- The central links: from a level-0 grid point above the first end (time i h_0, site of
y) up to one below the second end (time i' h_0, site of x), in range at parameter u. -/
def centralLinks (D t z ρ ts D' : ℝ) (B : ℝ → ℝ) (u : ℝ) : Finset (Time × Time × ℤ × ℤ) :=
  (((timeBox D t (levelLen t 0) ×ˢ timeBox D t (levelLen t 0)) ×ˢ
      (siteBox z ρ (mesh B t 0) ×ˢ siteBox z ρ (mesh B t 0))).image fun p =>
    (((p.1.1 : ℝ) * levelLen t 0).toNNReal, ((p.1.2 : ℝ) * levelLen t 0).toNNReal,
      p.2.2 * mesh B t 0, p.2.1 * mesh B t 0)).filter (linkCond ts D' B u)

lemma central_card {B : ℝ → ℝ} {t₀ a b R : ℝ} (hR : Ratios B t₀ a b R) {D t z ts D' u : ℝ}
    (hD : 1 ≤ D) (ht : 0 < t) (h0 : t₀ ≤ levelLen t 0) :
    ((centralLinks D t z (D * B t ^ 2) ts D' B u).card : ℝ) ≤ 36 ^ 2 * 68 ^ 2 * D ^ 4 := by
  have hlen : levelLen t 0 ≤ t := by simp only [levelLen]; norm_num; linarith
  obtain ⟨a1, a2⟩ := box_bound hR (z := z) hD ht 0 h0 hlen
  simp only [pow_zero, mul_one] at a1 a2
  refine le_trans (b := (((timeBox D t (levelLen t 0) ×ˢ timeBox D t (levelLen t 0)) ×ˢ
      (siteBox z (D * B t ^ 2) (mesh B t 0) ×ˢ siteBox z (D * B t ^ 2) (mesh B t 0))).card : ℝ))
    ?_ ?_
  · unfold centralLinks
    classical
    exact_mod_cast (Finset.card_filter_le _ _).trans Finset.card_image_le
  · simp only [Finset.card_product, Nat.cast_mul]
    have e : 36 ^ 2 * 68 ^ 2 * D ^ 4 = (36 * D) * (36 * D) * ((68 * D) * (68 * D)) := by ring
    rw [e]
    exact mul_le_mul (mul_le_mul a1 a1 (by positivity) (by positivity))
      (mul_le_mul a2 a2 (by positivity) (by positivity)) (by positivity) (by positivity)

/-- Two grid sites at one mesh M are at most |y − x| + M apart. -/
lemma gridSite_gap {M : ℤ} (hM : 0 < M) (x y : ℤ) :
    |((gridSite M y : ℤ) : ℝ) - gridSite M x| ≤ |(y : ℝ) - x| + M := by
  obtain ⟨h1, h2⟩ := gridSite_near hM x
  obtain ⟨h3, h4⟩ := gridSite_near hM y
  have c1 : (0 : ℝ) ≤ x - gridSite M x := by exact_mod_cast h1
  have c2 : (x : ℝ) - gridSite M x < M := by exact_mod_cast h2
  have c3 : (0 : ℝ) ≤ y - gridSite M y := by exact_mod_cast h3
  have c4 : (y : ℝ) - gridSite M y < M := by exact_mod_cast h4
  rw [abs_le]
  constructor <;> linarith [le_abs_self ((y : ℝ) - x), neg_abs_le ((y : ℝ) - x)]

/-- J2 step 7 (e), the central link, deterministic: if the central family is good, the
level-0 grid point above the first end is joined to the level-0 grid point below the second
end, at cost ≤ K B(d) u^k for the duration d. -/
lemma central_link {B : ℝ → ℝ} {t₀ a b R : ℝ} (hR : Ratios B t₀ a b R)
    {v D t z ts D' K k u C₂ : ℝ} {n : Counts} {bm : Marks}
    (hD : 1 ≤ D) (hts : 0 < ts) (hC₂ : 16 * ts ≤ C₂) (hC₂t : 2 * t₀ ≤ C₂) (hu : 1 ≤ u)
    (ht : 0 < t) (h0fit : C₂ * u ≤ levelLen t 0) (hD' : (2 * D + 1) * (8 / 3) + 2 / B t₀ ^ 2 ≤ D')
    (hgood : ∀ τ ∈ centralLinks D t z (D * B t ^ 2) ts D' B u, linkOK n bm v K k u B τ)
    {s r : Time} {x y : ℤ} (hr : (r : ℝ) ≤ D * t) (h1 : t / 2 ≤ (r : ℝ) - s)
    (h2 : (r : ℝ) - s ≤ 2 * t) (hx : |(x : ℝ) - z| ≤ D * B t ^ 2)
    (hy : |(y : ℝ) - z| ≤ D * B t ^ 2) :
    ∃ cs q, Route n bm (gridUp (levelLen t 0) s).toNNReal (gridSite (mesh B t 0) x)
        (Ioc (gridUp (levelLen t 0) s).toNNReal (gridDown (levelLen t 0) r).toNNReal) cs
        (gridSite (mesh B t 0) y) q ∧
      v * (((gridDown (levelLen t 0) r).toNNReal : ℝ) - (gridUp (levelLen t 0) s).toNNReal) - q ≤
        K * B (((gridDown (levelLen t 0) r).toNNReal : ℝ) - (gridUp (levelLen t 0) s).toNNReal) *
          u ^ k := by
  have ht₀ : 1 ≤ t₀ := hR.1
  have hB := hR.2.2.2.2.2.1
  have hmono := hR.2.2.2.2.2.2.1
  have hs0 : (0 : ℝ) ≤ s := s.coe_nonneg
  set h := levelLen t 0 with hh_def
  have hh : 0 < h := levelLen_pos ht 0
  have h32 : h = t / 32 := by simp [hh_def, levelLen]
  have hgap := central_gap ht hs0 h1 h2
  rw [← hh_def] at hgap
  have hup := gridUp_bounds hh hs0
  have hdn := gridDown_bounds (b := (r : ℝ)) hh
  have hτ1 : ((gridUp h s).toNNReal : ℝ) = gridUp h s := Real.coe_toNNReal _ (by linarith)
  have hτ2 : ((gridDown h r).toNNReal : ℝ) = gridDown h r := Real.coe_toNNReal _ (by linarith)
  have hdur : ((gridDown h r).toNNReal : ℝ) - (gridUp h s).toNNReal = gridDown h r - gridUp h s := by
    rw [hτ1, hτ2]
  have hCu : C₂ ≤ C₂ * u := le_mul_of_one_le_right (by linarith) hu
  have htt₀ : t₀ ≤ t := by linarith
  obtain ⟨hm0, -⟩ := mesh_bounds B t 0
  have hM : (0 : ℤ) < mesh B t 0 := by omega
  obtain ⟨hidx, heq⟩ := up_index (D := D) (t := t) hh hs0 (by linarith)
  obtain ⟨hidx', heq'⟩ := down_index (D := D) (t := t) hh (by linarith) hr
  have hsx := site_index hM hx
  have hsy := site_index hM hy
  have hcond : linkCond ts D' B u ((gridUp h s).toNNReal, (gridDown h r).toNNReal,
      gridSite (mesh B t 0) x, gridSite (mesh B t 0) y) := by
    refine ⟨Real.toNNReal_le_toNNReal (by linarith), ?_, ?_⟩
    · show u * ts ≤ ((gridDown h r).toNNReal : ℝ) - (gridUp h s).toNNReal
      rw [hdur]
      have : 16 * ts * u ≤ h := by nlinarith
      nlinarith
    · show |((gridSite (mesh B t 0) y : ℤ) : ℝ) - gridSite (mesh B t 0) x| ≤
        D' * B (((gridDown h r).toNNReal : ℝ) - (gridUp h s).toNNReal) ^ 2
      rw [hdur]
      have hWh : B h ^ 2 ≤ B t ^ 2 :=
        pow_le_pow_left₀ (hB h (by linarith)).le
          (hmono (mem_Ici.mpr (by linarith)) (mem_Ici.mpr htt₀) (by linarith)) 2
      have hmb := (mesh_bounds B t 0).2
      have hg := gridSite_gap hM x y
      have hyx : |(y : ℝ) - x| ≤ 2 * (D * B t ^ 2) := by
        have := abs_sub_le (y : ℝ) z x
        rw [abs_sub_comm (z : ℝ) x] at this; linarith
      have he : |((gridSite (mesh B t 0) y : ℤ) : ℝ) - gridSite (mesh B t 0) x| ≤
          (2 * D + 1) * B t ^ 2 + 2 := by nlinarith
      have hdl := link_dist hR (by norm_num : (0 : ℝ) < 3 / 8) (by norm_num) htt₀
        (show 3 / 8 * t ≤ gridDown h r - gridUp h s by linarith) (by linarith)
        (by positivity) he
      have : (2 * D + 1) / (3 / 8) = (2 * D + 1) * (8 / 3) := by ring
      rw [this] at hdl
      exact hdl.trans (mul_le_mul_of_nonneg_right hD' (sq_nonneg _))
  have hmem : ((gridUp h s).toNNReal, (gridDown h r).toNNReal, gridSite (mesh B t 0) x,
      gridSite (mesh B t 0) y) ∈ centralLinks D t z (D * B t ^ 2) ts D' B u := by
    simp only [centralLinks, Finset.mem_filter, Finset.mem_image]
    refine ⟨⟨((((⌊(s : ℝ) / h⌋₊ + 2 : ℕ) : ℤ), ⌈(r : ℝ) / h⌉ - 2),
      (y / mesh B t 0, x / mesh B t 0)),
      Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hidx, hidx'⟩,
        Finset.mem_product.mpr ⟨hsy, hsx⟩⟩, ?_⟩, hcond⟩
    rw [heq, heq']
    simp only [gridSite, mul_comm, hh_def]
  exact hgood _ hmem

/-- The sites x with |x − z| ≤ ρ. -/
def endSites (z ρ : ℝ) : Finset ℤ := Finset.Icc ⌈z - ρ⌉ ⌊z + ρ⌋

/-- The window of the end walks, h_J / 2. -/
def walkLen (t : ℝ) (J : ℕ) : Time := (levelLen t J / 2).toNNReal

/-- The end walks at the second end: from (r, x) down to a level-J grid time i h_J, at the
level-J grid site of x; windows (i h_J, i h_J + h_J/2]. -/
def topWalks (D t z ρ : ℝ) (B : ℝ → ℝ) (J : ℕ) : Finset (Time × ℤ × ℤ) :=
  (timeBox D t (levelLen t J) ×ˢ endSites z ρ).image fun p =>
    (((p.1 : ℝ) * levelLen t J).toNNReal, p.2, gridSite (mesh B t J) p.2)

/-- The end walks at the first end: from a level-J grid time i h_J and the level-J grid site
of y down to (s, y); windows (i h_J − h_J/2, i h_J]. -/
def botWalks (D t z ρ : ℝ) (B : ℝ → ℝ) (J : ℕ) : Finset (Time × ℤ × ℤ) :=
  (timeBox D t (levelLen t J) ×ˢ endSites z ρ).image fun p =>
    (((p.1 : ℝ) * levelLen t J - levelLen t J / 2).toNNReal, gridSite (mesh B t J) p.2, p.2)

lemma endSites_mem {z ρ : ℝ} {x : ℤ} (hx : |(x : ℝ) - z| ≤ ρ) : x ∈ endSites z ρ := by
  have h1 := (abs_le.mp hx).1
  have h2 := (abs_le.mp hx).2
  exact Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr (by linarith), Int.le_floor.mpr (by linarith)⟩

lemma endSites_card {z ρ : ℝ} (hρ : 0 ≤ ρ) : ((endSites z ρ).card : ℝ) ≤ 2 * ρ + 1 := by
  unfold endSites
  rw [Int.card_Icc]
  have h1 := Int.floor_le (z + ρ)
  have h2 := Int.le_ceil (z - ρ)
  rcases le_or_gt (⌊z + ρ⌋ + 1 - ⌈z - ρ⌉) 0 with h | h
  · rw [Int.toNat_of_nonpos h]; push_cast; linarith
  · have e : (((⌊z + ρ⌋ + 1 - ⌈z - ρ⌉).toNat : ℕ) : ℝ) = ⌊z + ρ⌋ + 1 - ⌈z - ρ⌉ := by
      have : (((⌊z + ρ⌋ + 1 - ⌈z - ρ⌉).toNat : ℕ) : ℤ) = ⌊z + ρ⌋ + 1 - ⌈z - ρ⌉ :=
        Int.toNat_of_nonneg h.le
      exact_mod_cast this
    rw [e]; linarith

lemma walks_card {D t z ρ : ℝ} {B : ℝ → ℝ} {J : ℕ} (hh : 0 < levelLen t J) (hDt : 0 ≤ D * t)
    (hρ : 0 ≤ ρ) :
    ((topWalks D t z ρ B J).card : ℝ) ≤ (D * t / levelLen t J + 4) * (2 * ρ + 1) ∧
      ((botWalks D t z ρ B J).card : ℝ) ≤ (D * t / levelLen t J + 4) * (2 * ρ + 1) := by
  have hT : (((timeBox D t (levelLen t J) ×ˢ endSites z ρ).card : ℕ) : ℝ) ≤
      (D * t / levelLen t J + 4) * (2 * ρ + 1) := by
    rw [Finset.card_product, Nat.cast_mul]
    exact mul_le_mul (timeBox_card hh hDt) (endSites_card hρ) (by positivity)
      (by have := timeBox_card (D := D) hh hDt; positivity)
  exact ⟨le_trans (by exact_mod_cast Finset.card_image_le) hT,
    le_trans (by exact_mod_cast Finset.card_image_le) hT⟩

/-- Joined is monotone in the cost. -/
lemma joined_mono {n : Counts} {m : Bits} {v : ℝ} {a b : Time} {x y : ℤ} {K K' : ℝ}
    (h : Joined n m v a b x y K) (hK : K ≤ K') : Joined n m v a b x y K' := by
  intro w h1 h2
  obtain ⟨q, V, hseg, hq⟩ := h w h1 h2
  exact ⟨q, V, hseg, hq.trans hK⟩

lemma level_anti {t : ℝ} (ht : 0 < t) {J : ℕ} (hJ : 1 ≤ J) : levelLen t J ≤ levelLen t 0 / 8 := by
  have h1 : levelLen t 1 = levelLen t 0 / 8 := levelLen_succ t 0
  rw [← h1]
  unfold levelLen
  exact div_le_div_of_nonneg_left (by positivity) (by norm_num)
    (by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 8) hJ)

lemma up_le {t a : ℝ} (ht : 0 < t) (ha : 0 ≤ a) (J : ℕ) :
    gridUp (levelLen t J) a ≤ gridUp (levelLen t 0) a := by
  rcases Nat.eq_zero_or_pos J with rfl | hJ
  · exact le_rfl
  · have h1 := gridUp_bounds (levelLen_pos ht J) ha
    have h2 := gridUp_bounds (levelLen_pos ht 0) ha
    have := level_anti ht hJ
    linarith [levelLen_pos ht 0]

lemma down_le {t b : ℝ} (ht : 0 < t) (J : ℕ) :
    gridDown (levelLen t 0) b ≤ gridDown (levelLen t J) b := by
  rcases Nat.eq_zero_or_pos J with rfl | hJ
  · exact le_rfl
  · have h1 := gridDown_bounds (b := b) (levelLen_pos ht J)
    have h2 := gridDown_bounds (b := b) (levelLen_pos ht 0)
    have := level_anti ht hJ
    linarith [levelLen_pos ht 0]

/-- J2 step 7 (e), the deterministic assembly. On the good event (every link of the chains
and the central link good, every end walk good) every admissible (s, r, x, y) is joined, at
the cost of the chains, the central link and the two end windows. -/
lemma joined_of_good {B : ℝ → ℝ} {t₀ a b R : ℝ} (hR : Ratios B t₀ a b R)
    {v D t z ts D' K k u C₂ : ℝ} {J : ℕ} {n : Counts} {m : Bits} (hn : regular n)
    (hD : 1 ≤ D) (hts : 0 < ts) (hC₂ : 16 * ts ≤ C₂) (hC₂t : 2 * t₀ ≤ C₂) (hu : 1 ≤ u)
    (ht : 0 < t) (hfit : ∀ j ≤ J, C₂ * (u + j) ≤ levelLen t j)
    (hD' : (2 * D + 1) * (8 / 3) + 2 / B t₀ ^ 2 ≤ D')
    (gT : ∀ j < J, ∀ τ ∈ topLinks D t z (D * B t ^ 2) ts D' B u j,
      linkOK n (marks m) v K k (12 * (u + j)) B τ)
    (gB : ∀ j < J, ∀ τ ∈ botLinks D t z (D * B t ^ 2) ts D' B u j,
      linkOK n (marks m) v K k (12 * (u + j)) B τ)
    (gC : ∀ τ ∈ centralLinks D t z (D * B t ^ 2) ts D' B u, linkOK n (marks m) v K k u B τ)
    (wT : ∀ τ ∈ topWalks D t z (D * B t ^ 2) B J, ∃ cs q,
      Route n (marks m) τ.1 τ.2.1 (Ioc τ.1 (τ.1 + walkLen t J)) cs τ.2.2 q ∧ 0 ≤ q)
    (wB : ∀ τ ∈ botWalks D t z (D * B t ^ 2) B J, ∃ cs q,
      Route n (marks m) τ.1 τ.2.1 (Ioc τ.1 (τ.1 + walkLen t J)) cs τ.2.2 q ∧ 0 ≤ q)
    {s r : Time} {x y : ℤ} (hr : (r : ℝ) ≤ D * t) (h1 : t / 2 ≤ (r : ℝ) - s)
    (h2 : (r : ℝ) - s ≤ 2 * t) (hx : |(x : ℝ) - z| ≤ D * B t ^ 2)
    (hy : |(y : ℝ) - z| ≤ D * B t ^ 2) :
    Joined n m v s r x y
      ((∑ i ∈ Finset.range J, K * B (((gridDown (levelLen t (i + 1)) r).toNNReal : ℝ) -
          (gridDown (levelLen t i) r).toNNReal) * (12 * (u + i)) ^ k) +
        (K * B (((gridDown (levelLen t 0) r).toNNReal : ℝ) - (gridUp (levelLen t 0) s).toNNReal) *
            u ^ k +
          ∑ i ∈ Finset.range J, K * B (((gridUp (levelLen t (J - (i + 1))) s).toNNReal : ℝ) -
            (gridUp (levelLen t (J - i)) s).toNNReal) * (12 * (u + (J - (i + 1) : ℕ))) ^ k) +
        v * (((r : ℝ) - s) - (((gridDown (levelLen t J) r).toNNReal : ℝ) -
          (gridUp (levelLen t J) s).toNNReal))) := by
  have ht₀ : 1 ≤ t₀ := hR.1
  have hs0 : (0 : ℝ) ≤ s := s.coe_nonneg
  have hD3 : 8 / 3 + 2 / B t₀ ^ 2 ≤ D' := by
    have : (8 : ℝ) / 3 ≤ (2 * D + 1) * (8 / 3) := by nlinarith
    linarith
  have hρ : |(x : ℝ) - z| ≤ D * B t ^ 2 := hx
  have hlen : ∀ i, levelLen t i ≤ t / 32 := fun i => by
    unfold levelLen; exact div_le_self (by positivity) (one_le_pow₀ (by norm_num))
  set hJ := levelLen t J with hJ_def
  have hhJ : 0 < hJ := levelLen_pos ht J
  have h0fit : C₂ * u ≤ levelLen t 0 := by simpa using hfit 0 (Nat.zero_le _)
  -- the chains and the central link
  have top := top_chain hR hts hC₂ hC₂t hu ht hfit hD3 gT (r := r) (x := x) (by linarith) hr hρ
  have bot := bot_chain hR hts hC₂ hC₂t hu ht hfit hD3 gB (s := s) (y := y) (by linarith) hy
  have cen := central_link hR hD hts hC₂ hC₂t hu ht h0fit hD' gC hr h1 h2 hx hy
  -- the times, as reals
  have hgap := central_gap ht hs0 h1 h2
  have hupJ := gridUp_bounds hhJ hs0
  have hdnJ := gridDown_bounds (b := (r : ℝ)) hhJ
  have hup0 := up_le ht hs0 J
  have hdn0 := down_le (b := (r : ℝ)) ht J
  have hend := end_times (b := (r : ℝ)) hhJ hs0
  rw [← hJ_def] at hup0 hdn0
  have c1 : ((gridUp hJ s).toNNReal : ℝ) = gridUp hJ s := Real.coe_toNNReal _ (by linarith)
  have c2 : ((gridUp (levelLen t 0) s).toNNReal : ℝ) = gridUp (levelLen t 0) s :=
    Real.coe_toNNReal _ (by linarith)
  have c3 : ((gridDown (levelLen t 0) r).toNNReal : ℝ) = gridDown (levelLen t 0) r :=
    Real.coe_toNNReal _ (by linarith)
  have c4 : ((gridDown hJ r).toNNReal : ℝ) = gridDown hJ r := Real.coe_toNNReal _ (by linarith)
  have cw : (walkLen t J : ℝ) = hJ / 2 := Real.coe_toNNReal _ (by linarith)
  have ca : ((gridUp hJ s - hJ / 2).toNNReal : ℝ) = gridUp hJ s - hJ / 2 :=
    Real.coe_toNNReal _ (by linarith)
  have o1 : (gridUp hJ s).toNNReal ≤ (gridUp (levelLen t 0) s).toNNReal :=
    Real.toNNReal_le_toNNReal hup0
  have o2 : (gridUp (levelLen t 0) s).toNNReal ≤ (gridDown (levelLen t 0) r).toNNReal :=
    Real.toNNReal_le_toNNReal (by linarith)
  have o3 : (gridDown (levelLen t 0) r).toNNReal ≤ (gridDown hJ r).toNNReal :=
    Real.toNNReal_le_toNNReal hdn0
  -- the middle part
  have mid := join_cost (o1.trans o2) o3 top (join_cost o1 o2 cen bot)
  -- the end walks
  obtain ⟨hm0, -⟩ := mesh_bounds B t J
  obtain ⟨idT, eqT⟩ := down_index (D := D) (t := t) hhJ (by linarith [hlen J]) hr
  obtain ⟨idB, eqB⟩ := up_index (D := D) (t := t) hhJ hs0 (by linarith)
  have memT : ((gridDown hJ r).toNNReal, x, gridSite (mesh B t J) x) ∈
      topWalks D t z (D * B t ^ 2) B J := by
    simp only [topWalks, Finset.mem_image]
    exact ⟨(⌈(r : ℝ) / hJ⌉ - 2, x), Finset.mem_product.mpr ⟨idT, endSites_mem hx⟩,
      by rw [eqT, hJ_def]⟩
  have memB : ((gridUp hJ s - hJ / 2).toNNReal, gridSite (mesh B t J) y, y) ∈
      botWalks D t z (D * B t ^ 2) B J := by
    simp only [botWalks, Finset.mem_image]
    exact ⟨(((⌊(s : ℝ) / hJ⌋₊ + 2 : ℕ) : ℤ), y), Finset.mem_product.mpr ⟨idB, endSites_mem hy⟩,
      by rw [eqB, hJ_def]⟩
  have topW := wT _ memT
  have botW := wB _ memB
  have hsum : (gridUp hJ s - hJ / 2).toNNReal + walkLen t J = (gridUp hJ s).toNNReal := by
    apply NNReal.coe_injective
    rw [NNReal.coe_add, ca, cw, c1]; ring
  rw [hsum] at botW
  have j := ends_joined (m := m) (v := v) hn
    (a := s) (a' := (gridUp hJ s - hJ / 2).toNNReal) (b' := (gridDown hJ r).toNNReal + walkLen t J)
    (b := r)
    (NNReal.coe_le_coe.mp (by rw [ca]; linarith)) (Real.toNNReal_le_toNNReal (by linarith))
    ((o1.trans o2).trans o3) le_self_add
    (NNReal.coe_lt_coe.mp (by rw [NNReal.coe_add, c4, cw]; linarith)) topW mid botW
  convert j using 2

/-- One link's width: for t₀ ≤ d ≤ 2h ≤ t, B(d) ≤ R B(t) (2h/t)^a. -/
lemma link_width {B : ℝ → ℝ} {t₀ a b R : ℝ} (hR : Ratios B t₀ a b R) {d h t : ℝ}
    (hd : t₀ ≤ d) (hdh : d ≤ 2 * h) (ht : 2 * h ≤ t) : B d ≤ R * B t * (2 * h / t) ^ a := by
  have ht₀ : 1 ≤ t₀ := hR.1
  have ha : 0 < a := hR.2.1
  have hR1 : 1 ≤ R := hR.2.2.2.2.1
  have hB := hR.2.2.2.2.2.1
  have h1 := ratio_up hR hd (hdh.trans ht)
  have ht0 : 0 < t := by linarith
  have h2 : (d / t) ^ a ≤ (2 * h / t) ^ a :=
    Real.rpow_le_rpow (div_nonneg (by linarith) ht0.le)
      (div_le_div_of_nonneg_right hdh ht0.le) ha.le
  have h3 : 0 ≤ R * B t := mul_nonneg (by linarith) (hB t (by linarith)).le
  exact h1.trans (mul_le_mul_of_nonneg_left h2 h3)

/-- The central link's width: for t₀ ≤ t and 0 ≤ d ≤ 2t, B(d) ≤ 2 B(t) (monotonicity below t,
the square-root clause above). -/
lemma central_width {B : ℝ → ℝ} {t₀ a b R : ℝ} (hR : Ratios B t₀ a b R) {d t : ℝ}
    (hd : t₀ ≤ d) (ht : t₀ ≤ t) (hdt : d ≤ 2 * t) : B d ≤ 2 * B t := by
  obtain ⟨ht₀, -, -, -, -, hB, hmono, hrat⟩ := hR
  have hBt := hB t ht
  rcases le_total d t with h | h
  · linarith [hmono (mem_Ici.mpr hd) (mem_Ici.mpr ht) h]
  · have h1 := (hrat t d ht h).2.2
    have h2 : Real.sqrt (d / t) ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      rw [div_le_iff₀ (by linarith)]; nlinarith
    rw [div_le_iff₀ hBt] at h1
    nlinarith

/-- J2 step 7 (e), the cost sum: the cost in `joined_of_good` is ≤ C B(t) u^k, with
k = max (1/(2a)) 1 and C from the level sum, the central link and the end windows. -/
lemma total_cost {B : ℝ → ℝ} {t₀ a b R : ℝ} (hR : Ratios B t₀ a b R)
    {v t K u C₂ S A : ℝ} {J : ℕ} (hK : 0 ≤ K) (hC₂t : 2 * t₀ ≤ C₂) (hu : 1 ≤ u) (ht : 0 < t)
    (hfit : ∀ j ≤ J, C₂ * (u + j) ≤ levelLen t j)
    (hS : ∀ L : ℕ, ∑ j ∈ Finset.range L, (2 * levelLen t j / t) ^ a * (u + j) ^ (2 * a)⁻¹ ≤
      S * u ^ (2 * a)⁻¹)
    (hA : max v 0 * (4 * levelLen t J) ≤ A * B t * u)
    {s r : Time} (h1 : t / 2 ≤ (r : ℝ) - s) (h2 : (r : ℝ) - s ≤ 2 * t) :
    ((∑ i ∈ Finset.range J, K * B (((gridDown (levelLen t (i + 1)) r).toNNReal : ℝ) -
          (gridDown (levelLen t i) r).toNNReal) * (12 * (u + i)) ^ (2 * a)⁻¹) +
        (K * B (((gridDown (levelLen t 0) r).toNNReal : ℝ) - (gridUp (levelLen t 0) s).toNNReal) *
            u ^ (2 * a)⁻¹ +
          ∑ i ∈ Finset.range J, K * B (((gridUp (levelLen t (J - (i + 1))) s).toNNReal : ℝ) -
            (gridUp (levelLen t (J - i)) s).toNNReal) *
              (12 * (u + (J - (i + 1) : ℕ))) ^ (2 * a)⁻¹) +
        v * (((r : ℝ) - s) - (((gridDown (levelLen t J) r).toNNReal : ℝ) -
          (gridUp (levelLen t J) s).toNNReal))) ≤
      (2 * K * R * 12 ^ (2 * a)⁻¹ * S + 2 * K + A) * B t * u ^ max (2 * a)⁻¹ 1 := by
  have ht₀ : 1 ≤ t₀ := hR.1
  have ha : 0 < a := hR.2.1
  have hR1 : 1 ≤ R := hR.2.2.2.2.1
  have hB := hR.2.2.2.2.2.1
  have hs0 : (0 : ℝ) ≤ s := s.coe_nonneg
  set k₀ := (2 * a)⁻¹ with hk₀
  have hk0 : 0 ≤ k₀ := by positivity
  have hpos : ∀ i, 0 < levelLen t i := levelLen_pos ht
  have hlen : ∀ i, levelLen t i ≤ t / 32 := fun i => by
    unfold levelLen; exact div_le_self (by positivity) (one_le_pow₀ (by norm_num))
  have hJ1 : ∀ j ≤ J, 2 * t₀ ≤ levelLen t j := fun j hj => by
    have := hfit j hj
    have : C₂ ≤ C₂ * (u + j) := le_mul_of_one_le_right (by linarith)
      (by linarith [Nat.cast_nonneg (α := ℝ) j])
    linarith
  have htt₀ : t₀ ≤ t := by linarith [hJ1 0 (Nat.zero_le _), hlen 0]
  have hBt := (hB t htt₀).le
  have h12 : ∀ w : ℝ, 0 ≤ w → (12 * w) ^ k₀ = 12 ^ k₀ * w ^ k₀ := fun w hw =>
    Real.mul_rpow (by norm_num) hw
  -- the term of level j, after the width bound
  set f : ℕ → ℝ := fun j => K * R * 12 ^ k₀ * B t * ((2 * levelLen t j / t) ^ a * (u + j) ^ k₀)
  have hsumf : ∑ j ∈ Finset.range J, f j ≤ K * R * 12 ^ k₀ * B t * (S * u ^ k₀) := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hS J) (by positivity)
  have term : ∀ j < J, ∀ d : ℝ, t₀ ≤ d → d ≤ 2 * levelLen t j →
      K * B d * (12 * (u + j)) ^ k₀ ≤ f j := by
    intro j hj d hd hdh
    have hw := link_width hR (t := t) hd hdh (by linarith [hlen j, hpos j])
    rw [h12 _ (by linarith [Nat.cast_nonneg (α := ℝ) j])]
    have hp : 0 ≤ (12 : ℝ) ^ k₀ * (u + j) ^ k₀ := by
      have : (0 : ℝ) ≤ u + j := by linarith [Nat.cast_nonneg (α := ℝ) j]
      positivity
    calc K * B d * (12 ^ k₀ * (u + j) ^ k₀)
        ≤ K * (R * B t * (2 * levelLen t j / t) ^ a) * (12 ^ k₀ * (u + j) ^ k₀) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hK) hp
      _ = f j := by simp only [f]; ring
  -- the second end's chain
  have top : ∑ i ∈ Finset.range J, K * B (((gridDown (levelLen t (i + 1)) r).toNNReal : ℝ) -
      (gridDown (levelLen t i) r).toNNReal) * (12 * (u + i)) ^ k₀ ≤
        ∑ j ∈ Finset.range J, f j := by
    apply Finset.sum_le_sum
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hr0 : t / 2 ≤ (r : ℝ) := by linarith
    have hg := down_gap (b := (r : ℝ)) (hpos i)
    rw [← levelLen_succ] at hg
    have d1 := (gridDown_bounds (b := (r : ℝ)) (hpos i)).1
    have d2 := (gridDown_bounds (b := (r : ℝ)) (hpos (i + 1))).1
    rw [Real.coe_toNNReal (gridDown (levelLen t (i + 1)) r) (by linarith [hlen (i + 1)]),
      Real.coe_toNNReal (gridDown (levelLen t i) r) (by linarith [hlen i])]
    exact term i hi' _ (by linarith [hJ1 i hi'.le]) hg.2
  -- the first end's chain, reflected
  have bot : ∑ i ∈ Finset.range J, K * B (((gridUp (levelLen t (J - (i + 1))) s).toNNReal : ℝ) -
      (gridUp (levelLen t (J - i)) s).toNNReal) * (12 * (u + (J - (i + 1) : ℕ))) ^ k₀ ≤
        ∑ j ∈ Finset.range J, f j := by
    rw [← Finset.sum_range_reflect (fun j => f j) J]
    apply Finset.sum_le_sum
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hji : J - i = (J - (i + 1)) + 1 := by omega
    have hj : J - (i + 1) < J := by omega
    have hJ1' := hJ1 (J - (i + 1)) hj.le
    have hg := up_gap (hpos (J - (i + 1))) hs0
    rw [← levelLen_succ, ← hji] at hg
    have u1 := (gridUp_bounds (hpos (J - (i + 1))) hs0).1
    have u2 := (gridUp_bounds (hpos (J - i)) hs0).1
    rw [Real.coe_toNNReal (gridUp (levelLen t (J - (i + 1))) s) (by linarith [hpos (J - (i + 1))]),
      Real.coe_toNNReal (gridUp (levelLen t (J - i)) s) (by linarith [hpos (J - i)])]
    have e : J - 1 - i = J - (i + 1) := by omega
    rw [e]
    exact term _ hj _ (by linarith) hg.2
  -- the central link
  have cen : K * B (((gridDown (levelLen t 0) r).toNNReal : ℝ) - (gridUp (levelLen t 0) s).toNNReal) *
      u ^ k₀ ≤ 2 * K * B t * u ^ k₀ := by
    have hgap := central_gap ht hs0 h1 h2
    have u0 := (gridUp_bounds (hpos 0) hs0).1
    have e0 : levelLen t 0 = t / 32 := by simp [levelLen]
    rw [Real.coe_toNNReal (gridDown (levelLen t 0) r) (by linarith),
      Real.coe_toNNReal (gridUp (levelLen t 0) s) (by linarith)]
    have hw := central_width hR (show t₀ ≤ gridDown (levelLen t 0) r - gridUp (levelLen t 0) s by
      linarith [hJ1 0 (Nat.zero_le _)]) htt₀ hgap.2
    have : 0 ≤ u ^ k₀ := Real.rpow_nonneg (by linarith) _
    calc K * B (gridDown (levelLen t 0) r - gridUp (levelLen t 0) s) * u ^ k₀
        ≤ K * (2 * B t) * u ^ k₀ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hK) this
      _ = 2 * K * B t * u ^ k₀ := by ring
  -- the end windows
  have ends : v * (((r : ℝ) - s) - (((gridDown (levelLen t J) r).toNNReal : ℝ) -
      (gridUp (levelLen t J) s).toNNReal)) ≤ A * B t * u := by
    have uJ := gridUp_bounds (hpos J) hs0
    have dJ := gridDown_bounds (b := (r : ℝ)) (hpos J)
    rw [Real.coe_toNNReal (gridDown (levelLen t J) r) (by linarith [hlen J]),
      Real.coe_toNNReal (gridUp (levelLen t J) s) (by linarith)]
    have hX0 : 0 ≤ ((r : ℝ) - s) - (gridDown (levelLen t J) r - gridUp (levelLen t J) s) := by
      linarith
    have hX : ((r : ℝ) - s) - (gridDown (levelLen t J) r - gridUp (levelLen t J) s) ≤
        4 * levelLen t J := by linarith
    calc v * (((r : ℝ) - s) - (gridDown (levelLen t J) r - gridUp (levelLen t J) s))
        ≤ max v 0 * (((r : ℝ) - s) - (gridDown (levelLen t J) r - gridUp (levelLen t J) s)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hX0
      _ ≤ max v 0 * (4 * levelLen t J) := mul_le_mul_of_nonneg_left hX (le_max_right _ _)
      _ ≤ A * B t * u := hA
  -- u^{k₀} ≤ u^k and u ≤ u^k
  have hA0 : 0 ≤ A := by
    by_contra hneg
    have : A * B t * u < 0 := by
      have hBp := hB t htt₀
      have : A * B t < 0 := mul_neg_of_neg_of_pos (lt_of_not_ge hneg) hBp
      nlinarith
    linarith [mul_nonneg (le_max_right v 0) (by linarith [hpos J] : (0 : ℝ) ≤ 4 * levelLen t J)]
  have hS0 : 0 ≤ S := by
    have := hS 0; simp at this
    by_contra hneg
    have : S * u ^ k₀ < 0 := mul_neg_of_neg_of_pos (lt_of_not_ge hneg) (Real.rpow_pos_of_pos (by linarith) _)
    linarith
  have m1 : u ^ k₀ ≤ u ^ max k₀ 1 := Real.rpow_le_rpow_of_exponent_le hu (le_max_left _ _)
  have m2 : u ≤ u ^ max k₀ 1 := by
    have := Real.rpow_le_rpow_of_exponent_le hu (le_max_right k₀ 1)
    rwa [Real.rpow_one] at this
  have hF : 0 ≤ K * R * 12 ^ k₀ * B t * S := by positivity
  calc _ ≤ ∑ j ∈ Finset.range J, f j + (2 * K * B t * u ^ k₀ + ∑ j ∈ Finset.range J, f j) +
        A * B t * u := by linarith
    _ ≤ K * R * 12 ^ k₀ * B t * (S * u ^ k₀) + (2 * K * B t * u ^ k₀ +
        K * R * 12 ^ k₀ * B t * (S * u ^ k₀)) + A * B t * u := by linarith
    _ = (2 * K * R * 12 ^ k₀ * S + 2 * K) * B t * u ^ k₀ + A * B t * u := by ring
    _ ≤ (2 * K * R * 12 ^ k₀ * S + 2 * K) * B t * u ^ max k₀ 1 + A * B t * u ^ max k₀ 1 := by
        have h3 : 0 ≤ (2 * K * R * 12 ^ k₀ * S + 2 * K) * B t := by positivity
        have h4 : 0 ≤ A * B t := mul_nonneg hA0 hBt
        nlinarith [mul_le_mul_of_nonneg_left m1 h3, mul_le_mul_of_nonneg_left m2 h4]
    _ = _ := by ring

/-- The end walks number at most (D + 4)(2 D W_{t₀} + 1)(1 + t)² at each end (h_J ≥ 1,
W_t ≤ (t/t₀) W_{t₀}). -/
lemma walk_count {B : ℝ → ℝ} {t₀ a b R : ℝ} (hR : Ratios B t₀ a b R) {D t z : ℝ} {J : ℕ}
    (hD : 1 ≤ D) (htt₀ : t₀ ≤ t) (hJ : 1 ≤ levelLen t J) :
    ((topWalks D t z (D * B t ^ 2) B J).card : ℝ) ≤
        (D + 4) * (2 * D * B t₀ ^ 2 + 1) * (1 + t) ^ 2 ∧
      ((botWalks D t z (D * B t ^ 2) B J).card : ℝ) ≤
        (D + 4) * (2 * D * B t₀ ^ 2 + 1) * (1 + t) ^ 2 := by
  have ht₀ : 1 ≤ t₀ := hR.1
  have ht : 0 < t := by linarith
  have hhJ : 0 < levelLen t J := by linarith
  obtain ⟨c1, c2⟩ := walks_card (z := z) (B := B) hhJ (by positivity) (by positivity : (0 : ℝ) ≤ D * B t ^ 2)
  have hW := width_ratio hR le_rfl htt₀
  have hW0 : 0 ≤ B t₀ ^ 2 := sq_nonneg _
  have h1 : D * t / levelLen t J + 4 ≤ (D + 4) * (1 + t) := by
    have : D * t / levelLen t J ≤ D * t := div_le_self (by positivity) hJ
    nlinarith
  have h2 : 2 * (D * B t ^ 2) + 1 ≤ (2 * D * B t₀ ^ 2 + 1) * (1 + t) := by
    have h3 : t / t₀ ≤ t := div_le_self ht.le ht₀
    have h4 : B t ^ 2 ≤ t * B t₀ ^ 2 := hW.trans (mul_le_mul_of_nonneg_right h3 hW0)
    nlinarith
  have key : (D * t / levelLen t J + 4) * (2 * (D * B t ^ 2) + 1) ≤
      (D + 4) * (2 * D * B t₀ ^ 2 + 1) * (1 + t) ^ 2 := by
    have := mul_le_mul h1 h2 (by positivity) (by positivity)
    nlinarith
  exact ⟨c1.trans key, c2.trans key⟩

section Families

universe w

variable {Ω : Type w} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}

omit [IsProbabilityMeasure P] in
/-- A family of links: finitely many tuples (s, top, x, y), each within the range of the
one-pair estimate at parameter u' (`pair_route_cost` in the form `hpair`). Except with
probability ≤ |T| Cst e^{−u'}, every link has a route of cost ≤ K B(top−s) u'^k. -/
lemma tuples_fail {v K Cst ts D k u' : ℝ} {B : ℝ → ℝ}
    (hpair : ∀ (u t : ℝ) (top s : Time) (x y : ℤ), 1 ≤ u → u * ts ≤ t → t ≤ (top : ℝ) →
      (s : ℝ) + t = top → |(y : ℝ) - x| ≤ D * B t ^ 2 →
        P {ω | ¬ ∃ cs r, Route (N ω) (marks (M ω)) s x (Ioc s top) cs y r ∧
            v * t - r ≤ K * B t * u ^ k} ≤ ENNReal.ofReal (Cst * exp (-u)))
    (hu : 1 ≤ u') (T : Finset (Time × Time × ℤ × ℤ))
    (hT : ∀ τ ∈ T, τ.1 ≤ τ.2.1 ∧ u' * ts ≤ (τ.2.1 : ℝ) - τ.1 ∧
      |(τ.2.2.2 : ℝ) - τ.2.2.1| ≤ D * B ((τ.2.1 : ℝ) - τ.1) ^ 2) :
    P {ω | ∃ τ ∈ T, ¬ ∃ cs r, Route (N ω) (marks (M ω)) τ.1 τ.2.2.1 (Ioc τ.1 τ.2.1) cs
        τ.2.2.2 r ∧ v * ((τ.2.1 : ℝ) - τ.1) - r ≤ K * B ((τ.2.1 : ℝ) - τ.1) * u' ^ k} ≤
      T.card * ENNReal.ofReal (Cst * exp (-u')) := by
  have e : {ω | ∃ τ ∈ T, ¬ ∃ cs r, Route (N ω) (marks (M ω)) τ.1 τ.2.2.1 (Ioc τ.1 τ.2.1) cs
        τ.2.2.2 r ∧ v * ((τ.2.1 : ℝ) - τ.1) - r ≤ K * B ((τ.2.1 : ℝ) - τ.1) * u' ^ k} =
      ⋃ τ ∈ T, {ω | ¬ ∃ cs r, Route (N ω) (marks (M ω)) τ.1 τ.2.2.1 (Ioc τ.1 τ.2.1) cs
        τ.2.2.2 r ∧ v * ((τ.2.1 : ℝ) - τ.1) - r ≤ K * B ((τ.2.1 : ℝ) - τ.1) * u' ^ k} := by
    ext ω; simp
  rw [e]
  refine union_card P T _ _ fun τ hτ => ?_
  obtain ⟨h1, h2, h3⟩ := hT τ hτ
  have hs : (τ.1 : ℝ) ≤ τ.2.1 := by exact_mod_cast h1
  exact hpair u' _ τ.2.1 τ.1 τ.2.2.1 τ.2.2.2 hu h2 (by linarith [τ.1.coe_nonneg])
    (by ring) h3

/-- A family of end walks over windows (a, a + hh]: finitely many (a, x, y), each at
distance ≤ α hh / 2. Except with probability ≤ |E| e^{−α hh/8}, every walk has a route of
weight ≥ 0 (`last_fail`). -/
lemma walks_fail (h : MarkedClocks α P N M) {hh : Time} (hh0 : 0 < hh)
    (E : Finset (Time × ℤ × ℤ))
    (hE : ∀ τ ∈ E, |(τ.2.2 : ℝ) - τ.2.1| ≤ (fraction α * hh : ℝ≥0) / 2) :
    P {ω | ∃ τ ∈ E, ¬ ∃ cs q, Route (N ω) (marks (M ω)) τ.1 τ.2.1 (Ioc τ.1 (τ.1 + hh)) cs
        τ.2.2 q ∧ 0 ≤ q} ≤
      E.card * ENNReal.ofReal (exp (-((fraction α * hh : ℝ≥0) / 8))) := by
  have e : {ω | ∃ τ ∈ E, ¬ ∃ cs q, Route (N ω) (marks (M ω)) τ.1 τ.2.1 (Ioc τ.1 (τ.1 + hh)) cs
        τ.2.2 q ∧ 0 ≤ q} =
      ⋃ τ ∈ E, {ω | ¬ ∃ cs q, Route (N ω) (marks (M ω)) τ.1 τ.2.1 (Ioc τ.1 (τ.1 + hh)) cs
        τ.2.2 q ∧ 0 ≤ q} := by
    ext ω; simp
  rw [e]
  exact union_card P E _ _ fun τ hτ => last_fail h τ.1 hh0 τ.2.1 τ.2.2 (hE τ hτ)

/-- J2 step 7 (e), the L:tt-join clause of `Joins`: for every D ≥ 1 there are C and
k = max (1/(2a)) 1 such that, for 1 ≤ u and C u^k ≤ t, except with probability
≤ C e^{−u} every (s, r, x, y) with r ≤ D t, t/2 ≤ r − s ≤ 2t and x, y within D W_t of z is
joined at cost C B(t) u^k. -/
theorem tt_join (hα : 0 < (α : ℝ)) (h : MarkedClocks α P N M) {v : ℝ} {B : ℝ → ℝ}
    {t₀ a b R : ℝ} (hR : Ratios B t₀ a b R) (hd : Directions.{w} α v B) {D : ℝ} (hD : 1 ≤ D) :
    ∃ C k : ℝ, 0 < C ∧ 0 < k ∧
      ∀ (z u : ℝ) (t : Time), 1 ≤ u → C * u ^ k ≤ (t : ℝ) →
        P.real {ω | ¬ ∀ (s r : Time) (x y : ℤ), (r : ℝ) ≤ D * t →
          (t : ℝ) / 2 ≤ (r : ℝ) - s → (r : ℝ) - s ≤ 2 * t →
          |(x : ℝ) - z| ≤ D * B t ^ 2 → |(y : ℝ) - z| ≤ D * B t ^ 2 →
          Joined (N ω) (M ω) v s r x y (C * B t * u ^ k)} ≤ C * Real.exp (-u) := by
  classical
  obtain ⟨c, Cs, t₁, F, hc, hCs, hS⟩ := directions_selector hd
  have ht₀ : 1 ≤ t₀ := hR.1
  have ha : 0 < a := hR.2.1
  have hR1 : 1 ≤ R := hR.2.2.2.2.1
  have hBpos := hR.2.2.2.2.2.1
  have hB0 := hBpos t₀ le_rfl
  set D' := (2 * D + 1) * (8 / 3) + 2 / B t₀ ^ 2 with hD'_def
  have hD'1 : 1 ≤ D' := by
    have : 0 ≤ 2 / B t₀ ^ 2 := by positivity
    linarith
  obtain ⟨K, Cst, ts, hK, hCst, hts, hpair⟩ := pair_route_cost hα h hR hc hCs hS hD'1
  set k₀ := (2 * a)⁻¹ with hk₀
  have hk0 : 0 ≤ k₀ := by positivity
  obtain ⟨S, hS0, hsum⟩ := level_sum ha hk0
  have hα4 : 0 < (α : ℝ) / 4 := by positivity
  obtain ⟨H, hH, hwide⟩ := width_small hR hα4
  set C₂ := max (max (16 * ts) (2 * t₀)) (max (128 / (α : ℝ)) (max H 1)) with hC₂_def
  have c2a : 16 * ts ≤ C₂ := le_trans (le_max_left _ _) (le_max_left _ _)
  have c2b : 2 * t₀ ≤ C₂ := le_trans (le_max_right _ _) (le_max_left _ _)
  have c2c : 128 / (α : ℝ) ≤ C₂ := le_trans (le_max_left _ _) (le_max_right _ _)
  have c2d : H ≤ C₂ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have c2e : 1 ≤ C₂ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
  have hC₂0 : 0 < C₂ := by linarith
  obtain ⟨A, hA0, hAc⟩ := end_cost hR (v := v) hC₂0.le
  set A_D := 36 ^ 2 * 68 ^ 2 * 64 * D ^ 4 with hA_D
  set A_c := 36 ^ 2 * 68 ^ 2 * D ^ 4 with hA_c
  set Cw := (D + 4) * (2 * D * B t₀ ^ 2 + 1) with hCw
  set Cprob := 4 * A_D * Cst + A_c * Cst + 2 * (Cw * (4 * (257 * C₂) ^ 2)) with hCprob
  set Ccost := 2 * K * R * 12 ^ k₀ * S + 2 * K + A with hCcost
  set C := max (max Ccost Cprob) (max (32 * C₂) 1) with hC_def
  have hC1 : 1 ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
  have hCc : Ccost ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
  have hCp : Cprob ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
  have hC32 : 32 * C₂ ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
  refine ⟨C, max k₀ 1, by linarith, by positivity, ?_⟩
  intro z u t hu hCt
  have huk : u ≤ u ^ max k₀ 1 := by
    have := Real.rpow_le_rpow_of_exponent_le hu (le_max_right k₀ 1)
    rwa [Real.rpow_one] at this
  have ht32 : C₂ * u ≤ (t : ℝ) / 32 := by
    have : 32 * C₂ * u ≤ C * u ^ max k₀ 1 :=
      mul_le_mul hC32 huk (by linarith) (by linarith)
    linarith
  have ht : 0 < (t : ℝ) := by
    have := mul_pos hC₂0 (by linarith : (0 : ℝ) < u)
    linarith
  obtain ⟨J, hfit', hlast'⟩ := last_level (k₂ := 1) hC₂0 zero_le_one hu (by rwa [Real.rpow_one])
  have hfit : ∀ j ≤ J, C₂ * (u + j) ≤ levelLen t j := fun j hj => by
    simpa [Real.rpow_one] using hfit' j hj
  have hlast : levelLen t (J + 1) < C₂ * (u + J + 1) := by
    have := hlast'; rw [Real.rpow_one] at this; push_cast at this; linarith
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
  have hJge : C₂ ≤ levelLen t J := by
    have := hfit J le_rfl
    have : C₂ ≤ C₂ * (u + J) := le_mul_of_one_le_right hC₂0.le (by linarith)
    linarith
  have hJ1 : 1 ≤ levelLen t J := c2e.trans hJge
  have hreach : B (levelLen t J) ^ 2 + 1 ≤ (α : ℝ) / 4 * levelLen t J := hwide _ (c2d.trans hJge)
  have hsucc : levelLen t (J + 1) = levelLen t J / 8 := levelLen_succ t J
  have h8J : levelLen t J * 8 ^ J * 32 = t := by unfold levelLen; field_simp
  have h2J : (2 : ℝ) ^ J < t := by
    have h1 : (2 : ℝ) ^ J ≤ 8 ^ J := pow_le_pow_left₀ (by norm_num) (by norm_num) J
    have h2 : (8 : ℝ) ^ J < levelLen t J * 8 ^ J * 32 := by
      have : (1 : ℝ) ≤ 8 ^ J := one_le_pow₀ (by norm_num)
      have := mul_le_mul_of_nonneg_right hJ1 (by positivity : (0 : ℝ) ≤ 8 ^ J)
      linarith
    linarith
  have hhJ8 : levelLen t J ≤ 8 * C₂ * (u + J + 1) := by linarith
  have htmax : (t : ℝ) ≤ 256 * C₂ * 8 ^ J * (u + J + 1) := by
    have := mul_le_mul_of_nonneg_left hhJ8 (by positivity : (0 : ℝ) ≤ 32 * 8 ^ J)
    linarith
  have htt₀ : t₀ ≤ t := by
    have := hfit 0 (Nat.zero_le _)
    have : levelLen t 0 ≤ t := by simp only [levelLen]; norm_num; linarith
    have : C₂ ≤ C₂ * (u + ((0 : ℕ) : ℝ)) := le_mul_of_one_le_right hC₂0.le (by simpa using hu)
    linarith
  -- the families
  set ρ := D * B t ^ 2 with hρ
  let badL : Finset (Time × Time × ℤ × ℤ) → ℝ → Set Ω := fun T u' =>
    {ω | ∃ τ ∈ T, ¬ ∃ cs r, Route (N ω) (marks (M ω)) τ.1 τ.2.2.1 (Ioc τ.1 τ.2.1) cs
        τ.2.2.2 r ∧ v * ((τ.2.1 : ℝ) - τ.1) - r ≤ K * B ((τ.2.1 : ℝ) - τ.1) * u' ^ k₀}
  let badW : Finset (Time × ℤ × ℤ) → Set Ω := fun E =>
    {ω | ∃ τ ∈ E, ¬ ∃ cs q, Route (N ω) (marks (M ω)) τ.1 τ.2.1 (Ioc τ.1 (τ.1 + walkLen t J)) cs
        τ.2.2 q ∧ 0 ≤ q}
  set E0 := {ω | ¬ regular (N ω)} with hE0
  set Bad := E0 ∪ (⋃ j ∈ Finset.range J, badL (topLinks D t z ρ ts D' B u j) (12 * (u + j))) ∪
    (⋃ j ∈ Finset.range J, badL (botLinks D t z ρ ts D' B u j) (12 * (u + j))) ∪
    badL (centralLinks D t z ρ ts D' B u) u ∪ badW (topWalks D t z ρ B J) ∪
    badW (botWalks D t z ρ B J) with hBad
  -- off Bad, everything is joined
  have hsub : {ω | ¬ ∀ (s r : Time) (x y : ℤ), (r : ℝ) ≤ D * t →
      (t : ℝ) / 2 ≤ (r : ℝ) - s → (r : ℝ) - s ≤ 2 * t →
      |(x : ℝ) - z| ≤ D * B t ^ 2 → |(y : ℝ) - z| ≤ D * B t ^ 2 →
      Joined (N ω) (M ω) v s r x y (C * B t * u ^ max k₀ 1)} ⊆ Bad := by
    intro ω hω
    by_contra hnot
    apply hω
    have hreg : regular (N ω) := by
      by_contra hc; exact hnot (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hc)))))
    have gT : ∀ j ∈ Finset.range J, ∀ τ ∈ topLinks D t z ρ ts D' B u j,
        linkOK (N ω) (marks (M ω)) v K k₀ (12 * (u + j)) B τ := fun j hj τ hτ => by
      by_contra hc
      exact hnot (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨j, hj, τ, hτ, hc⟩))))))
    have gB : ∀ j ∈ Finset.range J, ∀ τ ∈ botLinks D t z ρ ts D' B u j,
        linkOK (N ω) (marks (M ω)) v K k₀ (12 * (u + j)) B τ := fun j hj τ hτ => by
      by_contra hc
      exact hnot (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨j, hj, τ, hτ, hc⟩)))))
    have gC : ∀ τ ∈ centralLinks D t z ρ ts D' B u,
        linkOK (N ω) (marks (M ω)) v K k₀ u B τ := fun τ hτ => by
      by_contra hc
      exact hnot (Or.inl (Or.inl (Or.inr ⟨τ, hτ, hc⟩)))
    have wT : ∀ τ ∈ topWalks D t z ρ B J, ∃ cs q, Route (N ω) (marks (M ω)) τ.1 τ.2.1
        (Ioc τ.1 (τ.1 + walkLen t J)) cs τ.2.2 q ∧ 0 ≤ q := fun τ hτ => by
      by_contra hc
      exact hnot (Or.inl (Or.inr ⟨τ, hτ, hc⟩))
    have wB : ∀ τ ∈ botWalks D t z ρ B J, ∃ cs q, Route (N ω) (marks (M ω)) τ.1 τ.2.1
        (Ioc τ.1 (τ.1 + walkLen t J)) cs τ.2.2 q ∧ 0 ≤ q := fun τ hτ => by
      by_contra hc
      exact hnot (Or.inr ⟨τ, hτ, hc⟩)
    intro s r x y hr h1 h2 hx hy
    have j := joined_of_good hR (K := K) (k := k₀) (m := M ω) hreg hD hts c2a c2b hu ht hfit le_rfl
      (fun j hj τ hτ => gT j (Finset.mem_range.mpr hj) τ hτ)
      (fun j hj τ hτ => gB j (Finset.mem_range.mpr hj) τ hτ) gC wT wB hr h1 h2 hx hy
    refine joined_mono j ?_
    have hA := hAc u t (levelLen t J) J hu htt₀ h2J hhJ8
    have hsum' := hsum t u
    refine (total_cost hR hK c2b hu ht hfit (hsum' · ht hu) hA h1 h2).trans ?_
    have hBt := (hBpos t htt₀).le
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCc hBt)
      (Real.rpow_nonneg (by linarith) _)
  -- the bounds
  have bE0 : P E0 = 0 := by
    have := regular_ae (P := P) (N := N) h.1
    rw [ae_iff] at this
    simpa [hE0] using this
  have bL : ∀ (T : Finset (Time × Time × ℤ × ℤ)) (u' : ℝ), 1 ≤ u' →
      (∀ τ ∈ T, linkCond ts D' B u' τ) → P (badL T u') ≤ T.card * ENNReal.ofReal (Cst * exp (-u')) :=
    fun T u' hu' hT => tuples_fail hpair hu' T hT
  have memL : ∀ {T' : Finset (Time × Time × ℤ × ℤ)} {u' : ℝ},
      ∀ τ ∈ T'.filter (linkCond ts D' B u'), linkCond ts D' B u' τ :=
    fun τ hτ => (Finset.mem_filter.mp hτ).2
  have cardL : ∀ j < J, ((topLinks D t z ρ ts D' B u j).card : ℝ) ≤ A_D * 8 ^ (4 * j) ∧
      ((botLinks D t z ρ ts D' B u j).card : ℝ) ≤ A_D * 8 ^ (4 * j) := fun j hj => by
    have hj1 : t₀ ≤ levelLen t (j + 1) := by
      have := hfit (j + 1) hj
      have : C₂ ≤ C₂ * (u + (j + 1 : ℕ)) :=
        le_mul_of_one_le_right hC₂0.le (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) j])
      linarith
    exact level_card hR hD ht j hj1
  have toReal_bound : ∀ (n : ℕ) (x y : ℝ), 0 ≤ x → (n : ℝ) ≤ y →
      (n : ℝ≥0∞) * ENNReal.ofReal x ≤ ENNReal.ofReal (y * x) := fun n x y hx hn => by
    rw [ENNReal.ofReal_mul (by linarith [Nat.cast_nonneg (α := ℝ) n]), ← ENNReal.ofReal_natCast]
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hn) (by simp)
  have levels : ∀ (T : ℕ → Finset (Time × Time × ℤ × ℤ)),
      (∀ j < J, ((T j).card : ℝ) ≤ A_D * 8 ^ (4 * j)) →
      (∀ j < J, ∀ τ ∈ T j, linkCond ts D' B (12 * (u + j)) τ) →
      P (⋃ j ∈ Finset.range J, badL (T j) (12 * (u + j))) ≤
        ENNReal.ofReal (2 * A_D * Cst * exp (-u)) := fun T hcard hcond => by
    refine (measure_biUnion_finset_le _ _).trans ?_
    calc ∑ j ∈ Finset.range J, P (badL (T j) (12 * (u + j)))
        ≤ ∑ j ∈ Finset.range J, ENNReal.ofReal (A_D * 8 ^ (4 * j) * (Cst * exp (-(12 * (u + j))))) := by
          apply Finset.sum_le_sum
          intro j hj
          have hj' := Finset.mem_range.mp hj
          refine (bL (T j) _ (by linarith [Nat.cast_nonneg (α := ℝ) j]) (hcond j hj')).trans ?_
          exact toReal_bound _ _ _ (by positivity) (hcard j hj')
      _ = ENNReal.ofReal (∑ j ∈ Finset.range J, A_D * 8 ^ (4 * j) * (Cst * exp (-(12 * (u + j))))) :=
          (ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity).symm
      _ ≤ ENNReal.ofReal (2 * A_D * Cst * exp (-u)) :=
          ENNReal.ofReal_le_ofReal (level_fail (by positivity) hCst (by linarith) J)
  have bT := levels (fun j => topLinks D t z ρ ts D' B u j) (fun j hj => (cardL j hj).1)
    (fun j _ τ hτ => memL τ hτ)
  have bB := levels (fun j => botLinks D t z ρ ts D' B u j) (fun j hj => (cardL j hj).2)
    (fun j _ τ hτ => memL τ hτ)
  have bC : P (badL (centralLinks D t z ρ ts D' B u) u) ≤ ENNReal.ofReal (A_c * Cst * exp (-u)) := by
    refine (bL _ u hu fun τ hτ => memL τ hτ).trans ?_
    have h0 : t₀ ≤ levelLen t 0 := by
      have := hfit 0 (Nat.zero_le _)
      have : C₂ ≤ C₂ * (u + ((0 : ℕ) : ℝ)) := le_mul_of_one_le_right hC₂0.le (by simpa using hu)
      linarith
    have := toReal_bound _ (Cst * exp (-u)) _ (by positivity) (central_card (z := z) (ts := ts)
      (D' := D') (u := u) hR hD ht h0)
    rwa [show A_c * (Cst * exp (-u)) = A_c * Cst * exp (-u) by ring] at this
  -- the walks
  have hwl : (walkLen t J : ℝ) = levelLen t J / 2 := Real.coe_toNNReal _ (by linarith)
  have hwl0 : 0 < walkLen t J := by
    rw [← NNReal.coe_pos, hwl]; linarith
  have hfrac : (((fraction α * walkLen t J : ℝ≥0)) : ℝ) = (α : ℝ) * (levelLen t J / 2) := by
    rw [NNReal.coe_mul, hwl]; rfl
  have hMJ := mesh_bounds B t J
  have hMpos : (0 : ℤ) < mesh B t J := by have := hMJ.1; omega
  have walkE : ∀ x : ℤ, |((gridSite (mesh B t J) x : ℤ) : ℝ) - x| ≤
      (((fraction α * walkLen t J : ℝ≥0)) : ℝ) / 2 := fun x => by
    obtain ⟨n1, n2⟩ := gridSite_near hMpos x
    have r1 : (0 : ℝ) ≤ x - gridSite (mesh B t J) x := by exact_mod_cast n1
    have r2 : (x : ℝ) - gridSite (mesh B t J) x < mesh B t J := by exact_mod_cast n2
    rw [hfrac, abs_sub_comm, abs_of_nonneg r1]
    linarith [hMJ.2]
  have walkE' : ∀ x : ℤ, |(x : ℝ) - ((gridSite (mesh B t J) x : ℤ) : ℝ)| ≤
      (((fraction α * walkLen t J : ℝ≥0)) : ℝ) / 2 := fun x => by
    rw [abs_sub_comm]; exact walkE x
  have hexp : ENNReal.ofReal (exp (-((((fraction α * walkLen t J : ℝ≥0)) : ℝ) / 8))) ≤
      ENNReal.ofReal (exp (-((α : ℝ) / 16 * C₂ * (u + J)))) := by
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    rw [hfrac]
    have := mul_le_mul_of_nonneg_left (hfit J le_rfl) (by positivity : (0 : ℝ) ≤ (α : ℝ) / 16)
    linarith
  obtain ⟨wc1, wc2⟩ := walk_count (z := z) hR hD htt₀ hJ1
  have hκ : 8 ≤ (α : ℝ) / 16 * C₂ := by
    have := (div_le_iff₀ hα).mp c2c
    linarith
  have hend := end_sum c2e (by linarith) ht.le htmax hκ
  have walkB : ∀ E : Finset (Time × ℤ × ℤ), ((E.card : ℝ) ≤ Cw * (1 + t) ^ 2) →
      (∀ τ ∈ E, |(τ.2.2 : ℝ) - τ.2.1| ≤ (((fraction α * walkLen t J : ℝ≥0)) : ℝ) / 2) →
      P (badW E) ≤ ENNReal.ofReal (Cw * (4 * (257 * C₂) ^ 2) * exp (-u)) := fun E hE hd => by
    refine (walks_fail h hwl0 E hd).trans ?_
    refine (mul_le_mul_of_nonneg_left hexp (by simp)).trans ?_
    refine (toReal_bound _ _ _ (by positivity) hE).trans (ENNReal.ofReal_le_ofReal ?_)
    have hCw0 : 0 ≤ Cw := by positivity
    calc Cw * (1 + t) ^ 2 * exp (-((α : ℝ) / 16 * C₂ * (u + J)))
        = Cw * ((1 + t) ^ 2 * exp (-((α : ℝ) / 16 * C₂ * (u + J)))) := by ring
      _ ≤ Cw * (4 * (257 * C₂) ^ 2 * exp (-u)) := mul_le_mul_of_nonneg_left hend hCw0
      _ = Cw * (4 * (257 * C₂) ^ 2) * exp (-u) := by ring
  have bWT := walkB (topWalks D t z ρ B J) (by simpa [hCw] using wc1) (fun τ hτ => by
    simp only [topWalks, Finset.mem_image] at hτ
    obtain ⟨p, -, rfl⟩ := hτ
    exact walkE p.2)
  have bWB := walkB (botWalks D t z ρ B J) (by simpa [hCw] using wc2) (fun τ hτ => by
    simp only [botWalks, Finset.mem_image] at hτ
    obtain ⟨p, -, rfl⟩ := hτ
    exact walkE' p.2)
  -- the sum
  have hPB : P Bad ≤ ENNReal.ofReal (Cprob * exp (-u)) := by
    have e : Cprob * exp (-u) = 2 * A_D * Cst * exp (-u) + 2 * A_D * Cst * exp (-u) +
        A_c * Cst * exp (-u) + Cw * (4 * (257 * C₂) ^ 2) * exp (-u) +
        Cw * (4 * (257 * C₂) ^ 2) * exp (-u) := by rw [hCprob]; ring
    rw [e, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity)]
    refine (measure_union_le _ _).trans (add_le_add ?_ bWB)
    refine (measure_union_le _ _).trans (add_le_add ?_ bWT)
    refine (measure_union_le _ _).trans (add_le_add ?_ bC)
    refine (measure_union_le _ _).trans (add_le_add ?_ bB)
    refine (measure_union_le _ _).trans ?_
    rw [bE0, zero_add]
    exact bT
  have hP := (measure_mono hsub).trans hPB
  calc P.real _ ≤ Cprob * exp (-u) :=
        ENNReal.toReal_le_of_le_ofReal (by positivity) hP
    _ ≤ C * exp (-u) := mul_le_mul_of_nonneg_right hCp (Real.exp_pos _).le

end Families

end TetrominoDeposition.Ring.Join
