/-
Le Chen. Joins, stage J2 step 7: ends and windows. Book, Chapter 16 (the connection `Joined`:
either layer at each end, Ioo ⊆ w ⊆ Icc).

A route over (s, r] is a `Box.segment` for every window w with Ioo s r ⊆ w ⊆ Icc s r
when no site rings at s or at r (`route_window` at the top, `route_empty` for the
launch at s); deterministic times carry no ring almost surely (`quiet_at`), and the
bound of `pair_route` moves to P by `clock_event`.
-/
module

public import TetrominoDeposition.Ring.Join.Routes
public import TetrominoDeposition.Ring.DyadicBox.Concatenate
public import TetrominoDeposition.Ring.DyadicBox.Stays

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace TetrominoDeposition.Ring.Join

open Graphical Cell

/-- J2 step 7, deterministic. With no ring at either end, a route over (s, r] from the
output x to the input y of weight q is a connection for every window between Ioo s r
and Icc s r, with the same weight and visited set. -/
lemma joined_of_route {n : Counts} {m : Cell.Bits} {v : ℝ} {s r : Time} {x y : ℤ} {K : ℝ}
    (hs : ∀ z, ¬ ring n z s) (hr : ∀ z, ¬ ring n z r)
    {cs : List ℤ} {q : ℤ} (h : Route n (marks m) s x (Ioc s r) cs y q)
    (hK : v * ((r : ℝ) - s) - q ≤ K) : Joined n m v s r x y K := by
  intro w hi ho
  have tl : Confined.traceLine n m s (Ioc s r) x y q (Lift.seen x (Lift.visits x cs)) :=
    ⟨cs, h, rfl⟩
  have tl' : Confined.traceLine n m s (w ∩ Ioi s) x y q (Lift.seen x (Lift.visits x cs)) := by
    refine (Confined.route_window ?_).mp tl
    intro t ht
    have htr : t ≠ r := fun e => hr x (e ▸ ht)
    constructor
    · intro hm
      exact ⟨hi ⟨hm.1, lt_of_le_of_ne hm.2 htr⟩, hm.1⟩
    · intro hm
      exact ⟨hm.2, (ho hm.1).2⟩
  have none : ∀ u ∈ w ∩ {s}, ¬ ring n y u := fun u hu => by
    rw [mem_singleton_iff.mp hu.2]; exact hs y
  refine ⟨q, Lift.seen x (Lift.visits x cs),
    ⟨y, q, 0, _, {y}, tl', (Confined.route_empty none).mpr ⟨rfl, rfl, rfl⟩, (add_zero q).symm,
      (union_eq_self_of_subset_right (singleton_subset_iff.mpr (Box.trace_terminal tl'))).symm⟩,
    hK⟩

/-- J2 step 7, deterministic, for real ends. A route over an inner interval
(a', b'] with a ≤ a' ≤ b' < b gives a connection over [a, b] for every window
Ioo a b ⊆ w ⊆ Icc a b at the same cost: stays above b' on w (`Box.stays`), stays on
(a, a'], and at a launch at a the prescribed layer allows a stay (`Box.stay_step`). -/
lemma joined_inner {n : Counts} {m : Cell.Bits} {v : ℝ} {a a' b' b : Time} {x y : ℤ} {K : ℝ}
    (hn : regular n) (haa : a ≤ a') (hab : a' ≤ b') (hbb : b' < b)
    {cs : List ℤ} {q : ℤ} (h : Route n (marks m) a' x (Ioc a' b') cs y q)
    (hK : v * ((b : ℝ) - a) - q ≤ K) : Joined n m v a b x y K := by
  intro w hi ho
  obtain ⟨p₁, hp₁, top⟩ := Box.stays (w := w ∩ Ioi b') (a := b') (b := b) hn m x
    (fun z hz => ⟨hz.2, (ho hz.1).2⟩)
  have mid := Box.trace_join hab (show w ∩ Ioi b' ⊆ Ioi b' from fun z hz => hz.2) top
    (⟨cs, h, rfl⟩ : Confined.traceLine n m a' (Ioc a' b') x y q _)
  obtain ⟨p₂, hp₂, bot⟩ := Box.stays (w := Ioc a a') (a := a) (b := a') hn m y subset_rfl
  have full := Box.trace_join haa (fun z hz => by
    rcases hz with hz | hz
    · exact hz.1
    · exact hab.trans_lt hz.2) mid bot
  have hset : Ioc a a' ∪ (Ioc a' b' ∪ (w ∩ Ioi b')) = w ∩ Ioi a := by
    ext z
    simp only [mem_union, mem_Ioc, mem_inter_iff, mem_Ioi]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨hw, h1⟩)
      · exact ⟨hi ⟨h1, (h2.trans hab).trans_lt hbb⟩, h1⟩
      · exact ⟨hi ⟨haa.trans_lt h1, h2.trans_lt hbb⟩, haa.trans_lt h1⟩
      · exact ⟨hw, (haa.trans hab).trans_lt h1⟩
    · rintro ⟨hw, hz⟩
      by_cases h1 : z ≤ a'
      · exact Or.inl ⟨hz, h1⟩
      · by_cases h2 : z ≤ b'
        · exact Or.inr (Or.inl ⟨lt_of_not_ge h1, h2⟩)
        · exact Or.inr (Or.inr ⟨hw, lt_of_not_ge h2⟩)
  rw [hset] at full
  have launch : ∃ p₃ : ℤ, 0 ≤ p₃ ∧ Confined.traceLine n m a (w ∩ {a}) y y p₃ {y} := by
    by_cases hl : a ∈ w ∧ ring n y a
    · have hL := Box.last_at m (show a ∈ w ∩ {a} from ⟨hl.1, rfl⟩)
        (fun z hz => (mem_singleton_iff.mp hz.2).le) hl.2
      have e : Confined.traceLine n m a (Ioo a a) y y 0 {y} :=
        (Confined.route_empty fun t (ht : t ∈ Ioo a a) => absurd (ht.1.trans ht.2) (lt_irrefl a)).mpr
          ⟨rfl, rfl, rfl⟩
      have hs := Box.stay_step hn hL e
      rw [zero_add] at hs
      exact ⟨1, by norm_num, hs⟩
    · refine ⟨0, le_rfl, (Confined.route_empty ?_).mpr ⟨rfl, rfl, rfl⟩⟩
      rintro t ⟨htw, hta⟩ hr
      obtain rfl := mem_singleton_iff.mp hta
      exact hl ⟨htw, hr⟩
  obtain ⟨p₃, hp₃, lau⟩ := launch
  refine ⟨_, _, ⟨y, _, p₃, _, {y}, full, lau, rfl, rfl⟩, ?_⟩
  have h1 : (0 : ℝ) ≤ p₁ := by exact_mod_cast hp₁
  have h2 : (0 : ℝ) ≤ p₂ := by exact_mod_cast hp₂
  have h3 : (0 : ℝ) ≤ p₃ := by exact_mod_cast hp₃
  push_cast
  linarith

/-- The lower power ratio of `Ratios` at t₀: B(t) ≥ (B(t₀) / R)(t/t₀)^a for t ≥ t₀. -/
lemma ratio_low {B : ℝ → ℝ} {t₀ a b R : ℝ} (hR : Ratios B t₀ a b R) {t : ℝ} (ht : t₀ ≤ t) :
    B t₀ / R * (t / t₀) ^ a ≤ B t := by
  obtain ⟨-, -, -, -, hR1, hB, -, hrat⟩ := hR
  have h1 := (hrat t₀ t le_rfl ht).1
  have hb := hB t₀ le_rfl
  have hRp : 0 < R := by linarith
  rw [div_le_div_iff₀ hRp hb] at h1
  rw [div_mul_eq_mul_div, div_le_iff₀ hRp, mul_comm (B t₀)]
  exact h1

/-- Logarithm against a power: if 2^J < t then (1 + J)^k ≤ (1 + 2k/a)^k t^a. -/
lemma count_pow {a k t : ℝ} (ha : 0 < a) (hk : 0 < k) (ht : 1 ≤ t) {J : ℕ}
    (hJ : (2 : ℝ) ^ J < t) : (1 + J : ℝ) ^ k ≤ (1 + 2 * k / a) ^ k * t ^ a := by
  have hε : 0 < a / k := div_pos ha hk
  have ht0 : 0 < t := by linarith
  have hJlog : (J : ℝ) * Real.log 2 < Real.log t := by
    rw [← Real.log_pow]
    exact Real.log_lt_log (by positivity) hJ
  have hl2 := Real.log_two_gt_d9
  have hJ2 : (J : ℝ) ≤ 2 * Real.log t := by
    nlinarith [mul_le_mul_of_nonneg_left hl2.le (Nat.cast_nonneg (α := ℝ) J)]
  have hlog := Real.log_le_rpow_div ht0.le hε
  have hte : 1 ≤ t ^ (a / k) := Real.one_le_rpow ht hε.le
  have e : t ^ (a / k) / (a / k) = k / a * t ^ (a / k) := by
    field_simp
  rw [e] at hlog
  have hka : 0 < k / a := div_pos hk ha
  have h1 : (1 + J : ℝ) ≤ (1 + 2 * k / a) * t ^ (a / k) := by
    have : 2 * k / a = 2 * (k / a) := by ring
    rw [this]
    nlinarith [mul_le_mul_of_nonneg_left hte hka.le]
  have hc0 : 0 ≤ 1 + 2 * k / a := by
    have : 2 * k / a = 2 * (k / a) := by ring
    rw [this]; linarith
  calc (1 + J : ℝ) ^ k ≤ ((1 + 2 * k / a) * t ^ (a / k)) ^ k :=
        Real.rpow_le_rpow (by positivity) h1 hk.le
    _ = (1 + 2 * k / a) ^ k * t ^ a := by
        rw [Real.mul_rpow hc0 (Real.rpow_nonneg ht0.le _), ← Real.rpow_mul ht0.le,
          div_mul_cancel₀ a hk.ne']

/-- J2 step 7, the last-stage cost. If h_J < 2 m_J ts (`last_stage`) then
h_J ≤ A B(t) u^{1/(2a)}: for 2^J ≥ t, h_J ≤ 1 ≤ B(t) / β; otherwise J < log₂ t, so
m_J ≤ 2 C₁ u^k (1 + J)^k ≤ 2 C₁ u^k E t^a (`count_pow`) and t^a ≤ t₀^a B(t) / β
(`ratio_low`), with β = B(t₀) / R. -/
lemma cost_absorb {B : ℝ → ℝ} {t₀ a b R : ℝ} (hR : Ratios B t₀ a b R) {C₁ ts : ℝ}
    (hC₁ : 1 ≤ C₁) (hts : 0 < ts) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (u t : ℝ) (J : ℕ), 1 ≤ u → t₀ ≤ t →
      stageLen t J < 2 * stageCount C₁ (2 * a)⁻¹ u J * ts →
      stageLen t J ≤ A * B t * u ^ (2 * a)⁻¹ := by
  have ht₀ : 1 ≤ t₀ := hR.1
  have ha : 0 < a := hR.2.1
  have hR1 : 1 ≤ R := hR.2.2.2.2.1
  have hB := hR.2.2.2.2.2.1
  set k := (2 * a)⁻¹ with hk_def
  have hk : 0 < k := inv_pos.mpr (by linarith)
  set β := B t₀ / R with hβ_def
  have hβ : 0 < β := div_pos (hB t₀ le_rfl) (by linarith)
  set E := (1 + 2 * k / a) ^ k with hE_def
  have hc0 : 0 ≤ 1 + 2 * k / a := by
    have : 2 * k / a = 2 * (k / a) := by ring
    rw [this]; linarith [div_pos hk ha]
  have hE : 0 ≤ E := Real.rpow_nonneg hc0 _
  have ht₀a : 0 < t₀ ^ a := Real.rpow_pos_of_pos (by linarith) a
  refine ⟨max (1 / β) (4 * ts * C₁ * E * t₀ ^ a / β), le_max_of_le_left (by positivity), ?_⟩
  intro u t J hu ht hJ
  have ht0 : 0 < t := by linarith
  have hBt := ratio_low hR ht
  have hB0 : 0 < B t := hB t ht
  have huk : 1 ≤ u ^ k := Real.one_le_rpow hu hk.le
  have huk0 : 0 ≤ u ^ k := by linarith
  have hB1 : β ≤ B t := by
    have : 1 ≤ (t / t₀) ^ a := Real.one_le_rpow ((one_le_div (by linarith)).mpr ht) ha.le
    nlinarith
  have hT : t ^ a * β ≤ t₀ ^ a * B t := by
    have h := hBt
    rw [Real.div_rpow ht0.le (by linarith), mul_div_assoc', div_le_iff₀ ht₀a] at h
    linarith
  by_cases h2 : t ≤ (2 : ℝ) ^ J
  · have hs : stageLen t J ≤ 1 := by
      unfold stageLen; rw [div_le_one (by positivity)]; exact h2
    have h1 : 1 ≤ 1 / β * B t := by
      rw [one_div, inv_mul_eq_div, one_le_div hβ]; exact hB1
    calc stageLen t J ≤ 1 := hs
      _ ≤ 1 / β * B t * u ^ k := one_le_mul_of_one_le_of_one_le h1 huk
      _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hB0.le) huk0
  · rw [not_le] at h2
    have hc := count_pow ha hk (by linarith) h2
    have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
    have huJ : 1 ≤ u + J := by linarith
    have h0 : 0 ≤ C₁ * (u + J) ^ k := mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith) _)
    have hc1 := Nat.ceil_lt_add_one h0
    have hge : 1 ≤ (u + J) ^ k := Real.one_le_rpow huJ hk.le
    have hle : (u + J) ^ k ≤ u ^ k * (1 + J) ^ k := by
      rw [← Real.mul_rpow (by linarith) (by positivity)]
      exact Real.rpow_le_rpow (by linarith) (by nlinarith) hk.le
    have hle2 : u ^ k * (1 + J) ^ k ≤ u ^ k * (E * t ^ a) := mul_le_mul_of_nonneg_left hc huk0
    have hm : (stageCount C₁ k u J : ℝ) ≤ 2 * C₁ * (u ^ k * (E * t ^ a)) := by
      unfold stageCount
      have := mul_le_mul_of_nonneg_left (hle.trans hle2) (show (0 : ℝ) ≤ C₁ by linarith)
      have := one_le_mul_of_one_le_of_one_le hC₁ hge
      linarith
    have hs : stageLen t J < 2 * ts * (2 * C₁ * (u ^ k * (E * t ^ a))) := by
      calc stageLen t J < 2 * stageCount C₁ k u J * ts := hJ
        _ ≤ 2 * (2 * C₁ * (u ^ k * (E * t ^ a))) * ts :=
            mul_le_mul_of_nonneg_right (by linarith) hts.le
        _ = _ := by ring
    have hX : 0 ≤ 4 * ts * C₁ * E * u ^ k := by
      have : 0 ≤ ts * C₁ := mul_nonneg hts.le (by linarith)
      positivity
    have hY := mul_le_mul_of_nonneg_left hT hX
    have hfin : 2 * ts * (2 * C₁ * (u ^ k * (E * t ^ a))) ≤
        4 * ts * C₁ * E * t₀ ^ a / β * B t * u ^ k := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hβ]
      nlinarith [hY]
    calc stageLen t J ≤ 4 * ts * C₁ * E * t₀ ^ a / β * B t * u ^ k := (hs.trans_le hfin).le
      _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hB0.le) huk0

section Probability

universe w

variable {Ω : Type w} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}

/-- J2 steps 4–7 for one pair, on P. Except with P-probability ≤ (Cst + 16) e^{−u},
`Joined` holds over [s, top] from x to y at cost K₂ B(t) u^{1/(2a)} + v h_J
(h_J < 2 m_J ts): `pair_route`, both ends quiet a.s. (`quiet_at`), `joined_of_route`,
and `clock_event` (the event depends on the clocks only). -/
lemma pair_joined (hα : 0 < (α : ℝ)) (h : MarkedClocks α P N M)
    {v : ℝ} {B : ℝ → ℝ} {t₀ a b R : ℝ} (hR : Ratios B t₀ a b R) {c C t₁ : ℝ}
    {F : Time → Bool → Catalogue × ℝ → ℤ × ℤ} (hc : 0 < c) (hC : 0 < C)
    (hS : Selector.{w} α v B c C t₁ F) {D : ℝ} (hD : 1 ≤ D) :
    ∃ C₁ K₂ Cst ts : ℝ, 1 ≤ C₁ ∧ 0 ≤ K₂ ∧ 0 ≤ Cst ∧ 0 < ts ∧
      ∀ (u t : ℝ) (top s : Time) (x y : ℤ), 1 ≤ u → u * ts ≤ t → t ≤ (top : ℝ) →
        (s : ℝ) + t = top → |(y : ℝ) - x| ≤ D * B t ^ 2 →
        ∃ J : ℕ, stageLen t J < 2 * stageCount C₁ (2 * a)⁻¹ u J * ts ∧
          P {ω | ¬ Joined (N ω) (M ω) v s top x y
              (K₂ * B t * u ^ (2 * a)⁻¹ + v * stageLen t J)} ≤
            ENNReal.ofReal ((Cst + 16) * exp (-u)) := by
  obtain ⟨C₁, K₂, Cst, ts, hC₁, hK₂, hCst, hts, hpair⟩ := pair_route hα h hR hc hC hS hD
  refine ⟨C₁, K₂, Cst, ts, hC₁, hK₂, hCst, hts, ?_⟩
  intro u t top s x y hu ht htop hs hxy
  obtain ⟨J, hJ, hP⟩ := hpair u t top s x y hu ht htop hs hxy
  refine ⟨J, hJ, ?_⟩
  set K := K₂ * B t * u ^ (2 * a)⁻¹ + v * stageLen t J
  calc P {ω | ¬ Joined (N ω) (M ω) v s top x y K}
      ≤ P {ω | ¬ ∃ cs r, Route (N ω) (marks (M ω)) s x (Ioc s top) cs y r ∧ v * t - r ≤ K} := by
        refine measure_mono_ae ?_
        filter_upwards [ae_all_iff.mpr fun z => quiet_at h.1 z s,
          ae_all_iff.mpr fun z => quiet_at h.1 z top] with ω h1 h2 hbad hgood
        obtain ⟨cs, r, hr, hK⟩ := hgood
        exact hbad (joined_of_route h1 h2 hr (by
          rw [show (top : ℝ) - s = t by linarith]; exact hK))
    _ = (P.prod coins) (Prod.fst ⁻¹'
          {ω | ¬ ∃ cs r, Route (N ω) (marks (M ω)) s x (Ioc s top) cs y r ∧ v * t - r ≤ K}) :=
        (clock_event P _).symm
    _ ≤ _ := hP

/-- J2 steps 4–7 for one pair, on P, at cost C B(t) u^{1/(2a)}: `pair_joined` with the
last-stage cost v h_J absorbed by `cost_absorb` (ts raised to at least t₀). -/
lemma pair_joined_cost (hα : 0 < (α : ℝ)) (h : MarkedClocks α P N M)
    {v : ℝ} {B : ℝ → ℝ} {t₀ a b R : ℝ} (hR : Ratios B t₀ a b R) {c C t₁ : ℝ}
    {F : Time → Bool → Catalogue × ℝ → ℤ × ℤ} (hc : 0 < c) (hC : 0 < C)
    (hS : Selector.{w} α v B c C t₁ F) {D : ℝ} (hD : 1 ≤ D) :
    ∃ K Cst ts : ℝ, 0 ≤ K ∧ 0 ≤ Cst ∧ 0 < ts ∧
      ∀ (u t : ℝ) (top s : Time) (x y : ℤ), 1 ≤ u → u * ts ≤ t → t ≤ (top : ℝ) →
        (s : ℝ) + t = top → |(y : ℝ) - x| ≤ D * B t ^ 2 →
          P {ω | ¬ Joined (N ω) (M ω) v s top x y (K * B t * u ^ (2 * a)⁻¹)} ≤
            ENNReal.ofReal (Cst * exp (-u)) := by
  obtain ⟨C₁, K₂, Cst, ts, hC₁, hK₂, hCst, hts, hj⟩ := pair_joined hα h hR hc hC hS hD
  obtain ⟨A, hA, habs⟩ := cost_absorb hR hC₁ hts
  have ht₀ : 1 ≤ t₀ := hR.1
  refine ⟨K₂ + max v 0 * A, Cst + 16, max ts t₀, by positivity, by linarith,
    lt_max_of_lt_left hts, ?_⟩
  intro u t top s x y hu ht htop hs hxy
  have hts' : u * ts ≤ t :=
    le_trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)) ht
  have ht₀t : t₀ ≤ t := by
    have : max ts t₀ ≤ u * max ts t₀ := le_mul_of_one_le_left (by positivity) hu
    linarith [le_max_right ts t₀]
  obtain ⟨J, hJ3, hP⟩ := hj u t top s x y hu hts' htop hs hxy
  refine le_trans (measure_mono ?_) hP
  intro ω hω hJ
  apply hω
  intro w hi ho
  obtain ⟨q, V, hseg, hq⟩ := hJ w hi ho
  refine ⟨q, V, hseg, hq.trans ?_⟩
  have hl0 : 0 ≤ stageLen t J := by
    unfold stageLen; exact div_nonneg (by linarith) (by positivity)
  have h1 := habs u t J hu ht₀t hJ3
  have h2 : v * stageLen t J ≤ max v 0 * stageLen t J :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hl0
  have h3 : max v 0 * stageLen t J ≤ max v 0 * (A * B t * u ^ (2 * a)⁻¹) :=
    mul_le_mul_of_nonneg_left h1 (le_max_right _ _)
  nlinarith [h2, h3]

/-- J2 steps 4–7 for one pair, on P, in route form at cost K B(t) u^{1/(2a)}: the links of
the chain for L:tt-join. `pair_route` with `cost_absorb`, moved to P by `clock_event`. -/
lemma pair_route_cost (hα : 0 < (α : ℝ)) (h : MarkedClocks α P N M)
    {v : ℝ} {B : ℝ → ℝ} {t₀ a b R : ℝ} (hR : Ratios B t₀ a b R) {c C t₁ : ℝ}
    {F : Time → Bool → Catalogue × ℝ → ℤ × ℤ} (hc : 0 < c) (hC : 0 < C)
    (hS : Selector.{w} α v B c C t₁ F) {D : ℝ} (hD : 1 ≤ D) :
    ∃ K Cst ts : ℝ, 0 ≤ K ∧ 0 ≤ Cst ∧ 0 < ts ∧
      ∀ (u t : ℝ) (top s : Time) (x y : ℤ), 1 ≤ u → u * ts ≤ t → t ≤ (top : ℝ) →
        (s : ℝ) + t = top → |(y : ℝ) - x| ≤ D * B t ^ 2 →
          P {ω | ¬ ∃ cs r, Route (N ω) (marks (M ω)) s x (Ioc s top) cs y r ∧
              v * t - r ≤ K * B t * u ^ (2 * a)⁻¹} ≤ ENNReal.ofReal (Cst * exp (-u)) := by
  obtain ⟨C₁, K₂, Cst, ts, hC₁, hK₂, hCst, hts, hpair⟩ := pair_route hα h hR hc hC hS hD
  obtain ⟨A, hA, habs⟩ := cost_absorb hR hC₁ hts
  have ht₀ : 1 ≤ t₀ := hR.1
  refine ⟨K₂ + max v 0 * A, Cst + 16, max ts t₀, by positivity, by linarith,
    lt_max_of_lt_left hts, ?_⟩
  intro u t top s x y hu ht htop hs hxy
  have hts' : u * ts ≤ t :=
    le_trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)) ht
  have ht₀t : t₀ ≤ t := by
    have : max ts t₀ ≤ u * max ts t₀ := le_mul_of_one_le_left (by positivity) hu
    linarith [le_max_right ts t₀]
  obtain ⟨J, hJ3, hP⟩ := hpair u t top s x y hu hts' htop hs hxy
  refine (clock_event P _).symm.le.trans (le_trans (measure_mono ?_) hP)
  intro q hq hr
  apply hq
  obtain ⟨cs, r, hRt, hK⟩ := hr
  refine ⟨cs, r, hRt, hK.trans ?_⟩
  have hl0 : 0 ≤ stageLen t J := by
    unfold stageLen; exact div_nonneg (by linarith) (by positivity)
  have h1 := habs u t J hu ht₀t hJ3
  have h2 : v * stageLen t J ≤ max v 0 * stageLen t J :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hl0
  have h3 : max v 0 * stageLen t J ≤ max v 0 * (A * B t * u ^ (2 * a)⁻¹) :=
    mul_le_mul_of_nonneg_left h1 (le_max_right _ _)
  nlinarith [h2, h3]

end Probability

end TetrominoDeposition.Ring.Join
