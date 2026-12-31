/-
Le Chen. Joins, stage J5: L:tt-long-join. Book, Chapter 16.

The middle part: one stage of m steps of length l of the Selector walk following a moving
target y (E:tt-follow, `stage_fail` and `cost_stage` with k₀ = 0), carrying a route along
the walk (`walk_routes_ae`), moved to P by `clock_event`.

The assembly (`tt_long_join`): for M' ≥ 16 reserve h = √M' r at both ends; the ends are
`tt_route_at` at the base times s and s + M' r − h with t = h, tail parameter u = M'^{1/(2k)}
and D_e = D + 1/B(t₀)²; the middle is `follow_route` with m = ⌈K M'⌉ steps of length
l = (M' r − 2h)/m along the linear target from ⌊z₂⌋ to z₁, ρ = B(h)²; the gaps are stays
(`route_stay`) and the pieces glue in `long_glue`. For M' < 16 the bound is trivial.
-/
module

public import TetrominoDeposition.Ring.Join.Full
public import TetrominoDeposition.Ring.Join.Based

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace TetrominoDeposition.Ring.Join

open Graphical Cell

universe w

variable {Ω : Type w} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}

/-- The step parameter of E:tt-follow from the selector constants c, C. -/
def followLam (c C : ℝ) : ℝ := min (c / 2) (c * c ^ 2 / (64 * (exp (c ^ 2 / 2) * C)))

/-- The constant of the distance bound of one stage, (1 + K(1 − ρ)⁻¹). -/
def followK (c C : ℝ) : ℝ≥0∞ :=
  1 + ENNReal.ofReal (exp (c ^ 2 / 2) * C) * (1 - ENNReal.ofReal (1 - c * followLam c C / 4))⁻¹

/-- J5, the middle part. The Selector walk of m steps of length l from x₀ at time `top`
down to `stepEnd top (fun _ => l) m`, following the target y (moving ≤ c W_l/2 per step,
starting within c m W_l/4), carries a route from x₀ to a site w with |y m − w| < ρ, of
weight ≥ m l v − T, except with probability ≤ followK e^{−λρ/W_l} + C^m e^{−(c/B(l))T}. -/
lemma follow_route (h : MarkedClocks α P N M) {v : ℝ} {B : ℝ → ℝ} {c C t₁ : ℝ}
    {F : Time → Bool → Catalogue × ℝ → ℤ × ℤ} (hS : Selector.{w} α v B c C t₁ F)
    (hc : 0 < c) (hC : 0 < C) {l top : Time} (hl : t₁ ≤ (l : ℝ)) (hB : 0 < B l) {m : ℕ}
    (hfit : (m : ℝ) * l ≤ top) (y : ℕ → ℝ) (x₀ : ℤ)
    (hy : ∀ i < m, |y (i + 1) - y i| ≤ c * B l ^ 2 / 2)
    (hx : |y 0 - x₀| / B l ^ 2 ≤ c * m / 4) (ρ T : ℝ) :
    P {ω | ¬ ∃ (w : ℤ) (cs : List ℤ) (r : ℤ), Route (N ω) (marks (M ω))
        (stepEnd top (fun _ => l) m) x₀ (Ioc (stepEnd top (fun _ => l) m) top) cs w r ∧
        |y m - w| < ρ ∧ (m : ℝ) * ((l : ℝ) * v) - T ≤ r} ≤
      followK c C * ENNReal.ofReal (exp (-(followLam c C * (ρ / B l ^ 2)))) +
        ENNReal.ofReal C ^ m * ENNReal.ofReal (exp (-(c / B l * T))) := by
  obtain ⟨hM, hUm, hUi, hUl, hXU⟩ := coin_space (P := P) h
  set lam := followLam c C with hlam
  have hl0 : 0 < lam := lt_min (by linarith) (by positivity)
  have hlk : lam ≤ c / 2 := min_le_left _ _
  have hlc : lam ≤ c * c ^ 2 / (64 * (exp (c ^ 2 / 2) * C)) := min_le_right _ _
  set Fs : ℕ → Bool → Catalogue × ℝ → ℤ × ℤ := fun _ => F l with hFs
  set ls : ℕ → Time := fun _ => l with hls
  set Ls : ℕ → ℝ := fun _ => (l : ℝ) * v with hLs
  obtain ⟨hFm, hFc, -⟩ := hS l hl
  have hsum : ∀ k, ((∑ i ∈ Finset.range k, ls i : Time) : ℝ) = k * l := fun k => by
    simp [hls, Finset.sum_const, Finset.card_range]
  have hfitS : ∑ i ∈ Finset.range m, ls i ≤ top := by
    rw [← NNReal.coe_le_coe, hsum]; exact hfit
  have tile : ∀ i < m, ∀ j < 0 + i, cut top ls (0 + i) + ls (0 + i) ≤ cut top ls j := by
    intro i hi j hj
    refine cut_tile ?_ j (by simpa using hj)
    rw [← NNReal.coe_le_coe, hsum]
    have : ((0 + i + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast (show 0 + i + 1 ≤ m by omega)
    nlinarith [l.coe_nonneg]
  have mom := fun k τ => selector_moments h hS hl hB hc.le k τ
  have Sf := stage_fail (x₀ := x₀) (Ls := Ls) (y := y) hM (Fs := Fs) (fun _ τ => hFm τ)
    (g := cut top ls) (ls := ls) (fun _ => hFc) hUm hUi hXU (k₀ := 0) (m := m) tile
    (pow_pos hB 2) hc (fun i _ τ => (mom (0 + i) τ).1) (fun i hi => by simpa using hy i hi)
    hl0 hlk hlc hx ρ
  have Sc := cost_stage (y := y) (x₀ := x₀) (Ls := Ls) hM (Fs := Fs) (fun _ τ => hFm τ)
    (g := cut top ls) (ls := ls) (fun _ => hFc) hUm hUi hXU (k₀ := 0) (m := m) tile
    (div_pos hc hB) (fun i _ τ => (mom (0 + i) τ).2) T
  have Rts := walk_routes_ae h hS (Fs := Fs) (y := y) (x₀ := x₀) (Ls := Ls) (top := top)
    (ls := ls) m hfitS (fun _ _ => rfl) (fun _ _ => hl)
  set X := fun q : Ω × (ℕ → ℝ) => walkG Fs y x₀ Ls (cut top ls) m
    (record (fun q : Ω × (ℕ → ℝ) => N q.1) (fun q => M q.1) q, fun i => q.2 i) with hX
  have hX0 : ∀ q : Ω × (ℕ → ℝ), walkG Fs y x₀ Ls (cut top ls) 0
      (record (fun q : Ω × (ℕ → ℝ) => N q.1) (fun q => M q.1) q, fun i => q.2 i) = (x₀, 0) :=
    fun _ => rfl
  have hLsum : ∑ i ∈ Finset.range m, Ls i = (m : ℝ) * ((l : ℝ) * v) := by
    simp [hLs, Finset.sum_const, Finset.card_range]
  rw [← clock_event P]
  have hsub : Prod.fst ⁻¹' {ω | ¬ ∃ (w : ℤ) (cs : List ℤ) (r : ℤ), Route (N ω) (marks (M ω))
        (stepEnd top (fun _ => l) m) x₀ (Ioc (stepEnd top (fun _ => l) m) top) cs w r ∧
        |y m - w| < ρ ∧ (m : ℝ) * ((l : ℝ) * v) - T ≤ r} ⊆
      {q | |y 0 - ((walkG Fs y x₀ Ls (cut top ls) 0
          (record (fun q : Ω × (ℕ → ℝ) => N q.1) (fun q => M q.1) q, fun i => q.2 i)).1 : ℝ)| ≤
            |y 0 - x₀| ∧ ρ ≤ |y (0 + m) - ((X q).1 : ℝ)|} ∪
        {q | T ≤ (walkG Fs y x₀ Ls (cut top ls) (0 + m)
          (record (fun q : Ω × (ℕ → ℝ) => N q.1) (fun q => M q.1) q, fun i => q.2 i)).2 -
          (walkG Fs y x₀ Ls (cut top ls) 0
          (record (fun q : Ω × (ℕ → ℝ) => N q.1) (fun q => M q.1) q, fun i => q.2 i)).2} ∪
        {q | ¬ ∃ cs r, Route (N q.1) (marks (M q.1)) (stepEnd top ls m) x₀
          (Ioc (stepEnd top ls m) top) cs (X q).1 r ∧ (∑ i ∈ Finset.range m, Ls i) - (X q).2 ≤ r} := by
    intro q hq
    by_contra hn
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_and, not_le, not_not, hX0,
      zero_add] at hn
    obtain ⟨⟨h1, h2⟩, h3⟩ := hn
    obtain ⟨cs, r, hr, hrr⟩ := h3
    apply hq
    refine ⟨(X q).1, cs, r, hr, h1 le_rfl, ?_⟩
    rw [hLsum] at hrr
    simp only [sub_zero] at h2
    linarith
  refine (measure_mono hsub).trans ?_
  refine (measure_union_le _ _).trans ?_
  have hnull : (P.prod coins) {q | ¬ ∃ cs r, Route (N q.1) (marks (M q.1)) (stepEnd top ls m) x₀
      (Ioc (stepEnd top ls m) top) cs (X q).1 r ∧ (∑ i ∈ Finset.range m, Ls i) - (X q).2 ≤ r} = 0 :=
    ae_iff.mp Rts
  rw [hnull, add_zero]
  refine (measure_union_le _ _).trans (add_le_add ?_ ?_)
  · simpa [followK, hlam] using Sf
  · simpa using Sc

/-- A stay as a route: on regular clocks the column x has a route from x to x over (a, b]
of weight ≥ 0 (`Box.stays`). -/
lemma route_stay {n : Counts} (hn : regular n) (m : Bits) (x : ℤ) (a b : Time) :
    ∃ cs p, Route n (marks m) a x (Ioc a b) cs x p ∧ 0 ≤ p := by
  obtain ⟨p, hp, cs, hr, -⟩ := Box.stays (w := Ioc a b) (a := a) (b := b) hn m x subset_rfl
  exact ⟨cs, p, hr, hp⟩

/-- J5, the deterministic assembly: an end piece over [s, s_h] (route form, from w down to y),
a middle route over (s_h, e_h] from x₀ down to w, and an end piece over [e_h, e] (route form,
from x down to x₀) join x at e to y at s at cost K₁ + T + K₃; the gaps are stays. -/
lemma long_glue {n : Counts} {m : Bits} {v K₁ K₃ T : ℝ} {s sh eh e : Time} {x x₀ w y : ℤ}
    (hn : regular n) (h2 : sh ≤ eh)
    (bot : RouteJoin n m v s sh w y K₁)
    (mid : ∃ cs q, Route n (marks m) sh x₀ (Ioc sh eh) cs w q ∧ v * ((eh : ℝ) - sh) - T ≤ q)
    (top : RouteJoin n m v eh e x x₀ K₃) :
    Joined n m v s e x y (K₁ + T + K₃) := by
  obtain ⟨a1, b1, cs1, q1, ha1, hab1, hb1, r1, hK1⟩ := bot
  obtain ⟨a3, b3, cs3, q3, ha3, hab3, hb3, r3, hK3⟩ := top
  obtain ⟨cs2, q2, r2, hT⟩ := mid
  obtain ⟨csw, pw, rw', hpw⟩ := route_stay hn m w b1 sh
  obtain ⟨csx, px, rx, hpx⟩ := route_stay hn m x₀ eh a3
  have o1 : a1 ≤ sh := hab1.trans hb1.le
  have g1 := join_route hab1 hb1.le rw' r1
  have g2 := join_route o1 h2 r2 g1
  have g3 := join_route (o1.trans h2) ha3 rx g2
  have g4 := join_route ((o1.trans h2).trans ha3) hab3 r3 g3
  refine joined_inner hn ha1 (((o1.trans h2).trans ha3).trans hab3) hb3 g4 ?_
  have e1 : v * ((e : ℝ) - s) = v * ((e : ℝ) - eh) + v * ((eh : ℝ) - sh) + v * ((sh : ℝ) - s) := by
    ring
  have hpw' : (0 : ℝ) ≤ pw := by exact_mod_cast hpw
  have hpx' : (0 : ℝ) ≤ px := by exact_mod_cast hpx
  push_cast
  linarith

lemma followLam_pos {c C : ℝ} (hc : 0 < c) (hC : 0 < C) : 0 < followLam c C :=
  lt_min (by linarith) (by positivity)

lemma followK_ne_top {c C : ℝ} (hc : 0 < c) (hC : 0 < C) : followK c C ≠ ⊤ := by
  unfold followK
  refine ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_⟩
  refine ENNReal.inv_ne_top.mpr ?_
  intro h0
  have h1 := tsub_eq_zero_iff_le.mp h0
  have hl := followLam_pos hc hC
  have : ENNReal.ofReal (1 - c * followLam c C / 4) < 1 :=
    ENNReal.ofReal_lt_one.mpr (by nlinarith)
  exact absurd h1 (not_le.mpr this)

/-- J5, L:tt-long-join: the clause of `Joins` as stated, for any v with `Directions α v B`. -/
theorem tt_long_join (hα : 0 < (α : ℝ)) (h : MarkedClocks α P N M) {v : ℝ} {B : ℝ → ℝ}
    {t₀ a b R : ℝ} (hR : Ratios B t₀ a b R) (hd : Directions.{w} α v B) {D : ℝ} (hD : 1 ≤ D) :
    ∃ C c ν r₁ : ℝ, 0 < C ∧ 0 < c ∧ 0 < ν ∧
      ∀ (r M' : ℝ) (s : Time) (z₁ z₂ : ℝ), r₁ ≤ r → 1 ≤ M' →
        |z₁ - z₂| ≤ D * M' * B r ^ 2 →
        P.real {ω | ¬ ∀ (e : Time) (x y : ℤ), (e : ℝ) = s + M' * r →
          |(x : ℝ) - z₂| ≤ B r ^ 2 → |(y : ℝ) - z₁| ≤ B r ^ 2 →
          Joined (N ω) (M ω) v s e x y (C * M' * B r)} ≤ C * Real.exp (-(c * M' ^ ν)) := by
  classical
  have hR' := hR
  obtain ⟨ht₀, ha, hab, hb, hR1, hBpos, hBmono, hrat⟩ := hR'
  obtain ⟨c, Cs, t₁, F, hc, hCs, hS⟩ := directions_selector hd
  have hB0 : 0 < B t₀ := hBpos t₀ le_rfl
  have hBmon : ∀ p q : ℝ, t₀ ≤ p → p ≤ q → B p ≤ B q := fun p q hp hpq =>
    hBmono (Set.mem_Ici.mpr hp) (Set.mem_Ici.mpr (hp.trans hpq)) hpq
  set De := D + 1 / B t₀ ^ 2 with hDe_def
  have hDe : 1 ≤ De := by have : 0 ≤ 1 / B t₀ ^ 2 := by positivity
                          linarith
  obtain ⟨Ce, k, hCe, hk, hend⟩ := tt_route_at hα h hR hd hDe
  obtain ⟨m₀, hm₀, hm₀'⟩ := stage_rate (A := R ^ 2 * 2 ^ (2 * b)) (c := 2 * c / D) (b := b)
    (by positivity) (by positivity) hb
  set K := max m₀ (4 / (c * B t₀ ^ 2)) with hK_def
  have hK1 : 1 ≤ K := hm₀.trans (le_max_left _ _)
  have hK0 : 0 < K := by linarith
  set lam := followLam c Cs with hlam
  have hlam0 : 0 < lam := followLam_pos hc hCs
  set Kf := (followK c Cs).toReal with hKf
  have hKf0 : 0 ≤ Kf := ENNReal.toReal_nonneg
  set L := Real.log (max Cs 1) with hL
  have hL0 : 0 ≤ L := Real.log_nonneg (le_max_right _ _)
  set ν' := 1 / (2 * k) with hν'
  have hν'0 : 0 < ν' := by positivity
  set ν := min ν' a with hν
  have hν0 : 0 < ν := lt_min hν'0 ha
  have hν1 : ν ≤ 1 := (min_le_right _ _).trans (by linarith)
  set c₀ := min 1 (lam / R ^ 2) with hc₀
  have hc₀0 : 0 < c₀ := lt_min one_pos (by positivity)
  set Cp := 2 * Ce + Kf + 1 with hCp
  set Cc := 2 * Ce + (2 * K * L + 1) / c with hCc
  set C := max (max Cp Cc) (exp (c₀ * 16 ^ ν)) with hC_def
  have hCp0 : 0 < Cp := by positivity
  have hC0 : 0 < C := hCp0.trans_le ((le_max_left _ _).trans (le_max_left _ _))
  set r₁ := max (4 * K * max t₀ t₁) Ce with hr₁
  refine ⟨C, c₀, ν, r₁, hC0, hc₀0, hν0, ?_⟩
  intro r M' s z₁ z₂ hr hM hz
  have hM0 : 0 ≤ M' := by linarith
  -- small M': the bound is at least 1
  by_cases hM16 : M' < 16
  · have hpow : M' ^ ν ≤ (16 : ℝ) ^ ν := Real.rpow_le_rpow hM0 hM16.le hν0.le
    calc P.real _ ≤ 1 := measureReal_le_one
      _ ≤ exp (c₀ * 16 ^ ν) * exp (-(c₀ * M' ^ ν)) := by
          rw [← Real.exp_add]
          have := mul_le_mul_of_nonneg_left hpow hc₀0.le
          exact Real.one_le_exp (by linarith)
      _ ≤ C * exp (-(c₀ * M' ^ ν)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  replace hM16 : 16 ≤ M' := not_lt.mp hM16
  -- the scales
  have hrK : 4 * K * max t₀ t₁ ≤ r := (le_max_left _ _).trans hr
  have hrCe : Ce ≤ r := (le_max_right _ _).trans hr
  have htt : t₀ ≤ max t₀ t₁ := le_max_left _ _
  have ht1 : t₁ ≤ max t₀ t₁ := le_max_right _ _
  have hr0 : t₀ ≤ r := by
    have : max t₀ t₁ ≤ 4 * K * max t₀ t₁ := le_mul_of_one_le_left (by linarith) (by linarith)
    linarith
  have hrpos : 0 < r := by linarith
  set sq := Real.sqrt M' with hsq
  have hsqsq : sq * sq = M' := Real.mul_self_sqrt hM0
  have hsq4 : 4 ≤ sq := by
    rw [show (4 : ℝ) = Real.sqrt 16 by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hM16
  set hh := sq * r with hhh
  have hh0 : 0 < hh := by positivity
  have hrh : r ≤ hh := le_mul_of_one_le_left hrpos.le (by linarith)
  have h2h : 2 * hh ≤ M' * r / 2 := by
    have a1 : 4 * sq ≤ sq * sq := mul_le_mul_of_nonneg_right hsq4 (by linarith)
    have a2 := mul_le_mul_of_nonneg_right a1 hrpos.le
    rw [← hsqsq]; linarith
  set ht : Time := ⟨hh, hh0.le⟩ with hht
  have hhtc : (ht : ℝ) = hh := rfl
  set mN : ℕ := ⌈K * M'⌉₊ with hmN
  have hm1 : K * M' ≤ mN := Nat.le_ceil _
  have hm2 : (mN : ℝ) < K * M' + 1 := Nat.ceil_lt_add_one (by positivity)
  have hKM : 1 ≤ K * M' := one_le_mul_of_one_le_of_one_le hK1 hM
  have hmpos : 0 < (mN : ℝ) := by linarith
  have hm2' : (mN : ℝ) ≤ 2 * (K * M') := by linarith
  set lr := (M' * r - 2 * hh) / mN with hlr
  have hlen : M' * r / 2 ≤ M' * r - 2 * hh := by linarith
  have hmlr : (mN : ℝ) * lr = M' * r - 2 * hh := by
    rw [hlr]; field_simp
  have hlr_lo : r / (4 * K) ≤ lr := by
    rw [hlr, div_le_div_iff₀ (by positivity) hmpos]
    calc r * mN ≤ r * (2 * (K * M')) := mul_le_mul_of_nonneg_left hm2' hrpos.le
      _ = M' * r / 2 * (4 * K) := by ring
      _ ≤ (M' * r - 2 * hh) * (4 * K) := mul_le_mul_of_nonneg_right hlen (by positivity)
  have hlr_hi : lr ≤ r / K := by
    rw [hlr, div_le_div_iff₀ hmpos hK0]
    calc (M' * r - 2 * hh) * K ≤ (M' * r) * K := mul_le_mul_of_nonneg_right (by linarith) hK0.le
      _ = r * (K * M') := by ring
      _ ≤ r * mN := mul_le_mul_of_nonneg_left hm1 hrpos.le
  have hlr_r : lr ≤ r := hlr_hi.trans (div_le_self hrpos.le hK1)
  have hl₀ : t₀ ≤ lr := by
    refine le_trans ?_ hlr_lo
    rw [le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right htt (by positivity : (0 : ℝ) ≤ 4 * K)
    linarith
  have hl₁ : t₁ ≤ lr := by
    refine le_trans ?_ hlr_lo
    rw [le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right ht1 (by positivity : (0 : ℝ) ≤ 4 * K)
    linarith
  have hlr0 : 0 < lr := by linarith
  set l : Time := ⟨lr, hlr0.le⟩ with hl_def
  have hlc : (l : ℝ) = lr := rfl
  have hBl : 0 < B lr := hBpos lr hl₀
  have hBr : 0 < B r := hBpos r hr0
  have hBh : 0 < B hh := hBpos hh (hr0.trans hrh)
  have hBlr : B lr ≤ B r := hBmon lr r hl₀ hlr_r
  have hBrh : B r ≤ B hh := hBmon r hh hr0 hrh
  have hBt0l : B t₀ ≤ B lr := hBmon t₀ lr le_rfl hl₀
  have hBt0h : B t₀ ≤ B hh := hBmon t₀ hh le_rfl (hr0.trans hrh)
  -- B(h) ≤ √M' B(r)
  have hBhr : B hh ≤ sq * B r := by
    have q := (hrat r hh hr0 hrh).2.2
    rw [div_le_iff₀ hBr] at q
    have hs : Real.sqrt (hh / r) ≤ sq := by
      rw [show hh / r = sq by rw [hhh]; field_simp]
      calc Real.sqrt sq ≤ Real.sqrt (sq ^ 2) := Real.sqrt_le_sqrt (le_self_pow₀ (by linarith) two_ne_zero)
        _ = sq := Real.sqrt_sq (by linarith)
    exact q.trans (mul_le_mul_of_nonneg_right hs hBr.le)
  -- the tail parameter of the ends
  set u := M' ^ ν' with hu_def
  have hu1 : 1 ≤ u := Real.one_le_rpow hM hν'0.le
  have huk : u ^ k = sq := by
    rw [hu_def, ← Real.rpow_mul hM0, hsq, Real.sqrt_eq_rpow]
    congr 1; rw [hν']; field_simp
  have hCu : Ce * u ^ k ≤ (ht : ℝ) := by
    rw [huk, hhtc, hhh, mul_comm]; exact mul_le_mul_of_nonneg_left hrCe (by linarith)
  -- times
  have hMr : 0 ≤ M' * r := by positivity
  have hEh : hh ≤ M' * r := by linarith
  have hDh : hh ≤ De * hh := le_mul_of_one_le_left hh0.le hDe
  set E : Time := ⟨s + M' * r, by positivity⟩ with hE_def
  set eh : Time := ⟨s + M' * r - hh, by linarith [s.coe_nonneg]⟩ with heh_def
  set sh : Time := s + ht with hsh_def
  have hshc : (sh : ℝ) = s + hh := by rw [hsh_def, NNReal.coe_add]; rfl
  have hehc : (eh : ℝ) = s + M' * r - hh := rfl
  have hEc : (E : ℝ) = s + M' * r := rfl
  -- the middle
  set y : ℕ → ℝ := fun i => z₂ + (i : ℝ) / mN * (z₁ - z₂) with hy_def
  set x₀ : ℤ := ⌊z₂⌋ with hx₀
  have hx₀1 : |z₂ - x₀| < 1 := by
    rw [hx₀, abs_lt]; constructor
    · have := Int.floor_le z₂; linarith
    · have := Int.lt_floor_add_one z₂; linarith
  set T := B lr / c * (mN * L + M') with hT_def
  have hfit : (mN : ℝ) * l ≤ eh := by
    rw [hlc, hmlr, hehc]; linarith [s.coe_nonneg]
  have hstep : (B r) ^ 2 ≤ c * K / (2 * D) * B lr ^ 2 := by
    have q := ratio_sq_up hR hl₀ hlr_r
    rw [div_le_iff₀ (by positivity)] at q
    have hrl : r / lr ≤ 4 * K := by
      rw [div_le_iff₀ hlr0]
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * K)).mp hlr_lo
      linarith
    have q2 : (r / lr) ^ (2 * b) ≤ (4 * K) ^ (2 * b) :=
      Real.rpow_le_rpow (by positivity) hrl (by linarith)
    have q3 : (4 * K) ^ (2 * b) = 2 ^ (2 * b) * (2 * K) ^ (2 * b) := by
      rw [show 4 * K = 2 * (2 * K) by ring, Real.mul_rpow (by norm_num) (by positivity)]
    have q4 := hm₀' K (le_max_left _ _)
    have q5 : R ^ 2 * (4 * K) ^ (2 * b) ≤ c * K / (2 * D) := by
      rw [q3]
      have : 2 * c / D * K / 4 = c * K / (2 * D) := by field_simp; ring
      calc R ^ 2 * (2 ^ (2 * b) * (2 * K) ^ (2 * b)) = R ^ 2 * 2 ^ (2 * b) * (2 * K) ^ (2 * b) := by
            ring
        _ ≤ 2 * c / D * K / 4 := q4
        _ = c * K / (2 * D) := this
    calc B r ^ 2 ≤ R ^ 2 * (r / lr) ^ (2 * b) * B lr ^ 2 := q
      _ ≤ R ^ 2 * (4 * K) ^ (2 * b) * B lr ^ 2 := by
          gcongr
      _ ≤ c * K / (2 * D) * B lr ^ 2 := by gcongr
  have hy : ∀ i < mN, |y (i + 1) - y i| ≤ c * B l ^ 2 / 2 := by
    intro i _
    have e1 : y (i + 1) - y i = (z₁ - z₂) / mN := by
      simp only [hy_def]; push_cast; field_simp; ring
    rw [e1, abs_div, abs_of_pos hmpos, div_le_iff₀ hmpos, hlc]
    have hDpos : (0 : ℝ) < D := by linarith
    have q : D * M' * B r ^ 2 ≤ c * B lr ^ 2 / 2 * (K * M') := by
      have := mul_le_mul_of_nonneg_left hstep (by positivity : (0 : ℝ) ≤ D * M')
      calc D * M' * B r ^ 2 ≤ D * M' * (c * K / (2 * D) * B lr ^ 2) := this
        _ = c * B lr ^ 2 / 2 * (K * M') := by field_simp
    have q' : c * B lr ^ 2 / 2 * (K * M') ≤ c * B lr ^ 2 / 2 * mN :=
      mul_le_mul_of_nonneg_left hm1 (by positivity)
    linarith
  have hx : |y 0 - x₀| / B l ^ 2 ≤ c * mN / 4 := by
    simp only [hy_def, Nat.cast_zero, zero_div, zero_mul, add_zero]
    rw [hlc, div_le_iff₀ (by positivity)]
    have hK4 : 4 / (c * B t₀ ^ 2) ≤ K := le_max_right _ _
    have q1 : 1 ≤ c * K * B t₀ ^ 2 / 4 := by
      rw [div_le_iff₀ (by positivity)] at hK4; linarith
    have q2 : B t₀ ^ 2 ≤ B lr ^ 2 := by gcongr
    have q3 : c * K * B t₀ ^ 2 / 4 ≤ c * mN / 4 * B lr ^ 2 := by
      have hKm : K ≤ mN := le_trans (le_mul_of_one_le_right hK0.le hM) hm1
      have a1 := mul_le_mul hKm q2 (by positivity) (by positivity)
      have a2 := mul_le_mul_of_nonneg_left a1 (by positivity : (0 : ℝ) ≤ c / 4)
      linarith
    linarith [hx₀1.le]
  have Fm := follow_route h hS hc hCs (l := l) (top := eh) hl₁ hBl hfit y x₀ hy hx
    (B hh ^ 2) T
  -- the end events
  set Ebot := {ω | ¬ ∀ (s' r' : Time) (x' y' : ℤ), ((s : Time) : ℝ) ≤ s' →
      (r' : ℝ) ≤ s + De * ht → (ht : ℝ) / 2 ≤ (r' : ℝ) - s' → (r' : ℝ) - s' ≤ 2 * ht →
      |(x' : ℝ) - z₁| ≤ De * B ht ^ 2 → |(y' : ℝ) - z₁| ≤ De * B ht ^ 2 →
      regular (N ω) ∧ RouteJoin (N ω) (M ω) v s' r' x' y' (Ce * B ht * u ^ k)} with hEbot
  set Etop := {ω | ¬ ∀ (s' r' : Time) (x' y' : ℤ), ((eh : Time) : ℝ) ≤ s' →
      (r' : ℝ) ≤ eh + De * ht → (ht : ℝ) / 2 ≤ (r' : ℝ) - s' → (r' : ℝ) - s' ≤ 2 * ht →
      |(x' : ℝ) - z₂| ≤ De * B ht ^ 2 → |(y' : ℝ) - z₂| ≤ De * B ht ^ 2 →
      regular (N ω) ∧ RouteJoin (N ω) (M ω) v s' r' x' y' (Ce * B ht * u ^ k)} with hEtop
  set Emid := {ω | ¬ ∃ (w : ℤ) (cs : List ℤ) (q : ℤ), Route (N ω) (marks (M ω))
      (stepEnd eh (fun _ => l) mN) x₀ (Ioc (stepEnd eh (fun _ => l) mN) eh) cs w q ∧
      |y mN - w| < B hh ^ 2 ∧ (mN : ℝ) * ((l : ℝ) * v) - T ≤ q} with hEmid
  have bBot : P.real Ebot ≤ Ce * exp (-u) := hend z₁ u ht s hu1 hCu
  have bTop : P.real Etop ≤ Ce * exp (-u) := hend z₂ u ht eh hu1 hCu
  -- the step end is s + h
  have hstepEnd : stepEnd eh (fun _ => l) mN = sh := by
    apply NNReal.coe_injective
    have hsum : (∑ i ∈ Finset.range mN, (fun _ => l) i : Time) ≤ eh := by
      rw [← NNReal.coe_le_coe]; simpa [Finset.sum_const, Finset.card_range] using hfit
    rw [stepEnd, NNReal.coe_sub hsum, hshc]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [NNReal.coe_mul, NNReal.coe_natCast, hehc, hlc, hmlr]; ring
  have hymN : y mN = z₁ := by
    simp only [hy_def]; rw [div_self hmpos.ne']; ring
  have hBhsq : B r ^ 2 ≤ B hh ^ 2 := by gcongr
  have hDeB : B hh ^ 2 ≤ De * B hh ^ 2 := le_mul_of_one_le_left (by positivity) hDe
  have hDe1 : 1 ≤ De * B hh ^ 2 := by
    have : B t₀ ^ 2 ≤ B hh ^ 2 := by gcongr
    have q : 1 / B t₀ ^ 2 * B hh ^ 2 ≤ De * B hh ^ 2 :=
      mul_le_mul_of_nonneg_right (by rw [hDe_def]; linarith) (by positivity)
    have q2 : 1 ≤ 1 / B t₀ ^ 2 * B hh ^ 2 := by
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]; linarith
    linarith
  -- the cost
  have hcost : Ce * B ht * u ^ k + T + Ce * B ht * u ^ k ≤ C * M' * B r := by
    rw [hhtc, huk]
    have q1 : Ce * B hh * sq ≤ Ce * M' * B r := by
      have := mul_le_mul_of_nonneg_left hBhr (by positivity : (0 : ℝ) ≤ Ce * sq)
      rw [← hsqsq]; linarith
    have q2 : T ≤ (2 * K * L + 1) / c * M' * B r := by
      rw [hT_def]
      have a1 : (mN : ℝ) * L + M' ≤ (2 * K * L + 1) * M' := by
        have := mul_le_mul_of_nonneg_right hm2' hL0
        linarith
      have a2 : B lr / c * ((mN : ℝ) * L + M') ≤ B r / c * ((2 * K * L + 1) * M') := by
        gcongr
      calc B lr / c * ((mN : ℝ) * L + M') ≤ B r / c * ((2 * K * L + 1) * M') := a2
        _ = (2 * K * L + 1) / c * M' * B r := by ring
    have q3 : Cc ≤ C := (le_max_right _ _).trans (le_max_left _ _)
    have q4 : (2 * Ce + (2 * K * L + 1) / c) * M' * B r ≤ C * M' * B r := by gcongr
    linarith
  -- off the three events, all is joined
  have hsub : {ω | ¬ ∀ (e : Time) (x y : ℤ), (e : ℝ) = s + M' * r →
      |(x : ℝ) - z₂| ≤ B r ^ 2 → |(y : ℝ) - z₁| ≤ B r ^ 2 →
      Joined (N ω) (M ω) v s e x y (C * M' * B r)} ⊆ Ebot ∪ Etop ∪ Emid := by
    intro ω hω
    by_contra hn
    simp only [Set.mem_union, not_or, hEbot, hEtop, hEmid, Set.mem_ofPred_eq, not_not] at hn
    obtain ⟨⟨nb, nt⟩, nm⟩ := hn
    apply hω
    intro e x y he hx hy
    have heE : e = E := NNReal.coe_injective (by rw [he, hEc])
    subst heE
    obtain ⟨wz, cs, q, hroute, hw, hq⟩ := nm
    rw [hstepEnd] at hroute
    rw [hymN] at hw
    obtain ⟨hreg, rj3⟩ := nt eh E x x₀ le_rfl (by rw [hEc, hehc, hhtc]; linarith)
      (by rw [hEc, hehc, hhtc]; linarith) (by rw [hEc, hehc, hhtc]; linarith)
      (by rw [hhtc]; linarith) (by rw [hhtc, abs_sub_comm]; linarith)
    obtain ⟨-, rj1⟩ := nb s sh wz y le_rfl (by rw [hshc, hhtc]; linarith)
      (by rw [hshc, hhtc]; linarith) (by rw [hshc, hhtc]; linarith)
      (by rw [hhtc, abs_sub_comm]; linarith) (by rw [hhtc]; linarith)
    have hsh2 : sh ≤ eh := by rw [← NNReal.coe_le_coe, hshc, hehc]; linarith
    have mid : ∃ cs q, Route (N ω) (marks (M ω)) sh x₀ (Ioc sh eh) cs wz q ∧
        v * ((eh : ℝ) - sh) - T ≤ q := by
      refine ⟨cs, q, hroute, ?_⟩
      have : (eh : ℝ) - sh = mN * lr := by rw [hshc, hehc, hmlr]; ring
      rw [this]; rw [hlc] at hq; linarith
    exact joined_mono (long_glue hreg hsh2 rj1 mid rj3) hcost
  -- the probabilities
  have hexp1 : exp (-u) ≤ exp (-(c₀ * M' ^ ν)) := by
    apply Real.exp_le_exp.mpr
    have a1 : M' ^ ν ≤ M' ^ ν' := Real.rpow_le_rpow_of_exponent_le hM (min_le_left _ _)
    have a2 : c₀ * M' ^ ν ≤ M' ^ ν :=
      mul_le_of_le_one_left (Real.rpow_nonneg hM0 _) (min_le_left _ _)
    linarith
  have hmidF : P Emid ≤ ENNReal.ofReal (Kf * exp (-(c₀ * M' ^ ν))) +
      ENNReal.ofReal (exp (-(c₀ * M' ^ ν))) := by
    refine Fm.trans (add_le_add ?_ ?_)
    · rw [ENNReal.ofReal_mul hKf0, hKf, ENNReal.ofReal_toReal (followK_ne_top hc hCs)]
      refine mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
        (by simp)
      -- λ B(h)²/B(l)² ≥ c₀ M'^ν
      have q := ratio_sq_down hR hl₀ (hlr_r.trans hrh)
      have hhl : sq ≤ hh / lr := by
        rw [le_div_iff₀ hlr0, hhh]; exact mul_le_mul_of_nonneg_left hlr_r (by linarith)
      have q2 : sq ^ (2 * a) ≤ (hh / lr) ^ (2 * a) :=
        Real.rpow_le_rpow (by positivity) hhl (by linarith)
      have q3 : sq ^ (2 * a) = M' ^ a := by
        rw [hsq, Real.sqrt_eq_rpow, ← Real.rpow_mul hM0]; congr 1; ring
      have q4 : M' ^ ν ≤ M' ^ a := Real.rpow_le_rpow_of_exponent_le hM (min_le_right _ _)
      have q5 : c₀ ≤ lam / R ^ 2 := min_le_right _ _
      have q6 : M' ^ a / R ^ 2 ≤ B hh ^ 2 / B lr ^ 2 := by
        rw [← q3]; exact le_trans (div_le_div_of_nonneg_right q2 (by positivity)) q
      have q7 : c₀ * M' ^ ν ≤ lam * (B hh ^ 2 / B l ^ 2) := by
        rw [hlc]
        calc c₀ * M' ^ ν ≤ lam / R ^ 2 * M' ^ a :=
              mul_le_mul q5 q4 (Real.rpow_nonneg hM0 _) (by positivity)
          _ = lam * (M' ^ a / R ^ 2) := by ring
          _ ≤ lam * (B hh ^ 2 / B lr ^ 2) := mul_le_mul_of_nonneg_left q6 hlam0.le
      linarith
    · refine le_trans ?_ (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (show
        -M' ≤ -(c₀ * M' ^ ν) by
          have a1 : M' ^ ν ≤ M' := by
            calc M' ^ ν ≤ M' ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM hν1
              _ = M' := Real.rpow_one M'
          have a2 : c₀ * M' ^ ν ≤ M' ^ ν :=
            mul_le_of_le_one_left (Real.rpow_nonneg hM0 _) (min_le_left _ _)
          linarith)))
      rw [hlc, hT_def]
      exact cost_tail hBl hc mN
  have hPE : ∀ E' : Set Ω, P.real E' ≤ Ce * exp (-u) →
      P E' ≤ ENNReal.ofReal (Ce * exp (-(c₀ * M' ^ ν))) := fun E' hE' => by
    rw [← ENNReal.ofReal_toReal (measure_ne_top P E')]
    exact ENNReal.ofReal_le_ofReal (hE'.trans (mul_le_mul_of_nonneg_left hexp1 hCe.le))
  have hP : P (Ebot ∪ Etop ∪ Emid) ≤ ENNReal.ofReal (Cp * exp (-(c₀ * M' ^ ν))) := by
    have e : Cp * exp (-(c₀ * M' ^ ν)) = Ce * exp (-(c₀ * M' ^ ν)) +
        Ce * exp (-(c₀ * M' ^ ν)) + (Kf * exp (-(c₀ * M' ^ ν)) + exp (-(c₀ * M' ^ ν))) := by
      rw [hCp]; ring
    rw [e, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity)]
    refine (measure_union_le _ _).trans (add_le_add ?_ hmidF)
    exact (measure_union_le _ _).trans (add_le_add (hPE _ bBot) (hPE _ bTop))
  calc P.real _ ≤ Cp * exp (-(c₀ * M' ^ ν)) :=
        ENNReal.toReal_le_of_le_ofReal (by positivity) ((measure_mono hsub).trans hP)
    _ ≤ C * exp (-(c₀ * M' ^ ν)) :=
        mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _))
          (Real.exp_pos _).le

end Join

/-- The stage target `Joins`: L:tt-join (`tt_join`), the corollary `Box.fullJoin`
(`full_join`) and L:tt-long-join (`tt_long_join`), each for every D ≥ 1. -/
theorem joins : Joins.{w} := by
  intro α hα B t₀ a b R hR Ω _ P _ N M h v hd
  exact ⟨fun D hD => Join.tt_join hα h hR hd hD, fun D hD => Join.full_join hα h hR hd hD,
    fun D hD => Join.tt_long_join hα h hR hd hD⟩

namespace Join

end TetrominoDeposition.Ring.Join
