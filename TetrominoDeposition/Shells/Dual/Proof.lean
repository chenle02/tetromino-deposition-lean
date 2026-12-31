/-
Le Chen. The deterministic dual and `Shape.Valid`. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Dual.Target
public import TetrominoDeposition.Shells.Dual.Estimates
public import TetrominoDeposition.Shells.Dual.Truncated

@[expose] public section
noncomputable section

open Set Filter Topology

namespace TetrominoDeposition.Shells.Dual

open Variables (Scales Shape kappa)

variable {S : Scales} {v : ℝ → ℝ}

/-- The support multiplier B₀ makes the support clause work. -/
lemma B₀_spec {a CP : ℝ} (ha : 0 < a) (hCP : 0 < CP) :
    let B₀ := max 3 ((CP * 3 ^ (1 + a)) ^ a⁻¹)
    3 ≤ B₀ ∧ CP * (3 / B₀) ^ (1 + a) * B₀ ≤ 1 := by
  intro B₀
  have h3 : (3:ℝ) ≤ B₀ := le_max_left _ _
  have hB : 0 < B₀ := by linarith
  refine ⟨h3, ?_⟩
  set X := CP * (3:ℝ) ^ (1 + a)
  have hX : 0 < X := by positivity
  have hBa : X ≤ B₀ ^ a := by
    have := Real.rpow_le_rpow (by positivity) (le_max_right 3 (X ^ a⁻¹)) ha.le
    rwa [Real.rpow_inv_rpow hX.le ha.ne'] at this
  have hBa0 : 0 < B₀ ^ a := Real.rpow_pos_of_pos hB a
  rw [Real.div_rpow (by norm_num) hB.le, Real.rpow_add hB, Real.rpow_one]
  have e : CP * (3 ^ (1 + a) / (B₀ * B₀ ^ a)) * B₀ = X / B₀ ^ a := by
    simp only [X]; field_simp
  rw [e, div_le_one hBa0]; exact hBa

namespace Standing

variable (h : Standing S v)
include h

omit h in
/-- Iterated tripling. -/
lemma triple_iter {qT CT : ℝ} (hCT : 1 ≤ CT)
    (htrip : ∀ q, 0 < q → q ≤ qT →
      BddAbove (values v q) ∧ BddAbove (values v (3 * q)) ∧ phi v (3 * q) ≤ CT * phi v q)
    {u : ℝ} (hu : 0 < u) :
    ∀ k : ℕ, 3 ^ k * u ≤ qT →
      BddAbove (values v (3 ^ (k + 1) * u)) ∧ phi v (3 ^ (k + 1) * u) ≤ CT ^ (k + 1) * phi v u := by
  intro k
  induction k with
  | zero =>
    intro hk
    simp only [pow_zero, one_mul] at hk
    obtain ⟨hb, hb3, hle⟩ := htrip u hu hk
    simp only [zero_add, pow_one]
    exact ⟨hb3, hle⟩
  | succ k ih =>
    intro hk
    have hk' : 3 ^ k * u ≤ qT := by
      have : 3 ^ k * u ≤ 3 ^ (k + 1) * u := by
        apply mul_le_mul_of_nonneg_right _ hu.le
        exact pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)
      linarith
    obtain ⟨hb, hle⟩ := ih hk'
    have hq : 0 < 3 ^ (k + 1) * u := by positivity
    obtain ⟨-, hb3, hle3⟩ := htrip _ hq hk
    have e : 3 ^ (k + 1 + 1) * u = 3 * (3 ^ (k + 1) * u) := by ring
    rw [e]
    refine ⟨hb3, ?_⟩
    have hphi0 : 0 ≤ phi v (3 ^ (k + 1) * u) := phi_nonneg hb
    calc phi v (3 * (3 ^ (k + 1) * u)) ≤ CT * phi v (3 ^ (k + 1) * u) := hle3
      _ ≤ CT * (CT ^ (k + 1) * phi v u) := by gcongr
      _ = CT ^ (k + 1 + 1) * phi v u := by ring

/-- E:tt-polynomial at one scale, on the whole cone. -/
lemma poly_bound {qT CT : ℝ} (hCT : 1 ≤ CT) {m : ℕ} (hm : CT ≤ 3 ^ m)
    (htrip : ∀ q, 0 < q → q ≤ qT →
      BddAbove (values v q) ∧ BddAbove (values v (3 * q)) ∧ phi v (3 * q) ≤ CT * phi v q)
    {u M : ℝ} (hu : 0 < u) (hbu : BddAbove (values v u)) (hM : phi v u ≤ M)
    {y : ℝ} (hy : 0 ≤ y) (hyq : y ≤ qT) :
    BddAbove (values v y) ∧ phi v y ≤ CT * M * (1 + y / u) ^ m := by
  have hphi0 := phi_nonneg hbu
  have hM0 : 0 ≤ M := hphi0.trans hM
  have hone : 1 ≤ (1 + y / u) ^ m := one_le_pow₀ (by have := div_nonneg hy hu.le; linarith)
  rcases le_or_gt y u with hyu | hyu
  · obtain ⟨hby, hle⟩ := h.phi_mono hy hyu hbu
    refine ⟨hby, ?_⟩
    calc phi v y ≤ M := hle.trans hM
      _ = 1 * M * 1 := by ring
      _ ≤ CT * M * (1 + y / u) ^ m := by gcongr
  have hex : ∃ n : ℕ, y ≤ 3 ^ n * u := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (y / u) (by norm_num : (1:ℝ) < 3)
    exact ⟨n, by rw [div_lt_iff₀ hu] at hn; exact hn.le⟩
  classical
  set n := Nat.find hex with hn
  have hny : y ≤ 3 ^ n * u := Nat.find_spec hex
  have hn0 : n ≠ 0 := by
    intro h0; rw [h0, pow_zero, one_mul] at hny; linarith
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  have hkmin : ¬ y ≤ 3 ^ k * u := Nat.find_min hex (by omega)
  have hky : 3 ^ k * u < y := not_le.mp hkmin
  obtain ⟨hb3, hle3⟩ := triple_iter hCT htrip hu k (by linarith)
  rw [hk] at hny
  obtain ⟨hby, hle⟩ := h.phi_mono hy hny hb3
  refine ⟨hby, ?_⟩
  have h3k : (3:ℝ) ^ k ≤ y / u := by rw [le_div_iff₀ hu]; exact hky.le
  have hpowk : CT ^ k ≤ (1 + y / u) ^ m := by
    calc CT ^ k ≤ ((3:ℝ) ^ m) ^ k := pow_le_pow_left₀ (by linarith) hm k
      _ = ((3:ℝ) ^ k) ^ m := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ (y / u) ^ m := pow_le_pow_left₀ (by positivity) h3k m
      _ ≤ (1 + y / u) ^ m := pow_le_pow_left₀ (div_nonneg hy hu.le) (by linarith) m
  calc phi v y ≤ phi v (3 ^ (k + 1) * u) := hle
    _ ≤ CT ^ (k + 1) * phi v u := hle3
    _ ≤ CT ^ (k + 1) * M := by gcongr
    _ = CT * CT ^ k * M := by ring
    _ ≤ CT * (1 + y / u) ^ m * M := by gcongr
    _ = CT * M * (1 + y / u) ^ m := by ring

/-- The full supremum equals Φ(1,·) inside the cone. -/
lemma phi_eq_Phi {l q : ℝ} (hl : 0 ≤ l) (hmax : ∀ p, p * q - kappa v p ≤ l * q - kappa v l)
    {x : ℝ} (hx : |x| ≤ q) :
    BddAbove (values v x) ∧ phi v x = Phi v l 1 x := by
  have hc := h.Phi_cone hl hmax one_pos (by simpa using hx)
  have hc' : IsLUB (values v x) (Phi v l 1 x) := by simpa [values] using hc
  exact ⟨⟨_, hc'.1⟩, hc'.sSup_eq⟩

/-- The support clause with its multiplier. -/
lemma support_clause {l q qP CP B₀ δ : ℝ} (hl : 0 ≤ l)
    (hmax : ∀ p, p * q - kappa v p ≤ l * q - kappa v l)
    (hpow : ∀ q', 0 < q' → q' ≤ qP → ∀ l', 0 < l' → l' ≤ 1 →
      BddAbove (values v q') ∧ BddAbove (values v (l' * q')) ∧
      phi v (l' * q') ≤ CP * l' ^ (1 + S.a) * phi v q')
    (hB₃ : 3 ≤ B₀) (hkey : CP * (3 / B₀) ^ (1 + S.a) * B₀ ≤ 1) (hCP : 0 < CP)
    (hδq : B₀ * δ < q) (hδP : B₀ * δ ≤ qP)
    {w : ℝ} (hw : |w| ≤ δ) : ∃ m : ℝ, ∀ w',
      Phi v l 1 w + m * (w' - w) ≤ Phi v l 1 w' ∧
      (B₀ * |w| ≤ |w'| → Phi v l 1 w + m * (w' - w) ≤ Phi v l 1 w' / 2) := by
  have hB : 0 < B₀ := by linarith
  rcases eq_or_ne w 0 with rfl | hw0
  · refine ⟨0, fun w' => ?_⟩
    rw [h.Phi_one_zero hl]
    have := h.Phi_nonneg hl 1 w'
    constructor <;> [linarith; (intro _; linarith)]
  obtain ⟨p, hp, hpe⟩ := h.Phi_attained hl 1 w
  refine ⟨p, fun w' => ⟨?_, fun hw' => ?_⟩⟩
  · have := h.le_Phi hl (t := 1) (x := w') hp
    rw [hpe]; linarith
  set aw := |w| with haw
  have haw0 : 0 < aw := abs_pos.mpr hw0
  -- 2 |w| |p| ≤ Φ(1, 3|w|)
  set d := if 0 ≤ p then 2 * aw else -(2 * aw) with hd
  have hpd : p * d = 2 * aw * |p| := by
    simp only [hd]; split_ifs with hp0
    · rw [abs_of_nonneg hp0]; ring
    · rw [abs_of_neg (not_le.mp hp0)]; ring
  have hwd : |w + d| ≤ |3 * aw| := by
    rw [abs_of_pos (by positivity : (0:ℝ) < 3 * aw)]
    have : |d| = 2 * aw := by simp only [hd]; split_ifs <;> simp [abs_of_pos haw0]
    calc |w + d| ≤ |w| + |d| := abs_add_le _ _
      _ = 3 * aw := by rw [this]; ring
  have h1 : 2 * aw * |p| ≤ Phi v l 1 (3 * aw) := by
    have hle := h.le_Phi hl (t := 1) (x := w + d) hp
    have hmono := h.Phi_abs_mono hl hwd 1
    have hnn := h.Phi_nonneg hl 1 w
    rw [hpe] at hnn
    nlinarith
  -- the dual power from B₀|w| down to 3|w|
  have hBw : 0 < B₀ * aw := by positivity
  have hBwP : B₀ * aw ≤ qP := le_trans (mul_le_mul_of_nonneg_left hw hB.le) hδP
  have hBwq : B₀ * aw < q := lt_of_le_of_lt (mul_le_mul_of_nonneg_left hw hB.le) hδq
  have hl3 : 0 < 3 / B₀ := by positivity
  have hl31 : 3 / B₀ ≤ 1 := (div_le_one hB).mpr hB₃
  obtain ⟨hbB, hb3, hpw⟩ := hpow (B₀ * aw) hBw hBwP (3 / B₀) hl3 hl31
  have e3 : 3 / B₀ * (B₀ * aw) = 3 * aw := by field_simp
  rw [e3] at hb3 hpw
  have h2 : Phi v l 1 (3 * aw) ≤ phi v (3 * aw) := h.Phi_le_phi hl hb3
  obtain ⟨-, hphiB⟩ := h.phi_eq_Phi hl hmax (x := B₀ * aw)
    (by rw [abs_of_pos hBw]; exact hBwq.le)
  rw [hphiB] at hpw
  -- the quotient from B₀|w| up to |w'|
  have hq := h.Phi_quot hl hBw hw'
  rw [h.Phi_abs hl 1 w'] at hq
  set X := Phi v l 1 (B₀ * aw)
  have hX0 : 0 ≤ X := h.Phi_nonneg hl 1 _
  have hY0 : 0 ≤ Phi v l 1 w' := h.Phi_nonneg hl 1 w'
  set k := CP * (3 / B₀) ^ (1 + S.a) with hk
  have hk0 : 0 ≤ k := by positivity
  -- 2 aw |p| ≤ k X
  have h3 : 2 * aw * |p| ≤ k * X := by linarith
  -- |p| |w'| ≤ Φ(1,w') / 2
  have hw'0 : 0 ≤ |w'| := abs_nonneg w'
  have h4 : 2 * aw * (|p| * |w'|) ≤ k * B₀ * aw * Phi v l 1 w' := by
    calc 2 * aw * (|p| * |w'|) = (2 * aw * |p|) * |w'| := by ring
      _ ≤ (k * X) * |w'| := mul_le_mul_of_nonneg_right h3 hw'0
      _ = k * (|w'| * X) := by ring
      _ ≤ k * (B₀ * aw * Phi v l 1 w') := mul_le_mul_of_nonneg_left hq hk0
      _ = k * B₀ * aw * Phi v l 1 w' := by ring
  have h5 : |p| * |w'| ≤ Phi v l 1 w' / 2 := by
    have hkB : k * B₀ ≤ 1 := hkey
    have : 2 * aw * (|p| * |w'|) ≤ aw * Phi v l 1 w' := by
      calc _ ≤ k * B₀ * aw * Phi v l 1 w' := h4
        _ ≤ 1 * aw * Phi v l 1 w' := by gcongr
        _ = aw * Phi v l 1 w' := by ring
    nlinarith
  have hpw' : p * w' ≤ |p| * |w'| := (le_abs_self _).trans (abs_mul p w').le
  have hk' := h.kappa_nonneg p
  rw [hpe]
  linarith

end Standing

/-- The deterministic dual and `Shape.Valid`, as `DeterministicDual`. -/
theorem deterministicDual : DeterministicDual := by
  intro S v hS
  obtain ⟨c, C, hc, hC, hcomp⟩ := hS.comparison
  obtain ⟨qT, CT₀, hqT, hCT₀, htrip₀⟩ := hS.tripling
  obtain ⟨qP, CP, hqP, hCP, hpow⟩ := hS.power
  set CT := max CT₀ 1 with hCTdef
  have hCT : 1 ≤ CT := le_max_right _ _
  have htrip : ∀ q, 0 < q → q ≤ qT →
      BddAbove (values v q) ∧ BddAbove (values v (3 * q)) ∧ phi v (3 * q) ≤ CT * phi v q := by
    intro q hq hqq
    obtain ⟨hb, hb3, hle⟩ := htrip₀ q hq hqq
    refine ⟨hb, hb3, hle.trans ?_⟩
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (phi_nonneg hb)
  obtain ⟨hB₃, hkey⟩ := B₀_spec hS.a_pos hCP
  set B₀ := max 3 ((CP * 3 ^ (1 + S.a)) ^ S.a⁻¹) with hB₀
  have hB : 0 < B₀ := by linarith
  obtain ⟨m₁, hm₁⟩ := pow_unbounded_of_one_lt CT (by norm_num : (1:ℝ) < 3)
  set m := max 1 m₁ with hmdef
  have hm : CT ≤ 3 ^ m :=
    hm₁.le.trans (pow_le_pow_right₀ (by norm_num) (le_max_right _ _))
  refine ⟨B₀, by linarith, C, hC, ?_⟩
  have ht₀ := hS.t₀_pos
  filter_upwards [hcomp, eventually_ge_atTop S.t₀,
    hS.u_tendsto.eventually (gt_mem_nhds (lt_min hqT hqP))] with r₀ hc0 hr₀ hsmall
  obtain ⟨hb0, -, -, -, -, ⟨l, hl_eq⟩, hsl⟩ := hc0
  obtain ⟨hl0, hlC⟩ := hsl l hl_eq
  have hr₀0 : 0 < r₀ := ht₀.trans_le hr₀
  set q := S.u r₀ with hqdef
  have hq0 : 0 < q := hS.u_pos hr₀0
  have hqT' : q ≤ qT := (lt_of_lt_of_le hsmall (min_le_left _ _)).le
  have hqP' : q ≤ qP := (lt_of_lt_of_le hsmall (min_le_right _ _)).le
  have hmax : ∀ p, p * q - kappa v p ≤ l * q - kappa v l := fun p =>
    (value_le_phi hb0 p).trans hl_eq.ge
  set δ := min q qP / (2 * B₀) with hδ
  have hmin0 : 0 < min q qP := lt_min hq0 hqP
  have hδ0 : 0 < δ := by positivity
  have hBδ : B₀ * δ = min q qP / 2 := by rw [hδ]; field_simp
  have hδq : B₀ * δ < q := by rw [hBδ]; linarith [min_le_left q qP]
  have hδP : B₀ * δ ≤ qP := by rw [hBδ]; linarith [min_le_right q qP]
  set L := max l (kappa v l)
  set Cc := max (max 1 L) (max (1 / c) (CT * C)) with hCc
  have hCc1 : 1 ≤ Cc := le_trans (le_max_left _ _) (le_max_left _ _)
  have hCcL : L ≤ Cc := le_trans (le_max_right _ _) (le_max_left _ _)
  have hCcc : 1 / c ≤ Cc := le_trans (le_max_left _ _) (le_max_right _ _)
  have hCcT : CT * C ≤ Cc := le_trans (le_max_right _ _) (le_max_right _ _)
  let F : Shape :=
    { q := q, slope := l, Φ := Phi v l, δ := δ, C := Cc, m := m }
  refine ⟨F, ⟨hq0, hl0, hδ0, hδq, hCc1, le_max_left _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    rfl, hlC, hmax, fun x hx => hS.Phi_outside hl0.le hmax hx⟩
  · -- dual
    intro t x _; exact hS.Phi_isLUB hl0.le t x
  · -- cone
    intro t x ht hx; exact hS.Phi_cone hl0.le hmax ht hx
  · -- at_zero
    intro x; exact hS.Phi_at_zero hl0.le x
  · -- nonneg
    intro t x _; exact hS.Phi_nonneg hl0.le t x
  · -- decreasing
    intro s t x _ hst; exact hS.Phi_anti hl0.le hst x
  · -- lipschitz
    intro s t x y _ _
    have := hS.Phi_lipschitz hl0.le s t x y
    have hsum : 0 ≤ |s - t| + |x - y| := by positivity
    exact this.trans (mul_le_mul_of_nonneg_right hCcL hsum)
  · -- support
    intro w hw
    exact hS.support_clause hl0.le hmax hpow hB₃ hkey hCP hδq hδP hw
  · -- linear
    filter_upwards [hcomp, eventually_ge_atTop r₀] with t hct htr x hx
    obtain ⟨hbt, -, -, hrat, -, -, -⟩ := hct
    have ht0 : 0 < t := hr₀0.trans_le htr
    have hut := hS.u_pos ht0
    have huq : S.u t ≤ q := hS.u_anti hr₀ htr
    have hBt := hS.B_pos ht0
    have hWt : S.W t = t * S.u t := Standing.W_eq_mul ht0
    obtain ⟨-, hpe⟩ := hS.phi_eq_Phi hl0.le hmax (x := S.u t)
      (by rw [abs_of_pos hut]; exact huq)
    have hxu : S.u t ≤ |x| / t := by
      rw [le_div_iff₀ ht0, mul_comm, ← hWt]; exact hx
    have hquot := hS.Phi_quot hl0.le hut hxu
    have hsc : Phi v l t x = t * Phi v l 1 (|x| / t) := by
      rw [hS.Phi_scale hl0.le ht0, ← hS.Phi_abs hl0.le 1 (x / t), abs_div, abs_of_pos ht0]
    show S.B t * (|x| / S.W t) / Cc ≤ Phi v l t x
    rw [hsc]
    have hx0 : 0 ≤ |x| := abs_nonneg x
    have hCc0 : 0 < Cc := by linarith
    calc S.B t * (|x| / S.W t) / Cc = |x| / S.B t * (1 / Cc) := by
          rw [W_eq]; field_simp
      _ ≤ |x| / S.B t * c := by
          gcongr
          rw [div_le_iff₀ hCc0]
          rw [div_le_iff₀ hc] at hCcc
          linarith
      _ = |x| * (c / S.B t) := by ring
      _ ≤ |x| * (phi v (S.u t) / S.u t) := by gcongr
      _ = |x| / t * Phi v l 1 (S.u t) * t / S.u t := by rw [hpe]; field_simp
      _ ≤ S.u t * Phi v l 1 (|x| / t) * t / S.u t := by gcongr
      _ = t * Phi v l 1 (|x| / t) := by field_simp
  · -- polynomial
    filter_upwards [hcomp, eventually_ge_atTop r₀] with t hct htr x hx
    obtain ⟨hbt, -, hhi, -, -, -, -⟩ := hct
    have ht0 : 0 < t := hr₀0.trans_le htr
    have hut := hS.u_pos ht0
    have hBt := hS.B_pos ht0
    have hWt : S.W t = t * S.u t := Standing.W_eq_mul ht0
    have hy0 : 0 ≤ |x| / t := div_nonneg (abs_nonneg x) ht0.le
    have hyq : |x| / t ≤ q := by rw [div_le_iff₀ ht0]; exact hx
    obtain ⟨hby, hpb⟩ := hS.poly_bound hCT hm htrip hut hbt hhi hy0 (hyq.trans hqT')
    have hsc : Phi v l t x = t * Phi v l 1 (|x| / t) := by
      rw [hS.Phi_scale hl0.le ht0, ← hS.Phi_abs hl0.le 1 (x / t), abs_div, abs_of_pos ht0]
    have hle := hS.Phi_le_phi hl0.le hby
    show Phi v l t x ≤ Cc * S.B t * (1 + |x| / S.W t) ^ m
    rw [hsc]
    have e : |x| / t / S.u t = |x| / S.W t := by rw [hWt]; field_simp
    have hpow0 : 0 ≤ (1 + |x| / S.W t) ^ m := by
      have : 0 ≤ |x| / S.W t := div_nonneg (abs_nonneg x) (by rw [hWt]; positivity)
      positivity
    calc t * Phi v l 1 (|x| / t) ≤ t * phi v (|x| / t) := by gcongr
      _ ≤ t * (CT * (C * S.B t / t) * (1 + |x| / t / S.u t) ^ m) := by gcongr
      _ = CT * C * S.B t * (1 + |x| / S.W t) ^ m := by rw [e]; field_simp
      _ ≤ Cc * S.B t * (1 + |x| / S.W t) ^ m := by gcongr

end TetrominoDeposition.Shells.Dual
