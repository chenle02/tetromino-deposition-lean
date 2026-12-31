/-
Le Chen. ConeModulus, seventh part: the modulus in a cone for one start and b consecutive
ends.
-/
module

public import TetrominoDeposition.Goe.GeoConeEnds
public import TetrominoDeposition.Goe.GeoConeCompare
public import TetrominoDeposition.Goe.GeoConeExit
public import TetrominoDeposition.Goe.GeoConeField
import Mathlib.Tactic

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Goe.GeoTail

open Geo

/-- The growth at the k-th end. -/
def ends (p q : ℕ) (c : ℕ → ℕ → ℕ) (k : ℕ) : ℝ := grow c (p + 1 + k) (q + 1 - k)

lemma centred_ends (w : Weights) (a l : ℤ) {p q b k : ℕ} (hb : b ≤ q) (hk : k ≤ b) :
    centred w a l (p + q) (a + (p + k : ℕ)) =
      ends p q (boxCells (m := p + b) (n := q) (boxOf w a l)) k - w (a, l) -
        (2 * (p + q : ℕ) + (p + k)) := by
  have h := passage_cells (m := p + b) (n := q) w a l (L := p + q) (p := p + k) (q := q - k)
    (by omega) (by omega) (by omega)
  have h := congrArg (Nat.cast : ℕ → ℝ) h
  rw [show p + k + 1 = p + 1 + k by omega, show q - k + 1 = q + 1 - k by omega] at h
  push_cast at h
  unfold centred ends
  push_cast at h ⊢
  linarith

/-- The oscillation over the ends, at a parameter x that is large against the offsets of the two
extreme ends. -/
theorem cross_osc {T : Type} [MeasurableSpace T] {μ : Measure T} [IsProbabilityMeasure μ]
    {w : T → Weights} (hw : FairWeights μ w) (a l : ℤ) {p q b : ℕ} (hb1 : 1 ≤ b) (hb : b ≤ q)
    {x : ℝ} (hx : 0 < x ∧ x ≤ 1 / 10)
    (h₁ : |6 * ((q : ℝ) + 1) - 12 * ((p : ℝ) + 1)| ≤ ((p : ℝ) + 1 + (q + 1)) * x / 8)
    (h₂ : |6 * ((q : ℝ) - b + 1) - 12 * ((p : ℝ) + b + 1)| ≤ ((p : ℝ) + 1 + (q + 1)) * x / 8)
    (t : ℝ) :
    μ {τ | ∃ k k' : ℕ, k ≤ b ∧ k' ≤ b ∧ 55 * x * b + 160 * t * √b <
        |centred (w τ) a l (p + q) (a + (p + k : ℕ)) -
          centred (w τ) a l (p + q) (a + (p + k' : ℕ))|} ≤
      ENNReal.ofReal (2 * Real.exp (-(((p : ℝ) + 1 + (q + 1)) * x ^ 3 / 256)) +
        12 * Real.exp (-t)) := by
  have xa : |x| ≤ 1 / 10 := by rw [abs_of_pos hx.1]; exact hx.2
  have xa' : |-x| ≤ 1 / 10 := by rwa [abs_neg]
  have l₁ := labelRatio_mem xa
  have k₁ := keepRatio_mem xa
  have l₂ := labelRatio_mem xa'
  have k₂ := keepRatio_mem xa'
  have m₁ := abs_le.1 (mean_near xa)
  have m₂ := abs_le.1 (mean_near xa')
  rw [abs_neg] at m₂
  rw [abs_of_pos hx.1] at m₁ m₂
  let E₁ : Set (ℕ → ℕ → ℕ) := {c | ∃ k k', k ≤ k' ∧ k' ≤ b ∧ ends p q c k' - ends p q c k <
    ((k' : ℝ) - k) * (mean (labelRatio x) - mean (keepRatio x)) - 160 * t * √b}
  let E₂ : Set (ℕ → ℕ → ℕ) := {c | ∃ k k', k ≤ k' ∧ k' ≤ b ∧
    ((k' : ℝ) - k) * (mean (labelRatio (-x)) - mean (keepRatio (-x))) + 160 * t * √b <
      ends p q c k' - ends p q c k}
  set ε : ℝ := Real.exp (-(((p : ℝ) + 1 + (q + 1)) * x ^ 3 / 256)) with hε
  have ε₀ : 0 < ε := Real.exp_pos _
  have low : μ {τ | boxCells (m := p + b) (n := q) (boxOf (w τ) a l) ∈ E₁} ≤
      ENNReal.ofReal ε + ENNReal.ofReal (6 * Real.exp (-t)) := by
    rw [transfer hw a l l₁ k₁]
    have g := gain_tail (m := p + b) (n := q) (p := p + 1) (q := q + 1) ⟨l₁.1, (ratios_le xa).1⟩
      ⟨k₁.1, (ratios_le xa).2⟩ (by omega) hb1 (by omega) le_rfl t
    rw [ratio_mul] at g
    refine g.trans (add_le_add ?_ le_rfl)
    have e := exit_bottom (m := p + b) (n := q) (m' := p + b) (n' := q - b) le_rfl
      (Nat.sub_le _ _) hx (by
        push_cast [Nat.cast_sub hb]
        rw [show (p : ℝ) + b + 1 + (q - b + 1) = p + 1 + (q + 1) by ring]
        exact h₂)
    push_cast [Nat.cast_sub hb] at e
    rw [show (p : ℝ) + b + 1 + (q - b + 1) = p + 1 + (q + 1) by ring] at e
    rw [show p + 1 + b = p + b + 1 by omega, show q + 1 - b = q - b + 1 by omega]
    exact e
  have high : μ {τ | boxCells (m := p + b) (n := q) (boxOf (w τ) a l) ∈ E₂} ≤
      ENNReal.ofReal ε + ENNReal.ofReal (6 * Real.exp (-t)) := by
    rw [transfer hw a l l₂ k₂]
    have g := gain_tail (m := q) (n := p + b) (p := q + 1 - b) (q := p + 1 + b)
      ⟨k₂.1, (ratios_le xa').2⟩ ⟨l₂.1, (ratios_le xa').1⟩ (by omega) hb1 (by omega) (by omega) t
    rw [mul_comm (keepRatio (-x)), ratio_mul,
      ← flip_law (m := p + b) (n := q) ⟨l₂.1.le, l₂.2⟩ ⟨k₂.1.le, k₂.2⟩ (by norm_num),
      Measure.map_apply (measurable_of_countable _) (to_countable _).measurableSet,
      Measure.map_apply (measurable_of_countable _) (to_countable _).measurableSet] at g
    refine le_trans (measure_mono ?_) (g.trans (add_le_add ?_ le_rfl))
    · rintro y ⟨k, k', hk, hk', h⟩
      refine ⟨b - k', b - k, by omega, by omega, ?_⟩
      have gr (k : ℕ) (hk : k ≤ b) : (grow (cellsOf (flip y)) (q + 1 - b + (b - k))
          (p + 1 + b - (b - k)) : ℝ) = ends p q (cellsOf y) k := by
        have := grow_flip (cellsOf y) (p + 1 + k) (q + 1 - k)
        rw [show q + 1 - b + (b - k) = q + 1 - k by omega,
          show p + 1 + b - (b - k) = p + 1 + k by omega]
        unfold ends
        exact_mod_cast this
      rw [gr k (by omega), gr k' hk', Nat.cast_sub hk', Nat.cast_sub (hk.trans hk')]
      have h : ((k' : ℝ) - k) * (mean (labelRatio (-x)) - mean (keepRatio (-x))) +
        160 * t * √b < ends p q (cellsOf y) k' - ends p q (cellsOf y) k := h
      linarith
    · refine le_trans (le_of_eq ?_) (exit_left (m := p + b) (n := q) (m' := p) (n' := q)
        (by omega) le_rfl hx h₁)
      congr 1; ext y
      simp only [mem_preimage, mem_ofPred_eq, noBot_flip, noLeft_flip, height_flip]
      rw [show p + 1 + b - b = p + 1 by omega, show q + 1 - b + b = q + 1 by omega]
  have fin : ENNReal.ofReal (2 * ε + 12 * Real.exp (-t)) =
      (ENNReal.ofReal ε + ENNReal.ofReal (6 * Real.exp (-t))) +
        (ENNReal.ofReal ε + ENNReal.ofReal (6 * Real.exp (-t))) := by
    have := Real.exp_pos (-t)
    rw [← ENNReal.ofReal_add ε₀.le (by positivity), ← ENNReal.ofReal_add (by positivity)
      (by positivity)]
    congr 1; ring
  rw [fin]
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans (add_le_add low high))
  -- ordered pairs suffice
  have key (τ : T) (k k' : ℕ) (hk : k ≤ k') (hk' : k' ≤ b) (h : 55 * x * b + 160 * t * √b <
      |centred (w τ) a l (p + q) (a + (p + k : ℕ)) -
        centred (w τ) a l (p + q) (a + (p + k' : ℕ))|) :
      boxCells (m := p + b) (n := q) (boxOf (w τ) a l) ∈ E₁ ∨
        boxCells (m := p + b) (n := q) (boxOf (w τ) a l) ∈ E₂ := by
    rw [centred_ends (w τ) a l hb (hk.trans hk'), centred_ends (w τ) a l hb hk'] at h
    set c := boxCells (m := p + b) (n := q) (boxOf (w τ) a l)
    have kr : (k : ℝ) ≤ k' := by exact_mod_cast hk
    have kb : (k' : ℝ) - k ≤ b := by
      have : (k' : ℝ) ≤ b := by exact_mod_cast hk'
      linarith [k.cast_nonneg (α := ℝ)]
    have d₀ : 0 ≤ (k' : ℝ) - k := by linarith
    have xb := mul_le_mul_of_nonneg_left kb (by linarith [hx.1] : 0 ≤ 55 * x)
    have a₁ := mul_le_mul_of_nonneg_left m₁.1 d₀
    have a₂ := mul_le_mul_of_nonneg_left m₂.2 d₀
    rcases lt_abs.1 h with h | h
    · refine .inl ⟨k, k', hk, hk', ?_⟩
      linarith
    · refine .inr ⟨k, k', hk, hk', ?_⟩
      linarith
  rintro τ ⟨k, k', hk, hk', h⟩
  rcases le_total k k' with o | o
  · exact key τ k k' o hk' h
  · exact key τ k' k o hk (by rwa [abs_sub_comm])

lemma grow_right (c : ℕ → ℕ → ℕ) (p q : ℕ) : grow c p q ≤ grow c (p + 1) q := by
  rcases q with _ | q
  · rw [grow_zero]; exact Nat.zero_le _
  · rw [grow_step]; omega

lemma grow_up (c : ℕ → ℕ → ℕ) (p q : ℕ) : grow c p q ≤ grow c p (q + 1) := by
  rcases p with _ | p
  · rw [grow_left]; exact Nat.zero_le _
  · rw [grow_step]; omega

/-- The oscillation at a level above a multiple of L. -/
theorem large_osc {T : Type} [MeasurableSpace T] {μ : Measure T} [IsProbabilityMeasure μ]
    {w : T → Weights} (hw : FairWeights μ w) (a l : ℤ) {p q b : ℕ} (hb : b ≤ q) (u : ℝ) :
    μ {τ | ∃ k k' : ℕ, k ≤ b ∧ k' ≤ b ∧ 5 * ((p : ℝ) + b + 1 + (q + 1)) + 20 * u + b <
        |centred (w τ) a l (p + q) (a + (p + k : ℕ)) -
          centred (w τ) a l (p + q) (a + (p + k' : ℕ))|} ≤
      ENNReal.ofReal (Real.exp (-u)) := by
  have l₁ := labelRatio_mem (x := 1 / 20) (by rw [abs_of_pos] <;> norm_num)
  have k₁ := keepRatio_mem (x := 0) (by norm_num)
  have bt := box_tail (m := p + b) (n := q) u
  let E : Set (ℕ → ℕ → ℕ) := {c | 5 * (((p + b : ℕ) : ℝ) + 1 + (q + 1)) + 20 * u ≤
    grow c (p + b + 1) (q + 1)}
  have tr := transfer (m := p + b) (n := q) hw a l l₁ k₁ E
  refine (measure_mono ?_).trans (tr.trans_le bt)
  rintro τ ⟨k, k', hk, hk', h⟩
  rw [centred_ends (w τ) a l hb hk, centred_ends (w τ) a l hb hk'] at h
  set c := boxCells (m := p + b) (n := q) (boxOf (w τ) a l)
  have top (k : ℕ) (hk : k ≤ b) : ends p q c k ≤ grow c (p + b + 1) (q + 1) := by
    have m₁ : Monotone fun p' => grow c p' (q + 1 - k) := monotone_nat_of_le_succ fun p' =>
      grow_right c p' _
    have m₂ : Monotone fun q' => grow c (p + b + 1) q' := monotone_nat_of_le_succ fun q' =>
      grow_up c _ q'
    have := (m₁ (by omega : p + 1 + k ≤ p + b + 1)).trans (m₂ (Nat.sub_le (q + 1) k))
    unfold ends
    exact_mod_cast this
  have low (k : ℕ) : 0 ≤ ends p q c k := Nat.cast_nonneg _
  have r (k : ℕ) (hk : k ≤ b) : (0 : ℝ) ≤ k ∧ (k : ℝ) ≤ b :=
    ⟨by positivity, by exact_mod_cast hk⟩
  change 5 * (((p + b : ℕ) : ℝ) + 1 + (q + 1)) + 20 * u ≤ _
  push_cast
  rcases lt_abs.1 h with h | h
  · linarith [top k hk, low k', (r k hk).1, (r k' hk').2]
  · linarith [top k' hk', low k, (r k' hk').1, (r k hk).2]

/-- **The modulus in a cone**, for one start and b consecutive ends. -/
theorem endsInCone : EndsInCone := by
  refine ⟨6000000, 1 / 10000, by norm_num, by norm_num, ?_⟩
  intro T _ μ _ w hw l a e L b J u hL hb1 hbL hJ hu ho hδ
  have L1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  set Y : ℝ := (L : ℝ) ^ (1 / 3 : ℝ) with hY
  have Y1 : 1 ≤ Y := Real.one_le_rpow L1 (by norm_num)
  have Y0 : 0 < Y := by linarith
  have eL : (L : ℝ) = Y ^ 3 := by
    rw [hY, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have eV : (L : ℝ) ^ (2 / 3 : ℝ) = Y ^ 2 := by
    rw [hY, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  rw [eV] at hbL hδ
  rw [offset, eV, abs_div, abs_of_pos (by positivity : 0 < Y ^ 2),
    div_le_iff₀ (by positivity)] at ho
  have JY : 10000 * J ≤ Y := by
    rw [eL] at hδ
    have : 0 < Y ^ 2 := by positivity
    have h : (10000 * J) * Y ^ 2 ≤ Y * Y ^ 2 := by nlinarith
    exact le_of_mul_le_mul_right h this
  have Y2 : 1 ≤ Y ^ 2 := one_le_pow₀ Y1
  have JY2 : Y ^ 2 ≤ J * Y ^ 2 := by nlinarith
  have JL : 10000 * (J * Y ^ 2) ≤ L := by linarith
  have ho := abs_le.1 ho
  -- the ends in the rectangle
  have pe : a ≤ e := by
    have : (a : ℝ) ≤ e := by linarith [ho.1]
    exact_mod_cast this
  obtain ⟨p, hp⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 pe)
  have hp : e = a + p := by omega
  have pr : (e : ℝ) - a = p := by rw [hp]; push_cast; ring
  rw [pr] at ho
  have pb : p + b ≤ L := by
    have : (p : ℝ) + b ≤ L := by linarith [ho.2]
    exact_mod_cast this
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le (show p ≤ L by omega)
  have hb : b ≤ q := by omega
  push_cast at ho eL JL
  have b0 : (1 : ℝ) ≤ b := by exact_mod_cast hb1
  have r1 : 1 ≤ √(b : ℝ) := Real.one_le_sqrt.2 b0
  have r2 : √(b : ℝ) ^ 2 = b := Real.sq_sqrt (by linarith)
  have rY : √(b : ℝ) ≤ Y := by
    rw [Real.sqrt_le_left Y0.le]; exact hbL
  have Ju : 1 ≤ J + u := by linarith
  have reduce {X : ℝ} (hX : X ≤ 6000000 * (J + u) * √(b : ℝ)) :
      {τ | ∃ j j' : ℤ, Reach a (p + q) j ∧ Reach a (p + q) j' ∧ j ∈ Icc e (e + b) ∧
        j' ∈ Icc e (e + b) ∧ 6000000 * (J + u) * √(b : ℝ) <
          |centred (w τ) a l (p + q) j - centred (w τ) a l (p + q) j'|} ⊆
      {τ | ∃ k k' : ℕ, k ≤ b ∧ k' ≤ b ∧ X <
        |centred (w τ) a l (p + q) (a + (p + k : ℕ)) -
          centred (w τ) a l (p + q) (a + (p + k' : ℕ))|} := by
    rintro τ ⟨j, j', -, -, hj, hj', h⟩
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hj.1)
    obtain ⟨k', hk'⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hj'.1)
    have e₁ : j = a + (p + k : ℕ) := by push_cast; omega
    have e₂ : j' = a + (p + k' : ℕ) := by push_cast; omega
    refine ⟨k, k', by have := hj.2; omega, by have := hj'.2; omega, ?_⟩
    rw [← e₁, ← e₂]
    exact hX.trans_lt h
  have ex := Real.exp_pos (-u)
  rcases le_or_gt (256000 * u) ((p : ℝ) + q) with small | large
  · -- the parameter
    have su : 1 ≤ √u := Real.one_le_sqrt.2 hu
    have su2 : √u ^ 2 = u := Real.sq_sqrt (by linarith)
    have suu : √u ≤ u := by nlinarith
    set z : ℝ := 400 * (J + √u) / Y with hz
    have z0 : 0 < z := by positivity
    have zY : z * Y = 400 * (J + √u) := by rw [hz, div_mul_cancel₀ _ Y0.ne']
    set x : ℝ := min z (1 / 10) with hx
    have x0 : 0 < x := lt_min z0 (by norm_num)
    have x1 : x ≤ 1 / 10 := min_le_right _ _
    have xz : x ≤ z := min_le_left _ _
    have big : 336 * J ≤ Y * x := by
      rcases min_choice z (1 / 10) with h | h <;> rw [hx, h]
      · rw [mul_comm Y, zY]; linarith
      · linarith
    have big' : 42 * (J * Y ^ 2) ≤ ((p : ℝ) + q) * x / 8 := by
      rw [eL]
      have := mul_le_mul_of_nonneg_right big (by positivity : 0 ≤ Y ^ 2)
      have e : Y ^ 3 * x = Y * x * Y ^ 2 := by ring
      rw [e]; linarith
    have cost : u ≤ ((p : ℝ) + 1 + (q + 1)) * x ^ 3 / 256 := by
      have x3 : 0 < x ^ 3 := by positivity
      have : u ≤ ((p : ℝ) + q) * x ^ 3 / 256 := by
        rcases min_choice z (1 / 10) with h | h <;> rw [hx, h]
        · have e : ((p : ℝ) + q) * z ^ 3 = (z * Y) ^ 3 := by rw [eL]; ring
          rw [e, zY]
          have c₁ : √u ≤ J + √u := by linarith
          have c₂ : √u ^ 3 ≤ (J + √u) ^ 3 := pow_le_pow_left₀ (by linarith) c₁ 3
          have c₃ : √u ^ 2 ≤ √u ^ 3 := pow_le_pow_right₀ su (by norm_num)
          rw [mul_pow]
          linarith
        · linarith
      linarith
    have s₁ := cross_osc hw a l (p := p) (q := q) hb1 hb ⟨x0, x1⟩
      (by
        refine le_trans (abs_le.2 ⟨?_, ?_⟩) (big'.trans (by linarith)) <;>
        linarith [ho.1, ho.2])
      (by
        refine le_trans (abs_le.2 ⟨?_, ?_⟩) (big'.trans (by linarith)) <;>
        linarith [ho.1, ho.2]) u
    refine (measure_mono (reduce ?_)).trans (s₁.trans (ENNReal.ofReal_le_ofReal ?_))
    · -- the drift
      have d₁ : x * b ≤ 400 * (J + u) * √(b : ℝ) := by
        have h₁ : x * √(b : ℝ) ≤ z * Y := mul_le_mul xz rY (by linarith) z0.le
        rw [zY] at h₁
        have h₂ : x * √(b : ℝ) ≤ 400 * (J + u) := by linarith
        have h₃ := mul_le_mul_of_nonneg_right h₂ (by linarith : 0 ≤ √(b : ℝ))
        have e : x * b = x * √(b : ℝ) * √(b : ℝ) := by rw [mul_assoc, ← sq, r2]
        rw [e]; exact h₃
      have d₂ : u * √(b : ℝ) ≤ (J + u) * √(b : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      have d₃ : 0 ≤ (J + u) * √(b : ℝ) := by positivity
      linarith
    · have := Real.exp_le_exp.2 (neg_le_neg cost)
      linarith
  · refine (measure_mono (reduce ?_)).trans ((large_osc hw a l (p := p) (q := q) hb u).trans
      (ENNReal.ofReal_le_ofReal (by linarith)))
    have bL : (p : ℝ) + b ≤ p + q := by
      have : (b : ℝ) ≤ q := by exact_mod_cast hb
      linarith
    have p0 : (0 : ℝ) ≤ p := by positivity
    have h₁ : 5 * ((p : ℝ) + b + 1 + (q + 1)) + 20 * u + b ≤ 6000000 * u := by linarith
    have h₂ : 6000000 * u ≤ 6000000 * (J + u) := by linarith
    have h₃ : 6000000 * (J + u) * 1 ≤ 6000000 * (J + u) * √(b : ℝ) :=
      mul_le_mul_of_nonneg_left r1 (by linarith)
    linarith

end TetrominoDeposition.Goe.GeoTail
