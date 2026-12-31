/-
Le Chen. T4 of the short route, fifteenth part: the lower tail of the passage, for every
length and every reachable end. Away from the ray, and for a large deviation, the event is
empty.
-/
module

public import TetrominoDeposition.Goe.GeoTail.Lower
import Mathlib.Tactic

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Goe.GeoTail

open Geo

variable {m n : ℕ}

/-! ### Arithmetic -/

/-- The scale v / q, for u = v ^ 2 and L = q ^ 3. -/
lemma scale_facts {L q u v : ℝ} (q3 : q ^ 3 = L) (v2 : v ^ 2 = u) (v1 : 1 ≤ v)
    (small : 1000000 * v < q) : 0 < v / q ∧ v / q ≤ 1 / 1000000 ∧
      u ≤ (L + 2) * (v / q) ^ 3 ∧ (L + 2) * (v / q) ^ 2 ≤ 3 * (u * q) := by
  have q0 : 0 < q := by linarith
  have L1 : 1 ≤ L := by rw [← q3]; exact one_le_pow₀ (by linarith)
  have s0 : 0 < v / q := by positivity
  have e3 : L * (v / q) ^ 3 = v ^ 3 := by rw [← q3]; field_simp
  have e2 : L * (v / q) ^ 2 = u * q := by rw [← q3, ← v2]; field_simp
  have cube : u ≤ v ^ 3 := by rw [← v2]; exact pow_le_pow_right₀ v1 (by norm_num)
  refine ⟨s0, by rw [div_le_iff₀ q0]; linarith, ?_, ?_⟩
  · have := pow_pos s0 3
    linarith
  · have := mul_le_mul_of_nonneg_right (by linarith : L + 2 ≤ 3 * L) (sq_nonneg (v / q))
    linarith

/-- Away from the ray the quadratic term is of the order of the length. -/
lemma off_ray {m n L O : ℝ} (Ls : L = m + n) (L6 : 1000000 ≤ L) (OL : O * L = (3 * m - L) ^ 2)
    (off : (m + 1 + (n + 1)) / 40 < |6 * (n + 1) - 12 * (m + 1)|) : L / 90000 ≤ O := by
  have e : 6 * (n + 1) - 12 * (m + 1) = -(6 * (3 * m - L) + 6) := by rw [Ls]; ring
  have t := abs_add_le (6 * (3 * m - L)) 6
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)] at t
  rw [e, abs_neg] at off
  have d : L / 300 ≤ |3 * m - L| := by linarith
  have f := pow_le_pow_left₀ (by linarith) d 2
  rw [sq_abs, ← OL] at f
  refine le_of_mul_le_mul_right ?_ (by linarith : 0 < L)
  calc L / 90000 * L = (L / 300) ^ 2 := by ring
    _ ≤ _ := f

/-- The centring of the slope at the best parameter. -/
lemma centre_le {m n L O Z : ℝ} (Ls : L = m + n) (L6 : 1000000 ≤ L)
    (O0 : 0 ≤ O) (OL : O * L = (3 * m - L) ^ 2)
    (sz : 3 * (m + 1) + 2 * (n + 1) -
      2 * (6 * (n + 1) - 12 * (m + 1)) ^ 2 / (m + 1 + (n + 1)) ≤ Z) :
    2 * L + m - 144 * O - 139 ≤ Z := by
  have e : 6 * (n + 1) - 12 * (m + 1) = -(6 * (3 * m - L) + 6) := by rw [Ls]; ring
  have k : m + 1 + (n + 1) = L + 2 := by rw [Ls]; ring
  have f : 2 * (6 * (n + 1) - 12 * (m + 1)) ^ 2 / (m + 1 + (n + 1)) ≤ 144 * O + 144 := by
    rw [k, div_le_iff₀ (by linarith), e]
    have a : 2 * (-(6 * (3 * m - L) + 6)) ^ 2 ≤ 144 * (3 * m - L) ^ 2 + 144 := by
      nlinarith [sq_nonneg (3 * m - L - 1)]
    rw [← OL] at a
    linarith
  linarith

/-! ### The lower tail of the passage -/

/-- The tail of one weight. -/
lemma weight_tail {u : ℝ} : geo (1 / 2) {k | 2 * u ≤ (k : ℝ)} ≤
    3 * ENNReal.ofReal (Real.exp (-u)) := by
  have half : Real.exp (1 / 2) ≤ 5 / 3 := by
    have a : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_natCast_mul]; norm_num
    have b := Real.exp_one_lt_d9
    nlinarith [Real.exp_pos (1 / 2)]
  have mom := geo_moment (s := 1 / 2) (t := Real.exp (1 / 2)) (by norm_num) (by norm_num)
    (Real.exp_pos _).le (by linarith)
  have mk := mul_meas_ge_le_lintegral (μ := geo (1 / 2))
    (f := fun k => ENNReal.ofReal (Real.exp (1 / 2) ^ k)) (measurable_of_countable _)
    (ENNReal.ofReal (Real.exp u))
  rw [mom] at mk
  have sub : geo (1 / 2) {k | 2 * u ≤ (k : ℝ)} ≤ geo (1 / 2) {k | ENNReal.ofReal (Real.exp u) ≤
      ENNReal.ofReal (Real.exp (1 / 2) ^ k)} := measure_mono fun k (hk : 2 * u ≤ (k : ℝ)) => by
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← Real.exp_natCast_mul]
    exact Real.exp_le_exp.2 (by linarith)
  refine sub.trans ?_
  have E0 : ENNReal.ofReal (Real.exp u) ≠ 0 := by simpa using Real.exp_pos _
  refine (ENNReal.mul_le_mul_iff_right E0 ENNReal.ofReal_ne_top).1 (mk.trans ?_)
  rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by simp, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  have c : Real.exp u * (3 * Real.exp (-u)) = 3 := by
    rw [show Real.exp u * (3 * Real.exp (-u)) = 3 * (Real.exp u * Real.exp (-u)) by ring,
      ← Real.exp_add]
    simp
  rw [c, div_le_iff₀ (by linarith)]
  linarith

/-- **The lower tail**, for every length and every reachable end. -/
theorem lower_tail {T : Type} [MeasurableSpace T] {μ : Measure T} [IsProbabilityMeasure μ]
    {w : T → Weights} (hw : FairWeights μ w) (i l : ℤ) (hL : 1 ≤ m + n) {u : ℝ} (u1 : 1 ≤ u) :
    μ {τ | (passage (w τ) i l (m + n) (i + m) : ℝ) ≤ 2 * ((m + n : ℕ) : ℝ) + m - 10000000000000 *
        ((3 * m - ((m + n : ℕ) : ℝ)) ^ 2 / ((m + n : ℕ) : ℝ) +
          u * ((m + n : ℕ) : ℝ) ^ (1 / 3 : ℝ))} ≤
      ENNReal.ofReal (10000000000000 * Real.exp (-u)) := by
  obtain ⟨L, hLd⟩ : ∃ L : ℝ, L = ((m + n : ℕ) : ℝ) := ⟨_, rfl⟩
  rw [← hLd]
  have L1 : 1 ≤ L := by rw [hLd]; exact_mod_cast hL
  have Ls : L = m + n := by rw [hLd]; push_cast; ring
  have L0 : 0 < L := by linarith
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = L ^ (1 / 3 : ℝ) := ⟨_, rfl⟩
  rw [← hq]
  have q1 : 1 ≤ q := by rw [hq]; exact Real.one_le_rpow L1 (by norm_num)
  have q3 : q ^ 3 = L := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul L0.le]; norm_num
  obtain ⟨O, hO⟩ : ∃ O : ℝ, O = (3 * m - L) ^ 2 / L := ⟨_, rfl⟩
  rw [← hO]
  have O0 : 0 ≤ O := by rw [hO]; positivity
  have OL : O * L = (3 * m - L) ^ 2 := by rw [hO]; field_simp
  have uq : 1 ≤ u * q := by nlinarith
  -- an empty event
  have empty (h : 4 * L ≤ 10000000000000 * (O + u * q)) :
      μ {τ | (passage (w τ) i l (m + n) (i + m) : ℝ) ≤
        2 * L + m - 10000000000000 * (O + u * q)} ≤
        ENNReal.ofReal (10000000000000 * Real.exp (-u)) := by
    have : {τ | (passage (w τ) i l (m + n) (i + m) : ℝ) ≤
        2 * L + m - 10000000000000 * (O + u * q)} = ∅ := by
      refine eq_empty_of_forall_notMem fun τ (hτ : (_ : ℝ) ≤ _) => ?_
      have : (0 : ℝ) ≤ passage (w τ) i l (m + n) (i + m) := Nat.cast_nonneg _
      linarith
    rw [this, measure_empty]
    exact zero_le
  -- the scale
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = Real.sqrt u := ⟨_, rfl⟩
  have v2 : v ^ 2 = u := by rw [hv]; exact Real.sq_sqrt (by linarith)
  have v1 : 1 ≤ v := by rw [hv]; exact Real.one_le_sqrt.2 u1
  rcases le_or_gt q (1000000 * v) with big | small
  · refine empty ?_
    have a : q ^ 2 ≤ 1000000000000 * u := by rw [← v2]; nlinarith
    have b := mul_le_mul_of_nonneg_right a (by linarith : 0 ≤ q)
    have c : q ^ 2 * q = L := by rw [← q3]; ring
    rw [c] at b
    linarith
  have q6 : 1000000 ≤ q := by linarith
  have L6 : 1000000 ≤ L := by
    rw [← q3]; nlinarith [sq_nonneg q, mul_le_mul q6 q6 (by norm_num) (by linarith)]
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = (m + 1) + (n + 1) := ⟨_, rfl⟩
  have SL : S = L + 2 := by rw [hS, Ls]; ring
  rcases le_or_gt |6 * ((n : ℝ) + 1) - 12 * (m + 1)| (((m : ℝ) + 1 + (n + 1)) / 40) with ray | off
  swap
  · have := off_ray Ls L6 OL off
    exact empty (by linarith)
  -- the parameter
  obtain ⟨z, hz, cz, sz⟩ := best_exists (m := (m : ℝ) + 1) (n := (n : ℝ) + 1) (by positivity)
    (by positivity) (by positivity) ray
  obtain ⟨r1, r2⟩ := abs_le.1 ray
  obtain ⟨s0, s1, S3, S2⟩ := scale_facts q3 v2 v1 small
  rw [← SL] at S3 S2
  have main := lower_scale (m := m) (n := n) hS hz cz s0 s1 (by linarith) (by linarith)
    (by linarith)
  have main' := main.trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal
    (Real.exp_le_exp.2 (neg_le_neg S3))) 9)
  -- the centring
  have centre := centre_le Ls L6 O0 OL sz
  -- one weight
  have : IsProbabilityMeasure (geo (1 / 2)) := geo_prob (by norm_num) (by norm_num)
  have one : (Measure.pi fun _ : Fin (m + 1) × Fin (n + 1) => geo (1 / 2))
      {v | 2 * u ≤ ((v (0, 0) : ℕ) : ℝ)} ≤ 3 * ENNReal.ofReal (Real.exp (-u)) := by
    refine le_trans (le_of_eq ?_) weight_tail
    exact (measurePreserving_eval (fun _ : Fin (m + 1) × Fin (n + 1) => geo (1 / 2))
      (0, 0)).measure_preimage
        (to_countable {k : ℕ | 2 * u ≤ (k : ℝ)}).measurableSet.nullMeasurableSet
  have mw : Measurable fun τ => boxOf (m := m) (n := n) (w τ) i l :=
    measurable_pi_iff.2 fun s => (measurable_pi_apply _).comp hw.measurable
  have lawm (A : Set (Fin (m + 1) × Fin (n + 1) → ℕ)) :
      μ ((fun τ => boxOf (m := m) (n := n) (w τ) i l) ⁻¹' A) =
        (Measure.pi fun _ => geo (1 / 2)) A := by
    rw [← box_law hw i l, Measure.map_apply mw (to_countable A).measurableSet]
  rw [← lawm] at main' one
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans ((add_le_add main' one).trans ?_))
  · intro τ (hτ : (_ : ℝ) ≤ _)
    rcases le_or_gt (2 * u) ((w τ (i, l) : ℕ) : ℝ) with c | c
    · refine Or.inr ?_
      change 2 * u ≤ ((boxOf (m := m) (n := n) (w τ) i l (0, 0) : ℕ) : ℝ)
      simpa [boxOf] using c
    · refine Or.inl ?_
      change ((boxGrow (m := m) (n := n) (boxOf (w τ) i l) : ℕ) : ℝ) ≤ _
      rw [← passage_box]
      push_cast
      have : u ≤ u * q := by nlinarith
      linarith
  · rw [← add_mul, show (9 + 3 : ℝ≥0∞) = ENNReal.ofReal 12 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (by norm_num) (Real.exp_pos _).le)

end TetrominoDeposition.Goe.GeoTail
