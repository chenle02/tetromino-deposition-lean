/- Le Chen. Moving starts from moving ends in the cone. The passage omits its starting
weight, so a half turn leaves one endpoint correction. -/
module

public import TetrominoDeposition.Goe.GeoConeEnds
import TetrominoDeposition.Goe.GeoTail.Exit
import TetrominoDeposition.Goe.GeoTail.Upper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Goe.Geo

open GeoTail

variable {T : Type} [MeasurableSpace T] {μ : Measure T} {w : T → Weights}

private def halfTurn (v : Weights) (z : ℤ × ℤ) : ℕ := v (-z)

private lemma fair_turn (hw : FairWeights μ w) : FairWeights μ (fun τ => halfTurn (w τ)) where
  measurable := Measurable.of_eval fun z => hw.measurable.eval (a := -z)
  law z := hw.law (-z)
  independent := hw.independent.precomp (g := fun z : ℤ × ℤ => -z) neg_injective

/-- Counting both endpoints makes the half turn exact, including on the two boundary rays. -/
private lemma centred_turn (v : Weights) {i e : ℤ} (l : ℤ) {L : ℕ} (hi : Reach i L e) :
    centred v i l L e + v (i, l) =
      centred (halfTurn v) (-e) (-(l + L)) L (-i) + v (e, l + L) := by
  obtain ⟨hi, he⟩ := hi
  let p := (e - i).toNat
  let q := L - p
  have h : p + q = L := by omega
  have f := passage_grow v i l L p q h
  have g := passage_grow (halfTurn v) (-e) (-(l + L)) L p q h
  rw [show i + (p : ℤ) = e by omega, ← grow_rev] at f
  rw [show -e + (p : ℤ) = -i by omega,
    show halfTurn v (-e, -(l + L)) = v (e, l + L) by simp [halfTurn]] at g
  have same : grow (rev (p + 1) (q + 1) (seen v i l)) (p + 1) (q + 1) =
      grow (seen (halfTurn v) (-e) (-(l + L))) (p + 1) (q + 1) := by
    refine grow_congr (m := p) (n := q) (fun a b ha hb => ?_) _ _ le_rfl le_rfl
    simp only [rev, seen, halfTurn]
    apply congrArg v
    apply Prod.ext <;> simp <;> omega
  have eq := congrArg (Nat.cast : ℕ → ℝ) (f.trans (same.trans g.symm))
  unfold centred
  push_cast at eq ⊢
  linarith

private def weightScale : ℝ := 3 / Real.log (3 / 2)

private lemma weightScale_pos : 0 < weightScale :=
  div_pos (by norm_num) (Real.log_pos (by norm_num))

/-- Apply the geometric moment at 3/2 to one starting weight. -/
private lemma one_weight (hw : FairWeights μ w) (z : ℤ × ℤ) (t : ℝ) :
    μ {τ | weightScale * t < (w τ z : ℝ)} ≤ ENNReal.ofReal (2 * Real.exp (-(3 * t))) := by
  rw [(hw.law z).measure_eq (p := fun k => weightScale * t < (k : ℝ))
    (Set.to_countable _).measurableSet, geometric_eq_geo]
  have mk := mul_meas_ge_le_lintegral (μ := geo (1 / 2))
    (f := fun k => ENNReal.ofReal ((3 / 2 : ℝ) ^ k))
    (measurable_of_countable _) (ENNReal.ofReal (Real.exp (3 * t)))
  rw [geo_moment (by norm_num) (by norm_num) (by norm_num) (by norm_num)] at mk
  have pos : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  have sub : {k : ℕ | weightScale * t < (k : ℝ)} ⊆
      {k : ℕ | ENNReal.ofReal (Real.exp (3 * t)) ≤ ENNReal.ofReal ((3 / 2 : ℝ) ^ k)} := by
    intro k hk
    apply ENNReal.ofReal_le_ofReal
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 3 / 2), ← Real.exp_natCast_mul]
    apply Real.exp_le_exp.mpr
    change 3 / Real.log (3 / 2) * t < (k : ℝ) at hk
    rw [div_mul_eq_mul_div] at hk
    exact ((div_lt_iff₀ pos).mp hk).le
  refine (measure_mono sub).trans ?_
  have nz : ENNReal.ofReal (Real.exp (3 * t)) ≠ 0 := by simpa using Real.exp_pos _
  refine (ENNReal.mul_le_mul_iff_right nz ENNReal.ofReal_ne_top).mp (mk.trans ?_)
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_left_comm, ← Real.exp_add]
  norm_num

private lemma start_weights (hw : FairWeights μ w) (a l : ℤ) {b : ℕ} (hb : 1 ≤ b)
    {u : ℝ} (hu : 1 ≤ u) :
    μ {τ | ∃ i ∈ Icc a (a + b), weightScale * (u * √b) < (w τ (i, l) : ℝ)} ≤
      ENNReal.ofReal (2 * Real.exp (-u)) := by
  let F := Finset.Icc a (a + b)
  let E := fun i : ℤ => {τ | weightScale * (u * √b) < (w τ (i, l) : ℝ)}
  have sub : {τ | ∃ i ∈ Icc a (a + b), weightScale * (u * √b) < (w τ (i, l) : ℝ)} ⊆
      ⋃ i ∈ F, E i := by
    rintro τ ⟨i, hi, ht⟩
    exact mem_iUnion₂.mpr ⟨i, Finset.mem_Icc.mpr hi, ht⟩
  refine (measure_mono sub).trans ((measure_biUnion_finset_le F E).trans
    ((Finset.sum_le_sum fun i _ => one_weight hw (i, l) (u * √b)).trans ?_))
  have card : F.card = b + 1 := by unfold F; rw [Int.card_Icc]; omega
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), card, Nat.cast_add, Nat.cast_one]
  apply ENNReal.ofReal_le_ofReal
  have hs : 1 ≤ √(b : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hb)
  have size : (b : ℝ) + 1 ≤ Real.exp (√b + √b) := by
    rw [Real.exp_add]
    nlinarith [Real.add_one_le_exp (√b), Real.sq_sqrt (Nat.cast_nonneg b)]
  refine (mul_le_mul_of_nonneg_right size (by positivity)).trans ?_
  rw [mul_left_comm, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
  apply Real.exp_le_exp.mpr
  nlinarith

/-- The left endpoint of the turned interval has moved at most one scaled unit. -/
private lemma turned_offset {a e : ℤ} {L b : ℕ} {J : ℝ} (hL : 1 ≤ L)
    (hb : (b : ℝ) ≤ (L : ℝ) ^ (2 / 3 : ℝ)) (hJ : 1 ≤ J) (ho : |offset a L e| ≤ J) :
    |offset (-e) L (-(a + b))| ≤ 2 * J := by
  have eq : offset (-e) L (-(a + b)) =
      offset a L e - (b : ℝ) / (L : ℝ) ^ (2 / 3 : ℝ) := by
    unfold offset
    push_cast
    ring
  rw [eq]
  refine (abs_sub _ _).trans ((add_le_add ho ?_).trans (show J + 1 ≤ 2 * J by linarith))
  rw [abs_of_nonneg (by positivity)]
  exact (div_le_one (by positivity)).mpr hb

private lemma difference_bound {x x' y y' s s' t A B : ℝ}
    (h : x + s = y + t) (h' : x' + s' = y' + t)
    (hs : s ∈ Icc 0 B) (hs' : s' ∈ Icc 0 B) (hy : |y - y'| ≤ A) :
    |x - x'| ≤ A + B := by
  rw [abs_le] at hy ⊢
  constructor <;> linarith [hs.1, hs.2, hs'.1, hs'.2]

/-- A half turn exchanges the two windows. Halving the cone aperture allows
the shifted interval, and the common terminal weight drops out of the difference. -/
theorem coneModulus_of_ends : EndsInCone → ConeModulus := by
  rintro ⟨C, δ, hC, hδ, ends⟩
  let D := 2 * C + weightScale + 2
  have hK := weightScale_pos
  have hD : C + 2 ≤ D := by unfold D; linarith
  refine ⟨D, δ / 2, by linarith, by positivity, ?_⟩
  intro T _ μ _ w hw l a e L b J u hL hb hsize hJ hu ho hcone
  have hJu : 0 ≤ J + u := by linarith
  have pref : C * Real.exp (-u) ≤ D * Real.exp (-u) :=
    mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  constructor
  · refine (measure_mono ?_).trans
      ((ends T μ w hw l a e L b J u hL hb hsize hJ hu ho (by nlinarith)).trans
        (ENNReal.ofReal_le_ofReal pref))
    rintro τ ⟨j, j', hj, hj', ij, ij', h⟩
    exact ⟨j, j', hj, hj', ij, ij', lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hJu)
        (Real.sqrt_nonneg _)) h⟩
  · have ht := ends T μ _ (fair_turn hw) (-(l + L)) (-e) (-(a + b)) L b (2 * J) u
      hL hb hsize (by linarith) hu (turned_offset hL hsize hJ ho) (by linarith)
    have hwts := start_weights hw a l hb hu
    have bound : C * (2 * J + u) * √b + weightScale * (u * √b) ≤ D * (J + u) * √b := by
      rw [← mul_assoc weightScale, ← add_mul]
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
      unfold D
      nlinarith [mul_nonneg hC.le (show 0 ≤ u by linarith),
        mul_nonneg hK.le (show 0 ≤ J by linarith)]
    refine (measure_mono ?_).trans ((measure_union_le _ _).trans ((add_le_add ht hwts).trans ?_))
    · rintro τ ⟨i, i', hi, hi', ii, ii', big⟩
      apply or_iff_not_imp_right.mpr
      intro good
      have small (j : ℤ) (hj : j ∈ Icc a (a + b)) :
          (w τ (j, l) : ℝ) ∈ Icc 0 (weightScale * (u * √b)) :=
        ⟨Nat.cast_nonneg _, le_of_not_gt fun h => good ⟨j, hj, h⟩⟩
      have reach (j : ℤ) (hj : Reach j L e) : Reach (-e) L (-j) := by
        unfold Reach at hj ⊢
        omega
      have interval (j : ℤ) (hj : j ∈ Icc a (a + b)) :
          -j ∈ Icc (-(a + b)) (-(a + b) + b) := by
        rw [mem_Icc] at hj ⊢
        omega
      refine ⟨-i, -i', reach i hi, reach i' hi', interval i ii, interval i' ii', ?_⟩
      apply lt_of_not_ge
      intro h
      exact big.not_ge ((difference_bound (centred_turn (w τ) l hi) (centred_turn (w τ) l hi')
        (small i ii) (small i' ii') h).trans bound)
    · rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hD (Real.exp_pos _).le)

end TetrominoDeposition.Goe.Geo
