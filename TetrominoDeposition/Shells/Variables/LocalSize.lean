/-
Le Chen. One common parameter for all tests inside a shell. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Variables.CoverReach

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables

/-- A is the reserve for changes of the time scale. The exponent
N is fixed before the allowable rate of growth of the readers. -/
structure Scope (S : Scales) (j N : ℕ) (T A : ℝ) : Prop where
  ht : S.t₀ ≤ T
  ha : 1 ≤ A
  small : T ≤ A^N * radius j
  large : radius j ≤ A^N * T

def demand (S : Scales) (m : ℕ) (T A h : ℝ) :=
  (A * relative T h ^ decayPower S) ^ (m:ℝ)⁻¹

variable {S : Scales} {v : ℝ → ℝ} {T A h u : ℝ} {j m N : ℕ}

lemma Scope.raise (c : Scope S j N T A) {k : ℕ} (h : N ≤ k) : Scope S j k T A := by
  have hT : 0 ≤ T := by
    by_contra! ht
    have := c.large.trans_lt (mul_neg_of_pos_of_neg (pow_pos (zero_lt_one.trans_le c.ha) _) ht)
    exact this.not_ge (radius_pos _).le
  have ha := pow_le_pow_right₀ c.ha h
  exact ⟨c.ht,c.ha,c.small.trans (mul_le_mul_of_nonneg_right ha (radius_pos j).le),
    c.large.trans (mul_le_mul_of_nonneg_right ha hT)⟩

lemma Scope.nonneg (c : Scope S j N T A) (s : S.Physical v) :
    0 < T ∧ 0 < A := ⟨s.t₀_pos.trans_le c.ht,zero_lt_one.trans_le c.ha⟩

lemma demand_ge (s : S.Physical v) (c : Scope S j N T A) (m : ℕ) (hh : h ≤ T) :
    1 ≤ demand S m T A h :=
  Real.one_le_rpow (one_le_mul_of_one_le_of_one_le c.ha
    (Real.one_le_rpow (relative_ge s c.ht hh) s.decay_pos.le)) (by positivity)

lemma demand_pow (s : S.Physical v) (c : Scope S j N T A)
    (hm : 1 ≤ m) (hh : h ≤ T) :
    demand S m T A h ^ m = A * relative T h ^ decayPower S :=
  Real.rpow_inv_natCast_pow (zero_le_one.trans (one_le_mul_of_one_le_of_one_le c.ha
    (Real.one_le_rpow (relative_ge s c.ht hh) s.decay_pos.le))) (by omega)

lemma demand_mono (s : S.Physical v) (c : Scope S j N T A)
    (m : ℕ) (hu : h ≤ u) : demand S m T A u ≤ demand S m T A h := by
  obtain ⟨ht,ha⟩ := c.nonneg s
  unfold demand relative
  exact Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_left ht.le (by positivity)
      (max_le_max le_rfl hu)) s.decay_pos.le) ha.le) (by positivity)

lemma demand_dominates (s : S.Physical v) (c : Scope S j N T A)
    (hm : 1 ≤ m) (hN : 1 ≤ decayPower S * (N:ℝ)) (hh : h ≤ T) :
    A^N ≤ demand S m T A h ^ (m*N) ∧
    relative T h ≤ demand S m T A h ^ (m*N) := by
  have hr := relative_ge s c.ht hh
  have hg := Real.one_le_rpow hr s.decay_pos.le
  rw [pow_mul,demand_pow s c hm hh]
  constructor
  · exact pow_le_pow_left₀ (c.nonneg s).2.le (le_mul_of_one_le_right (c.nonneg s).2.le hg) N
  · calc
      _ = relative T h ^ (1:ℝ) := Real.rpow_one _ |>.symm
      _ ≤ relative T h ^ (decayPower S * (N:ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hr hN
      _ ≤ _ := by
        rw [Real.rpow_mul_natCast (zero_le_one.trans hr)]
        exact pow_le_pow_left₀ (zero_le_one.trans hg)
          (le_mul_of_one_le_left (zero_le_one.trans hg) c.ha) N

end TetrominoDeposition.Shells.Variables
