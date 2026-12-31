/-
Le Chen. Rates at zero duration and growth of the physical unit. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Variables.MatchedBridge

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables

open Cell (AxisZ)
variable {X Y : AxisZ} {S : Scales} {F : Shape} {V : ℝ → ℝ}
  {T A R v B₀ ε γ Z C u M h ρ E : ℝ} {j m N : ℕ} {I : Band} {o : ZeroOption}
  {a b : Layer} {p : History} {x y : ℤ}

lemma Scales.Physical.vanish (s : S.Physical V) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ T : ℝ, S.t₀ ≤ T →
      1 ≤ K * S.B T * toll T (decayPower S) 0 ^ 2 := by
  obtain ⟨K,hK,H⟩ := s.frozen_bound
  refine ⟨K,hK,?_⟩
  intro T ht
  have h1 := s.t₀_pos.trans_le ht
  have h := payment h1 zero_le_one (H T 0 ht h1.le)
  rw [mul_one] at h
  exact (one_le_mul_of_one_le_of_one_le (le_max_left _ _)
    (one_le_mul_of_one_le_of_one_le le_rfl
      (Real.one_le_rpow (relative_ge s ht h1.le) s.decay_pos.le))).trans h

lemma zero_charge {K q : ℝ} (s : S.Physical V)
    (ht : S.t₀ ≤ T) (hq : 0 < q)
    (hK : 1 ≤ K * S.B T * toll T (decayPower S) 0 ^ 2)
    (ha : 1 ≤ A) (hk : K ≤ A) (hsa : 2*F.slope+2 ≤ A)
    (hqa : 1/q ≤ A) :
    2*F.slope+2 ≤ A^2 * S.B T * toll T (decayPower S) 0 ^ 2 ∧
    1 ≤ A^2 * S.B T * toll T (decayPower S) 0 ∧
    1 ≤ q*(A^2 * S.B T * toll T (decayPower S) 0) := by
  have h1 := s.t₀_pos.trans_le ht
  have hb := s.pos _ h1
  have ht' := s.t₀_ge.trans ht
  have hh : 0 < A := zero_lt_one.trans_le ha
  have hi := toll_one ht' s.decay_pos h1.le
  have h0 : 0 ≤ toll T (decayPower S) 0 := by unfold toll; positivity
  have h2 := hK.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk hb.le)
    (sq_nonneg _))
  have h3 : A ≤ A^2*S.B T*toll T (decayPower S) 0 ^ 2 := by
    linarith only [mul_le_mul_of_nonneg_left h2 hh.le]
  have h4 := h3.trans (mul_le_mul_of_nonneg_left (by
    rw [pow_two]
    exact mul_le_of_le_one_right h0 hi : toll T (decayPower S) 0 ^ 2 ≤ toll T (decayPower S) 0)
    (by positivity))
  exact ⟨hsa.trans h3,ha.trans h4,(div_le_iff₀' hq).mp (hqa.trans h4)⟩

lemma Scales.Physical.grow (s : S.Physical V) : Tendsto S.B atTop atTop := by
  have hl := tendsto_rpow_atTop s.a_pos
  have h0 := s.t₀_pos
  have h1 := s.pos _ h0
  have h2 := s.R_pos
  have hd : Tendsto (fun t : ℝ => (t/S.t₀)^S.a * S.B S.t₀ / S.R) atTop atTop :=
    ((hl.comp (tendsto_id.atTop_div_const h0)).atTop_mul_const h1).atTop_div_const h2
  refine tendsto_atTop_mono' _ ?_ hd
  filter_upwards [eventually_ge_atTop S.t₀] with t ht
  exact (div_le_iff₀' h2).mpr (s.lowerRatio le_rfl ht)

end TetrominoDeposition.Shells.Variables
