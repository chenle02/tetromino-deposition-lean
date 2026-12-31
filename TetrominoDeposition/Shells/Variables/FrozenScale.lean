/-
Le Chen. One power for the local budget, two for the two time factors. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Variables.ScaleRatios

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables

def decayPower (S : Scales) : ℝ := S.a / 3
def relative (T h : ℝ) := T / max 1 h

lemma relative_ge {S : Scales} {T h : ℝ} {v : ℝ → ℝ} (s : S.Physical v)
    (hT : S.t₀ ≤ T) (hh : h ≤ T) : 1 ≤ relative T h :=
  (one_le_div (by positivity : (0:ℝ) < max 1 h)).mpr (max_le (s.t₀_ge.trans hT) hh)

namespace Scales.Physical
variable {S : Scales} {v : ℝ → ℝ} (s : S.Physical v) {T t h r u : ℝ}
include s

lemma decay_pos : 0 < decayPower S := div_pos s.a_pos (by norm_num)

lemma frozen_height (hT : S.t₀ ≤ T) (hh : h ≤ T) :
    relative T h ^ S.a * S.errB h ≤ S.t₀^S.a * S.R * S.B T := by
  have hp := s.t₀_pos
  have ht := hp.trans_le hT
  have hh' : 0 < max S.t₀ h := hp.trans_le (le_max_left _ _)
  have he : max S.t₀ h ≤ S.t₀ * max 1 h := by
    refine max_le (le_mul_of_one_le_right hp.le (le_max_left _ _)) ?_
    exact (le_max_right 1 h).trans (le_mul_of_one_le_left (by positivity) s.t₀_ge)
  have he' : relative T h ≤ S.t₀ * (T / max S.t₀ h) := by
    unfold relative
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) hh']
    linarith [mul_le_mul_of_nonneg_left he ht.le]
  have h1 := Real.rpow_le_rpow (by unfold relative; positivity) he' s.a_pos.le
  rw [Real.mul_rpow hp.le (by positivity)] at h1
  refine (mul_le_mul_of_nonneg_right h1 (s.errB_pos h).le).trans ?_
  rw [mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (s.lowerRatio (le_max_left _ _) (max_le hT hh))
    (by positivity)

lemma frozen_bound :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ T h : ℝ, S.t₀ ≤ T → h ≤ T →
      relative T h ^ S.a * max 1 (S.errB h) ≤ C * S.B T := by
  let L := 1 + 1 / S.B S.t₀
  have hp := s.t₀_pos
  have hb := s.pos S.t₀ hp
  have hL : 1 ≤ L := le_add_of_nonneg_right (by positivity)
  refine ⟨L*(S.t₀^S.a*S.R),one_le_mul_of_one_le_of_one_le hL
    (one_le_mul_of_one_le_of_one_le (Real.one_le_rpow s.t₀_ge s.a_pos.le) s.R_ge),?_⟩
  intro T h hT hh
  have he := s.errB_pos h
  have hb' : S.B S.t₀ ≤ S.errB h := s.mono (mem_Ioi.mpr hp)
    (mem_Ioi.mpr (hp.trans_le (le_max_left _ _))) (le_max_left _ _)
  have h1 : max 1 (S.errB h) ≤ L * S.errB h := by
    refine max_le ?_ (le_mul_of_one_le_left he.le hL)
    have hdiv : 1 / S.errB h ≤ L :=
      (one_div_le_one_div_of_le hb hb').trans (by unfold L; linarith)
    exact (div_le_iff₀ he).mp hdiv
  refine (mul_le_mul_of_nonneg_left h1 (by unfold relative; have := hp.trans_le hT; positivity)).trans ?_
  rw [mul_left_comm, mul_assoc L]
  exact mul_le_mul_of_nonneg_left (s.frozen_height hT hh) (zero_le_one.trans hL)

end Scales.Physical

lemma payment {S : Scales} {T h A K : ℝ} (ht : 0 < T) (ha : 0 ≤ A)
    (hk : relative T h ^ S.a * max 1 (S.errB h) ≤ K * S.B T) :
    max 1 (S.errB h) * (A * relative T h ^ decayPower S) ≤
      K * S.B T * A * toll T (decayPower S) h ^ 2 := by
  have h0 : 0 < relative T h := by unfold relative; positivity
  have he : toll T (decayPower S) h = (relative T h ^ decayPower S)⁻¹ := by
    rw [toll,relative,← Real.inv_rpow (by positivity),inv_div]
  have ha' : S.a = decayPower S + decayPower S + decayPower S := by unfold decayPower; ring
  rw [ha',Real.rpow_add h0,Real.rpow_add h0] at hk
  rw [he,inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hk ha]

end TetrominoDeposition.Shells.Variables
