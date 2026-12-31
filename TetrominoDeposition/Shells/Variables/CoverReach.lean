/-
Le Chen. A representative reaching the required window at bounded parameter. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Variables.FrozenScale

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables

variable {S : Scales} {v : ℝ → ℝ} {T x y D : ℝ}

/-- The lower scale ratio lets us cover a spatial enlargement L by
multiplying the time by (R L) to the power 1/a. -/
lemma Scales.Physical.wider (s : S.Physical v)
    (ht : S.t₀ ≤ T) (hx : 1 ≤ x) (hy : T*(S.R*x)^(S.a⁻¹) ≤ y) :
    x*S.W T ≤ S.W y := by
  have hT := s.t₀_pos.trans_le ht
  have hA := s.a_pos
  have hrx := one_le_mul_of_one_le_of_one_le s.R_ge hx
  have hm := Real.one_le_rpow hrx (inv_pos.mpr hA).le
  have hl := (le_mul_of_one_le_right hT.le hm).trans hy
  have h' := Real.rpow_le_rpow (zero_le_one.trans hm) ((le_div_iff₀' hT).mpr hy) hA.le
  rw [← Real.rpow_mul (zero_le_one.trans hrx),inv_mul_cancel₀ hA.ne',Real.rpow_one] at h'
  have hb := s.pos T hT
  have he := (mul_le_mul_of_nonneg_right h' hb.le).trans (s.lowerRatio ht hl)
  rw [mul_assoc] at he
  have h1 := le_of_mul_le_mul_left he s.R_pos
  have h2 : x ≤ x^2 := by nlinarith
  exact (mul_le_mul_of_nonneg_right h2 (s.W_pos hT).le).trans (by
    change x^2 * S.B T ^ 2 ≤ S.B y ^ 2
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (zero_le_one.trans hx) hb.le) h1 _)

/-- Exponential growth of the time radii pays for any fixed power. -/
lemma reach_multiplier (s : S.Physical v) (l : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ D : ℝ, 1 ≤ D →
      ∃ k : ℕ, (k:ℝ)+1 ≤ C*D ∧ D^l * (S.R*D^l)^(S.a⁻¹) ≤ radius k := by
  let L : ℝ := l + S.a⁻¹ * (S.R+l)
  have ha := s.a_pos
  have hr := s.R_pos
  have hl : 0 < L := by unfold L; positivity
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨L/Real.log 2 + 2,by linarith [div_pos hl h2],?_⟩
  intro D hd
  have hd' := zero_lt_one.trans_le hd
  let k := ⌈L*D/Real.log 2⌉₊
  refine ⟨k,?_,?_⟩
  · have hk : (k:ℝ) < L*D/Real.log 2 + 1 := Nat.ceil_lt_add_one (by positivity)
    rw [add_mul,div_mul_eq_mul_div]
    linarith
  · have hk : L*D ≤ k*Real.log 2 := (div_le_iff₀ h2).mp (Nat.le_ceil _)
    apply (Real.log_le_log_iff (by positivity) (radius_pos k)).mp
    simp only [radius,Real.log_mul (show D^l ≠ 0 by positivity)
      (show (S.R*D^l)^(S.a⁻¹) ≠ 0 by positivity),Real.log_rpow (show 0 < S.R*D^l by positivity),
      Real.log_mul hr.ne' (show D^l ≠ 0 by positivity),Real.log_pow]
    have hg := (Real.log_le_self hr.le).trans (le_mul_of_one_le_right hr.le hd)
    have hn := mul_le_mul_of_nonneg_left (Real.log_le_self hd'.le) (Nat.cast_nonneg (α:=ℝ) l)
    have hs := mul_le_mul_of_nonneg_left (add_le_add hg hn) (inv_pos.mpr ha).le
    unfold L at hk
    linarith

lemma reach_cover (s : S.Physical v) (l : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (I : Band) (T D : ℝ), S.t₀ ≤ T → 1 ≤ D →
      T / span I ≤ D^l → ∃ k : ℕ, (k:ℝ)+1 ≤ C*D ∧ D^l * S.W T ≤ reach S I k := by
  obtain ⟨C,hC,h⟩ := reach_multiplier s l
  refine ⟨C,hC,?_⟩
  intro I T D hT hd hr
  obtain ⟨k,hk,hk'⟩ := h D hd
  refine ⟨k,hk,s.wider hT (one_le_pow₀ hd) ?_⟩
  have hl := (div_le_iff₀' (span_pos I)).mp hr
  have hR := s.R_pos
  have hD := zero_lt_one.trans_le hd
  have hm := mul_le_mul_of_nonneg_right hl (show 0 ≤ (S.R*D^l)^(S.a⁻¹) by positivity)
  rw [mul_assoc] at hm
  refine hm.trans ((mul_le_mul_of_nonneg_left hk' (span_pos I).le).trans ?_)
  rw [show radius (I.2+k) = radius I.2 * radius k by simp [radius,pow_add]]
  exact mul_le_mul_of_nonneg_right (radius_mono (Nat.sub_le I.2 1)) (radius_pos k).le

end TetrominoDeposition.Shells.Variables
