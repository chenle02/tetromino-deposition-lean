/-
Le Chen. A single modulus for the position and lower error on bounded windows. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.Variables.Units

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables

open Cell (AxisZ)
variable {D : Setup} {X : AxisZ} {o : ZeroOption} {p : History}
  {j : ℕ} {T A B R M h u c : ℝ} {a b d : Layer} {i x y : ℤ}

variable {δ η : ℝ}

structure Resolution (D : Setup) (R δ η : ℝ) : Prop where
  pos : 0 < δ
  one : δ ≤ 1
  bound : account D R * D.S.R * δ^D.γ ≤ η

lemma exists_resolution (D : Setup) {R η : ℝ} (hr : 0 < R) (hη : 0 < η) :
    ∃ δ : ℝ, Resolution D R δ η := by
  let c := account D R * D.S.R
  have h : 0 < c := mul_pos (pow_pos hr _) D.phys.R_pos
  have he := div_pos hη h
  have hg := D.phys.decay_pos
  refine ⟨min 1 ((η/c)^D.γ⁻¹),lt_min zero_lt_one (by positivity),min_le_left _ _,?_⟩
  have h1 := Real.rpow_le_rpow
    (le_min zero_le_one (Real.rpow_nonneg he.le D.γ⁻¹))
    (min_le_right (1:ℝ) ((η/c)^D.γ⁻¹)) hg.le
  rw [← Real.rpow_mul he.le, inv_mul_cancel₀ hg.ne', Real.rpow_one] at h1
  exact (le_div_iff₀' h).mp h1

lemma Resolution.reduce (hr : 0 < R) (res : Resolution D R δ η)
    (hc : 0 < c) (h : c ≤ δ) : Resolution D R c η :=
  ⟨hc,h.trans res.one,(mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hc.le h D.phys.decay_pos.le)
    (mul_nonneg (pow_nonneg hr.le _) D.phys.R_pos.le)).trans res.bound⟩

namespace Measuring
variable (f : Measuring D j X T A R) (res : Resolution D R δ η)
  (big : D.L ≤ δ*radius j)
include f res big

lemma toll_small (hh : h ≤ δ*radius j) :
    toll T D.γ h ≤ δ^D.γ := by
  have ht := f.ht0
  apply Real.rpow_le_rpow (by positivity) _ D.phys.decay_pos.le
  exact (div_le_iff₀ ht).mpr
    ((max_le (D.unit.trans big) hh).trans (mul_le_mul_of_nonneg_left f.lo res.pos.le))

lemma B_small : D.S.B (δ*radius j) ≤ D.S.R * δ^D.γ * D.S.B (radius j) := by
  have hs := D.phys.contract (D.threshold.trans big)
    (mul_le_of_le_one_left f.r0.le res.one)
  rw [mul_div_cancel_right₀ _ f.r0.ne'] at hs
  have hg : D.γ ≤ D.S.a := by unfold Setup.γ decayPower; linarith [D.phys.a_pos]
  exact hs.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge res.pos res.one hg)
      D.phys.R_pos.le) f.br.le)

lemma error_small (hh : h ≤ δ*radius j) :
    A^3*D.S.B T*toll T D.γ h ≤ η*D.S.B (radius j) := by
  have ht := f.ht0
  have ha := f.R0
  have hb := f.br
  have ih := mul_le_mul f.err (f.toll_small res big hh)
    (show 0 ≤ toll T D.γ h by unfold toll; positivity)
    (mul_nonneg (pow_nonneg ha.le _) hb.le)
  have hr : account D R * δ^D.γ ≤ η := by
    have he : 0 ≤ account D R := pow_nonneg ha.le _
    exact (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right he D.phys.R_ge)
      (Real.rpow_nonneg res.pos.le _)).trans res.bound
  linarith only [ih,mul_le_mul_of_nonneg_right hr hb.le]

lemma excursion_small :
    A^(D.k+1)*D.S.B T*D.S.B (δ*radius j) ≤ η*D.S.W (radius j) := by
  have hp := D.phys.pos _ (zero_lt_one.trans_le (D.unit.trans big))
  have h := mul_le_mul f.price (f.B_small res big) hp.le
    (mul_nonneg (pow_nonneg f.R0.le _) f.br.le)
  have hm := mul_le_mul_of_nonneg_right res.bound (sq_nonneg (D.S.B (radius j)))
  change _ ≤ η*(D.S.B (radius j))^2
  linarith only [h,hm]

end Measuring

end TetrominoDeposition.Shells.Variables
