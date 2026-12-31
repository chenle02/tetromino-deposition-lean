/- Le Chen. I4b, following SQ1 Q5d (b). Dyadic growth and the initial energy. Adapted from
Ages/GapList and GapListEnergy. Adapted from Sh/Decay/Runs/Levels.lean for the upright bar
(move reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightSecants.Decay.Runs.Records
public import TetrominoDeposition.Sh.UprightSecants.Decay.Runs.Jensen
public import TetrominoDeposition.Ages.GapIndex

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.UprightSecants.Decay.Dyadic

open Graphical Ages.Diagram

variable {L B h : Time → ℝ} {ν : Measure (Profile ℝ)} {T : ℕ → Time}
  {t : Time} {δ b : ℝ} {n : ℕ}

lemma list_grow (ht : HitList L B h T) (i n : ℕ) :
    2^n*B (T i) ≤ B (T (i+n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_assoc,← Nat.add_assoc]
    exact (mul_le_mul_of_nonneg_left ih zero_le_two).trans (ht.twice _)

lemma dyadic (ht : HitList L B h T) (G : Data B h ν) :
    ∃ f : ℕ → ℕ, (∀ i, (2:ℝ)^(f i) ≤ Upright.Scale.reach B h (T i)) ∧
      (∀ i, Upright.Scale.reach B h (T i) < 2*(2:ℝ)^(f i)) ∧
      ∀ i n : ℕ, f i + n ≤ f (i+n) := by
  choose f hf hf' using fun i => exists_nat_pow_near (G.W_one (ht.one i)) one_lt_two
  have h₁ (i) : Upright.Scale.reach B h (T i) < 2*(2:ℝ)^(f i) := by
    simpa only [pow_succ'] using hf' i
  refine ⟨f,hf,h₁,?_⟩
  intro i n
  have h₂ := G.H_pos (ht.one (i+n))
  have h₃ : 2^n*Upright.Scale.reach B h (T i) ≤ Upright.Scale.reach B h (T (i+n)) := by
    unfold Upright.Scale.reach
    rw [← mul_div_assoc]
    exact div_le_div₀ (G.B_pos (ht.one (i+n))).le (list_grow ht i n) h₂ (ht.anti (Nat.le_add_right _ _))
  have h₄ := ((mul_le_mul_of_nonneg_left (hf i) (by positivity : 0 ≤ (2:ℝ)^n)).trans
    h₃).trans_lt (h₁ _)
  rw [← pow_add,← pow_succ'] at h₄
  have hlt := (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp h₄
  omega

namespace Data

variable (G : Data B h ν)

lemma energy_at (ht : 1 ≤ t) (hn : Upright.Scale.reach B h t ≤ (2:ℝ)^n)
    (hb : 0 < b) (hh : h t ≤ 2*b) :
    gapEnergy ν b n ≤ 1+4*G.D := by
  have he := G.past ht ((2:ℤ)^n)
  rw [Int.cast_pow,Int.cast_ofNat,abs_of_pos (by positivity)] at he
  have h₁ := (G.WH ht).symm.le.trans
    (mul_le_mul_of_nonneg_right hn (G.H_pos ht).le)
  have hd := G.hD
  refine (gap_energy_le G.pinned b n).trans (add_le_add le_rfl ?_)
  unfold gapSlope
  simp_rw [abs_div, abs_of_pos (by positivity : 0 < b*2^n), integral_div]
  rw [div_le_iff₀ (by positivity)]
  exact he.trans (by
    apply le_trans (mul_le_mul_of_nonneg_left
      (add_le_add h₁ (le_refl _)) hd.le)
    linarith only [mul_le_mul_of_nonneg_left hh
      (by positivity : 0 ≤ G.D*2^n)])

end Data

end TetrominoDeposition.Sh.UprightSecants.Decay.Dyadic
