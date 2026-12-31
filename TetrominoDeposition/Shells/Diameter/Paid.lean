/-
Le Chen. Uniform cost of the exceptional sets. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Diameter.Rate
public import TetrominoDeposition.Shells.Diameter.GridBounds
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Diameter

open Cell (AxisZ)
open Variables (Scales)

universe u

variable {Ω : Type u} [MeasurableSpace Ω] (D : Data Ω)
  {F : Frame} {M s Z p d J H K a u : ℝ} {N n : ℕ} {l : Layout n} {c : Layer}

/-- All exceptions are paid for at the same power. -/
structure Allow (M J d e : ℝ) (N : ℕ) : Prop where
  base : 3 ≤ M
  bins : ∀ y : ℝ, M^(d/6) ≤ 2*y → Real.exp (-y) ≤ M^(-loss J)
  deviation : ∀ y : ℝ, M^e ≤ 2*(N:ℝ)^2*y → (N:ℝ)*Real.exp (-y) ≤ M^(-loss J)

lemma allow_eventually {e : ℝ} (hJ : 1 ≤ J) (hd : 0 < d) (he : 0 < e) (hN : 0 < N) :
    ∀ᶠ M : ℝ in atTop, Allow M J d e N := by
  have hn := mul_pos zero_lt_two (pow_pos (Nat.cast_pos.mpr hN : (0:ℝ) < N) 2)
  filter_upwards [eventually_ge_atTop (3:ℝ),
    exp_allowance (div_pos hd (by norm_num : (0:ℝ) < 6)) (loss_ge hJ) zero_lt_two 1,
    exp_allowance he (loss_ge hJ) hn N] with M hM hb ht
  exact ⟨hM,fun y h => (one_mul _).symm.le.trans (hb y h),ht⟩

lemma Frame.paid (hF : F.Ready) (hJ : 1 ≤ J) (hN : 0 < N)
    {e : ℝ} (he : 0 < e) (he' : e < 1) (ha : Allow M J d e N) (hp : 0 < p)
    (hgrid : F.G = M^(J+4)) (hm : M^(d/6)/2 ≤ (F.m:ℝ))
    (hc : F.size ≤ M^2) (ht : M^e*F.size ≤ (F.m*M^(-e))^2)
    {b : ℝ} (hb : 0 ≤ b)
    (hb' : b ≤ M^(-loss J) + (F.boxes.card:ℝ)*Real.exp (-(F.m:ℝ))) :
    b + (F.m*M^(-e)*(10 + (F.boxes.card:ℝ)*b) +
      (F.boxes.card:ℝ)*F.tests.card*F.deviation N (F.m*M^(-e)))/(p*F.m/2) ≤
      (1+24/p)*M^(-e) := by
  have hM : 1 ≤ M := by linarith only [ha.base]
  have hM₀ := zero_lt_one.trans_le hM
  obtain ⟨hi,hj⟩ := hF.grid_bounds ha.base hJ hgrid hc
  have hq := Real.one_le_rpow hM (zero_le_two.trans (budget_ge hJ))
  have hmx : 1 ≤ (F.m:ℝ) := by exact_mod_cast hF.one
  refine tally_rate hb (Nat.cast_nonneg _) (Nat.cast_nonneg _) hmx hq
    (Real.rpow_pos_of_pos hM₀ _) (Real.rpow_le_one_of_one_le_of_nonpos hM (neg_nonpos.mpr he.le))
    hp (Real.rpow_nonneg hM₀.le _) hi hj (hF.deviation_le hN ht ha.deviation)
    (hb'.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (ha.bins _ ?_)
      (Nat.cast_nonneg _)))) (budget_loss ha.base he' J)
  linarith only [hm]

end TetrominoDeposition.Shells.Diameter
