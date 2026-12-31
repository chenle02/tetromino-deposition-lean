/-
Le Chen. Choose the panel thresholds before the duration of the experiment. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.Diameter.PowerPos
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open Set Filter

namespace TetrominoDeposition.Shells.Diameter

open Variables (Scales)

structure PowerReady (S : Scales) (M d D : ℝ) : Prop where
  base : 1 ≤ M
  panels : 2 ≤ M^(d/6)
  width : 2*D ≤ M^(xi S d)
  geometry : 6*M^(xi S d)*(M^(d/6))^2 ≤ M^d
  gain : 4*S.R ≤ (M^(d/6))^S.a
  noise : 16*S.R^2 ≤ M^(cutExponent S d)

variable {S : Scales} {v : ℝ → ℝ} {M d D : ℝ}

lemma power_ready (h : S.Physical v) (hd : d ∈ Ioo (0:ℝ) (min S.a (1/4))) (D : ℝ) :
    ∀ᶠ M : ℝ in atTop, PowerReady S M d D := by
  have hp {r : ℝ} (hr : 0 < r) (A : ℝ) : ∀ᶠ M : ℝ in atTop, A ≤ M^r :=
    (tendsto_rpow_atTop hr).eventually (eventually_ge_atTop A)
  obtain ⟨hx,hx'⟩ := power_xi h hd.1
  have hc := (power_pos h hd).2.1
  have hg : 0 < d/6 := div_pos hd.1 (by norm_num)
  have he : 0 < d-xi S d-d/6*2 := by linarith only [hd.1,hx']
  filter_upwards [eventually_ge_atTop (1:ℝ),hp hg 2,hp hx (2*D),hp he 6,
    hp (mul_pos hg h.a_pos) (4*S.R),hp hc (16*S.R^2)] with M hM hm hw he' hs hn
  have hM₀ := zero_lt_one.trans_le hM
  refine ⟨hM,hm,hw,?_,hs.trans_eq (Real.rpow_mul hM₀.le _ _),hn⟩
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right he' (Real.rpow_nonneg hM₀.le _)) (sq_nonneg _)).trans_eq ?_
  rw [← Real.rpow_two,← Real.rpow_mul hM₀.le,← Real.rpow_add hM₀,← Real.rpow_add hM₀]
  congr 1
  ring

lemma PowerReady.panel_count (hr : PowerReady S M d D) :
    1 ≤ numPanels M d ∧ M^(d/6)/2 ≤ (numPanels M d:ℝ) ∧
      (numPanels M d:ℝ) ≤ M^(d/6) := by
  have hp := hr.panels
  unfold numPanels
  refine ⟨Nat.le_floor (by rw [Nat.cast_one]; linarith),?_,Nat.floor_le (by linarith)⟩
  linarith only [hp,Nat.lt_floor_add_one (M^(d/6))]

end TetrominoDeposition.Shells.Diameter
