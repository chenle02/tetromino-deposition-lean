/-
Le Chen. A single integer target scale for all divisions up to the fourth root. Book, Chapter
14.
-/
module

public import TetrominoDeposition.Ages.CommonScalePiece
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open Set Filter

namespace TetrominoDeposition.Ages.Diagram

universe v

lemma common_scale {C L cap δ k θ : ℝ} (hC : 0 < C) (hL : 1 ≤ L)
    (hc : 0 < cap) (hcap : cap ≤ 1) (hδ : 0 < δ) (hk : 0 < k)
    (hθ : θ ∈ Ioo (0:ℝ) (1/4)) (a c γ M : ℝ) :
    ∀ᶠ T : ℝ in atTop, ∀ {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω} {u P : ℝ},
      X.ScoreBounds a c C → X.SpeedInput a γ M → |u| ≤ a → δ ≤ X.curvature u cap →
      1 ≤ P → P ≤ L → ∃ N : ℕ, 1 ≤ N ∧ k/8*X.width u θ cap T ≤ N ∧
        (N:ℝ) ≤ k/4*X.width u θ cap T ∧
        ∀ j : ℕ, 1 ≤ j → (j:ℝ) ≤ T^((1:ℝ)/4) →
          1 ≤ T/j ∧ X.localSlope u θ cap T P (T/j) < cap ∧
          (N:ℝ) ≤ k/4*(j*X.localWidth u θ cap T P (T/j)) ∧
          X.budget u θ T P (T/j) ≤ L*X.envelope u θ T := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop hθ.1).eventually (eventually_ge_atTop (8/k)),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).eventually
      (eventually_gt_atTop (L*(1+C)/δ))] with T hT hlarge hq
  intro Ω _ X u P hs hv hu hcur hP hPL
  have ht := zero_lt_one.trans_le hT
  have hen := envelope_pos (θ := θ) hs hu hT
  have hh : 0 < X.slope u θ cap T := cutoff_pos hv hc ht hen u
  have hh' : X.slope u θ cap T ≤ 1 := (cutoff_greatest hv hc ht hen u).1.1.2.trans hcap
  have hW : T^θ ≤ X.width u θ cap T := (envelope_lower hs hu hT).trans
    ((le_div_iff₀ hh).mpr (mul_le_of_le_one_right hen.le hh'))
  have hkW : 8 ≤ k*X.width u θ cap T := (div_le_iff₀' hk).mp (hlarge.trans hW)
  let W := X.width u θ cap T
  change 8 ≤ k*W at hkW
  let N := ⌊k/4*W⌋₊
  have hN' : k/8*W ≤ (N:ℝ) := by
    unfold N
    linarith only [Nat.lt_floor_add_one (k/4*W),hkW]
  have hN : 1 ≤ (N:ℝ) := by linarith only [hkW,hN']
  have hN'' : (N:ℝ) ≤ k/4*W := Nat.floor_le (by linarith only [hkW])
  refine ⟨N,by exact_mod_cast hN,hN',hN'',?_⟩
  intro j hj hjq
  obtain ⟨hj₁,hcut,hw,hD⟩ :=
    common_scale_piece hC hL hc hδ hθ hT hq hs hv hu hcur hP hPL hj hjq
  exact ⟨hj₁,hcut,hN''.trans (mul_le_mul_of_nonneg_left hw (by positivity)),hD⟩

end TetrominoDeposition.Ages.Diagram
