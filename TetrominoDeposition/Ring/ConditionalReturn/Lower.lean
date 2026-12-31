/-
Le Chen. The confined return tail, including durations shorter than the grid test. Book,
Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalReturn.Bins
public import TetrominoDeposition.Ring.ConditionalReturn.Rates

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Returns

open Graphical Lift Confined Box

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Cell.Bits} {α : unitInterval} {L : ℕ} [NeZero L]
  {B : ℝ → ℝ} {v K p b w u t₀ a R A c : ℝ} {s t : Time} {j : ℕ}

private lemma total_loss {D e T : ℝ} (hD : 1 ≤ D) (hb : 0 < b) (he : e ≤ b) (j : ℕ) :
    v*T - D*b*4^j ≤ 2^j * (v*(T/2^j) - e) := by
  rw [mul_sub,mul_left_comm ((2:ℝ)^j) v,mul_div_cancel₀ _ (by positivity)]
  apply sub_le_sub_left
  rw [mul_comm (D*b)]
  exact mul_le_mul_of_nonneg_left he (by positivity : (0:ℝ) ≤ 2^j) |>.trans
    (mul_le_mul (pow_le_pow_left₀ zero_le_two (by norm_num : (2:ℝ) ≤ 4) j)
      (le_mul_of_one_le_left hb.le hD) hb.le (by positivity))

/-- For 4^j ≤ T, use 2^j joins and at most 6·2^j spatial tests per join.
For 4^j > T, the nonnegative stay reward already suffices. -/
lemma lower (hm : MarkedClocks α P N M) (h : ringJoin P N M L B v K p)
    (hr : firstRatios B t₀ a R) (hK : 1 ≤ K) (hp : 1 ≤ p) (hst : s ≤ t)
    (hT : t₀ ≤ (t:ℝ)-s) (hL : (B ((t:ℝ)-s))^2 ≤ (L:ℝ))
    {D : ℝ} (hD : 1 ≤ D) (hv : v ≤ D * B ((t:ℝ)-s))
    (z : ℝ) (hu : 1 ≤ u) (ht : t₀ ≤ (2:ℝ)^j) (hk : K*u^p ≤ 2^j)
    (hg : 32*K*R*u^p ≤ ((2:ℝ)^j)^a) :
    let T := (t:ℝ)-s
    let b := B T
    P.real {ω | ¬ binReturns z b b (v*T - D*b*4^j) (sliceWord L (N ω) (M ω) s t)} ≤
      6*K * (4^j * Real.exp (-u)) := by
  intro T b
  have hb : 0 < b := hr.2.2.2.1 T hT
  rcases le_total (4^j) T with hs|hs
  · obtain ⟨hd,hw,hcmp,hs',he⟩ := subdivision hr hK hp hu ht hk hg hT hs
    refine le_trans (measureReal_mono ?_ (measure_ne_top P _))
      (grid_risk hm h hst z hK hu hL hd rfl hw hcmp hs')
    intro ω bad good
    apply bad
    intro x hx
    obtain ⟨q,hq,hq'⟩ := good x hx
    exact ⟨q,hq,(total_loss hD hb he j).trans hq'⟩
  · have h₀ : 0 ≤ T := (zero_le_one.trans hr.1).trans hT
    have hlo : v*T - D*b*4^j ≤ 0 := sub_nonpos.mpr
      (mul_le_mul hv hs h₀ (by positivity : 0 ≤ D*b))
    have all (ω : Ω) : binReturns z b b (v*T - D*b*4^j) (sliceWord L (N ω) (M ω) s t) := by
      intro x _
      obtain ⟨q,hq,hq'⟩ := confined_stay (sliceWord L (N ω) (M ω) s t) x
        (by positivity : 0 ≤ b^2/16)
      exact ⟨q,hq,hlo.trans (by exact_mod_cast hq')⟩
    simp only [all,not_true_eq_false,Set.ofPred_false,measureReal_empty]
    positivity

end TetrominoDeposition.Ring.Returns
