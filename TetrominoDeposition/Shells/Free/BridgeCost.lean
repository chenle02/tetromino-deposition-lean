/-
Le Chen. Cost comparison between one anchor and a site of its bin. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Free.BridgeReady

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Free

open Cell (AxisZ)
open Variables (Scales Shape)

open Interior (CostComparison allowance)

variable {S : Scales} {v : ℝ → ℝ} {F : Shape} {B₀ C u s a : ℝ}
  {X : AxisZ} {i j y : ℤ} {k : ℕ} {b e : Layer}

lemma bridge_cost (h : S.Physical v) (hf : F.Valid S v B₀)
    (hC : 1 ≤ C) (hu : 1 ≤ u) (hr : BridgeReady S F C u s k)
    (hc : CostComparison S (v 0) F (1/8) C k a (3*s) y u X)
    (hb : IsLayer none b) (he : IsLayer none e) (hl : a ≤ time b)
    (ht : time e ≤ a+3*s) (hd : s ≤ time e - time b)
    (hy : i = y ∨ j = y) (hx : |(j:ℝ)-i| ≤ S.W s) :
    ∃ p, Endpoints X none b e i j p ∧ p.cost (v 0) ≤ bridgeSize F C u k * S.B s := by
  have hs := h.t₀_ge.trans hr.base
  have hs₀ := zero_lt_one.trans_le hs
  have hlt := sub_pos.mp (hs₀.trans_le hd)
  have hp := zero_le_one.trans hC
  have hq := hx.trans (hr.cone.trans (mul_le_mul_of_nonneg_left hd hf.q_pos.le))
  obtain ⟨hA,hA'⟩ := bridge_allowance S hu hs hd hy
  have hA'' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA hA' k) hp
  obtain ⟨p,hp',hcost⟩ := (hc b e hb he hl ht hlt i j).2 hq (hA''.trans (hr.long.trans hd))
  refine ⟨p,hp',hcost.trans ?_⟩
  have hratio := bridge_ratio h hr.base hd (by linarith only [ht,hl])
  calc
    _ ≤ (1+(1:ℝ)/8) * (F.C * S.B s * 2^F.m) +
        C * (2*S.B s) * (bridgeLog u)^k := by
      refine add_le_add
        (mul_le_mul_of_nonneg_left (bridge_shape h hf hr hd hx) (by norm_num)) ?_
      have := h.pos s hs₀
      exact mul_le_mul (mul_le_mul_of_nonneg_left hratio hp)
        (pow_le_pow_left₀ hA hA' k) (pow_nonneg hA _) (by positivity)
    _ = _ := by unfold bridgeSize; ring

end TetrominoDeposition.Shells.Free
