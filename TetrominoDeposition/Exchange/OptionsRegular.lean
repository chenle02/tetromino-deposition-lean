/-
Le Chen. The join of S1 with the replacement of the interior: the estimates of the units
M6 to M8 at a radius which passes the tests. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.OptionsRegularTarget
public import TetrominoDeposition.Exchange.OptionsRecentre
public import TetrominoDeposition.Exchange.OptionsScales

@[expose] public section
noncomputable section

open Filter

namespace TetrominoDeposition.Exchange

open Shells.Variables

/-- The cost at six times the radius. -/
lemma cost_six {S : Scales} {f : ℝ → ℝ} (hS : S.Physical f) {r : ℝ} (hr : S.t₀ ≤ r) :
    S.B (6*r) ≤ 6 * S.B r := by
  have h0 : 0 < r := zero_lt_one.trans_le (hS.t₀_ge.trans hr)
  have h1 := (hS.ratios r (6*r) hr (by linarith)).2.2
  rw [div_le_iff₀ (hS.pos r h0),mul_div_cancel_right₀ _ h0.ne'] at h1
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (hS.pos r h0).le)
  rw [Real.sqrt_le_left (by norm_num)]
  norm_num

/-- X08: the estimates at a radius which passes the tests of S1. -/
theorem regularSupply : RegularSupply := by
  intro S f v ρ d e p U G hS hd hP Z K k K₀ hZ hK hk hK₀
  obtain ⟨C₁,k₁,hC₁,h₁⟩ := hP Z 16 3 hZ (by norm_num) (by norm_num)
  obtain ⟨C₂,k₂,hC₂,h₂⟩ := hP Z 52 1 hZ (by norm_num) one_pos
  have big {C x : ℝ} (m : ℕ) (hC : 1 ≤ C) (hx : 1 ≤ x) : 1 ≤ C*x^m :=
    one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hx)
  let K₁ := K*6+k
  have hK₁ : 1 ≤ K₁ := by change 1 ≤ K*6+k; linarith
  let L' := C₁*(1+K₁+1)^k₁
  have hL' : 1 ≤ L' := big k₁ hC₁ (by linarith)
  have hA : 1 ≤ 6*L' := by linarith
  let L := C₁*(1+K₁+6*L')^k₁
  have hL : 1 ≤ L := big k₁ hC₁ (by linarith)
  obtain ⟨δ₁,hδ₁,e₁,-⟩ := h₁ K₁ 1 hK₁ le_rfl 1 one_pos
  obtain ⟨δ₂,hδ₂,e₂,-⟩ := h₁ K₁ (6*L') hK₁ hA 1 one_pos
  refine ⟨L+L'+k,C₂*(1+K₀+1)^k₂,by linarith,big k₂ hC₂ (by linarith),fun η hη => ?_⟩
  obtain ⟨δ,hδ,e₃,-⟩ := h₂ K₀ 1 hK₀ le_rfl η hη
  refine ⟨δ,hδ,?_⟩
  filter_upwards [e₁,e₂,e₃,(tendsto_rpow_atTop hd).eventually_ge_atTop S.t₀]
    with n g₁ g₂ g₃ hn D hD j hj hj' z hz hg i r
  have hr : S.t₀ ≤ r := hn.trans hj
  have h0 : 0 < r := zero_lt_one.trans_le (hS.t₀_ge.trans hr)
  have h6 : r ≤ 6*r := by linarith
  have hB := hS.pos r h0
  have hC := (g₁ D hD j hj hj' z hz hg [] (by simp) i none).2.1
  have hQ := (g₂ D hD j hj hj' z hz hg [] (by simp) i none).1
  have hW : S.W (6*r) ≤ 6 * S.W r := by
    have := width_ratio hS hr h6
    rwa [mul_div_cancel_right₀ _ h0.ne'] at this
  refine ⟨fun X₁ a y hs ha hy => ?_,(g₃ D hD j hj hj' z hz hg [] (by simp) i none).2.2⟩
  exact recentreSupply _ X₁ v r (S.W r) (S.B r) _ _ 6 k 16 K₁ K 3 (6*L') L L' δ₂ 1 δ₁ 1 a y hs h0
    (pow_pos hB 2) hB hδ₂ hδ₁ (by linarith) (by linarith) (width_mono hS h0 h6) hW
    (hS.mono h0 (h0.trans_le h6) h6) (cost_six hS hr) (by linarith) hy hK le_rfl le_rfl le_rfl
    hQ hC

end TetrominoDeposition.Exchange
