/-
Le Chen. A1 for pairs, Chapter 20. Adapted from Shells/Diameter/{ControlScale,Control}.
-/
module

public import TetrominoDeposition.Sh.PanelLayers.Motion
public import TetrominoDeposition.Shells.Diameter.ControlScale

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter

namespace TetrominoDeposition.Sh.PanelLayers

open Shells
open Shells.Variables (Scales)
open Cell (AxisZ)

variable {K C A e : ℝ} {S : Scales} {g : ℝ → ℝ}

/-- At fixed start radius the A1 budget depends on the ratio M alone. -/
lemma cost_scale (hK : 1 ≤ K) (hA : 1 ≤ A) (hC : 1 ≤ C) (he : 0 < e) (n : ℕ) :
    ∀ᶠ M : ℝ in atTop,
      C*((A+1)*Real.log M + Real.log (2+M) + Real.log (2+K))^n ≤ M^e := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    Diameter.control_scale hK (J := 1) le_rfl hA hC he n] with M hM h
  rw [Real.rpow_one] at h
  have hL := add_nonneg (add_nonneg
    (mul_nonneg (show 0 ≤ A+1 by linarith) (Real.log_nonneg hM))
    (Real.log_nonneg (show 1 ≤ 2+M by linarith)))
    (Real.log_nonneg (show 1 ≤ 2+K by linarith))
  have hlog := Real.log_le_log (show 0 < 2+K by linarith)
    (show 2+K ≤ 2+M+K by linarith)
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL (add_le_add_right hlog _) n)
    (zero_le_one.trans hC)).trans h

lemma RangeCost.mono {s L L' : ℝ} {p : History} (h : RangeCost S (g 0) s L p)
    (hs : S.Physical g) (hs₀ : 0 < s) (hL : L ≤ L') : RangeCost S (g 0) s L' p := by
  intro a b ha hb hab t ht
  obtain ⟨h₁,h₂⟩ := h a b ha hb hab ht
  have ht₀ := hs₀.trans_le ht
  refine ⟨h₁.trans (mul_le_mul_of_nonneg_right hL (hs.pos t ht₀).le),?_⟩
  intro c d hc hd hca hda
  exact (h₂ c d hc hd hca hda).trans (mul_le_mul_of_nonneg_right hL (hs.W_pos ht₀).le)

/-- In the full time slab the endpoints have displacement at most twice
the window radius. There is no restriction on the sites in between. -/
lemma Controlled.pair {a T u s L : ℝ} {y : ℤ} {k n : ℕ} {X : AxisZ} {p : History}
    (h : Controlled S (g 0) (2*K) C k n a T y u X)
    (hs : S.Physical g) (hK : 1 ≤ K) (hs' : S.t₀ ≤ s) (hT : s ≤ T)
    (hb : C*(u + Real.log (2+T/s) + Real.log (2+K))^n ≤ s)
    (hk : C*(u + Real.log (2+T/s) + Real.log (2+K))^k ≤ L)
    (h₁ : p.start ∈ siteWindow y (K*S.W T)) (h₂ : p.finish ∈ siteWindow y (K*S.W T))
    (hp : Near X (before a) (after (a+T)) (g 0) (S.B s) p) :
    RangeCost S (g 0) s L p := by
  have hs₀ := hs.t₀_pos.trans_le hs'
  have hlen : time (after (a+T)) - time (before a) = T := add_sub_cancel_left a T
  have run := h K s hK hs' hb (before a) (after (a+T)) (.inl rfl) (.inr (.inl rfl))
    le_rfl le_rfl
  dsimp only at run
  rw [hlen] at run
  have hd : |(p.finish:ℝ)-p.start| ≤ 2*K*S.W T := by
    refine (abs_sub_le _ (y:ℝ) _).trans ?_
    rw [abs_sub_comm (y:ℝ)]
    exact (add_le_add h₂ h₁).trans_eq (by ring)
  have hB := le_mul_of_one_le_left (hs.pos s hs₀).le (show 1 ≤ 2*K by linarith)
  have hn : Near X (before a) (after (a+T)) (g 0) (2*K*S.B s) p :=
    ⟨hp.1,fun q hq hi hj => (hp.2 q hq hi hj).trans (add_le_add_right hB _)⟩
  exact (run hT p.start h₁ p rfl hd hn).mono hs hs₀ hk

end TetrominoDeposition.Sh.PanelLayers
