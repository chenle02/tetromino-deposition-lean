/-
Le Chen. A1 for pairs, Chapter 20. Adapted from Sh/CutMass/Free/{Confine,Descent} and
Shells/Intervals/{Confine,Descent}.
-/
module

public import TetrominoDeposition.Sh.PanelLayers.MotionDefs
public import TetrominoDeposition.Sh.CutMass.Free.Descent

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set

namespace TetrominoDeposition.Sh.PanelLayers

open Shells Shells.Variables
open Cell (AxisZ)
open Sh.SlabCost (cost)
open Cuts.Parts.Supply.Free (Env Upper disp)
open Shells.Intervals (slope_le)

variable {S : Scales} {F : Shape} {V : ℝ → ℝ} {B₀ J ε e σ s a₀ T y M K : ℝ}
  {X : AxisZ} {p : History} {a b : Layer}

/-- Apply the polynomial upper comparison at the actual two ends. The same
estimate applies to a subinterval after replacement with fixed endpoints. -/
private lemma upper_cost (g : F.Valid S V B₀) {l x z r U w : ℝ}
    (hl : 0 < l) (hB : 0 < S.B l) (hW : 0 < S.W l)
    (hε : ε ≤ 1) (hK : 0 ≤ K) (hz : 0 ≤ z) (hr : 1 ≤ r)
    (hU : 1 ≤ U) (hrU : r^F.m ≤ U) (he : e ≤ U) (hσ : σ ≤ K * S.B l)
    (hx : |x| ≤ z*r * S.W l)
    (poly : F.Φ l x ≤ F.C * S.B l * (1 + |x|/S.W l)^F.m)
    (hw : w ≤ (1+ε) * F.Φ l x + e * S.B l + σ) :
    w ≤ (2*F.C*(1+z)^F.m + 1 + K) * U * S.B l := by
  have hC := zero_lt_one.trans_le g.C_ge
  have h1 : 1 + |x| / S.W l ≤ (1+z)*r := by
    linarith [(div_le_iff₀ hW).mpr hx]
  have h2 : F.Φ l x ≤ F.C*(1+z)^F.m * U * S.B l := by
    refine poly.trans ?_
    calc _ ≤ F.C * S.B l * ((1+z)*r)^F.m := by gcongr
      _ = F.C*(1+z)^F.m * r^F.m * S.B l := by rw [mul_pow]; ring
      _ ≤ _ := by gcongr
  have h3 := mul_le_mul_of_nonneg_right hε (g.nonneg l x hl.le)
  have h4 := mul_le_mul_of_nonneg_right he hB.le
  have h5 := mul_le_mul_of_nonneg_right hU (mul_nonneg hK hB.le)
  linarith

/-- The prescribed finish is available for the upper comparison, so no
bound for the finish of an unrestricted winner is needed. -/
lemma pair_cost (f : S.Physical V) (g : F.Valid S V B₀) (hε : ε ≤ 1)
    (he : 1 ≤ e) (hs : S.t₀ ≤ s) (hK : 0 ≤ K)
    (up : Upper S F (V 0) ε e a₀ T s y M X) (ha : IsLayer none a) (hb : IsLayer none b)
    (hleft : a₀ ≤ time a) (hright : time b ≤ a₀+T) (hl : s ≤ time b - time a)
    (poly : ∀ x, |x| ≤ F.q*(time b - time a) → F.Φ (time b - time a) x ≤
      F.C * S.B (time b - time a) * (1 + |x|/S.W (time b - time a))^F.m)
    (cone : K * S.W (time b - time a) ≤ F.q * (time b - time a))
    (near : |(p.start:ℝ)-y| ≤ M) (hσ : σ ≤ K * S.B (time b - time a))
    (hd : |(p.finish:ℝ)-p.start| ≤ K * S.W (time b - time a))
    (h : Near X a b (V 0) σ p) :
    cost (V 0) p ≤ (2*F.C*(1+K)^F.m + 1 + K) * e * S.B (time b - time a) := by
  obtain ⟨r, hr, hrc⟩ := up a b ha hb hleft hright hl p.start p.finish near (hd.trans cone)
  have hl0 := (f.t₀_pos.trans_le hs).trans_le hl
  exact upper_cost g (x := (p.finish : ℝ) - p.start) (r := 1) hl0 (f.pos _ hl0)
    (f.W_pos hl0) hε hK hK le_rfl
    he (by rwa [one_pow]) le_rfl hσ (by rwa [mul_one]) (poly _ (hd.trans cone))
    ((h.2 r hr.1 hr.2.1 hr.2.2).trans (add_le_add_left hrc _))

/-- Use the existing descent for range, and bound the signed costs by the
lower comparison on the path and an upper comparison with the same pair. -/
lemma conclude (g : Env S F V B₀ J ε e σ s a₀ T y M X p)
    (hK : 0 ≤ K) (hσ : σ ≤ K * S.B s) {Z : ℝ} (hZ : 1 ≤ Z)
    (poly : ∀ l, s ≤ l → ∀ x, |x| ≤ F.q*l → F.Φ l x ≤ F.C * S.B l * (1 + |x|/S.W l)^F.m)
    (test : Z*e / F.q * S.W s ≤ s)
    (bound : ∀ a b, p.On none a → p.On none b → a ≤ b → s ≤ time b - time a →
      |disp p a b| ≤ Z*e * S.W (time b - time a)) :
    RangeCost S (V 0) s
      (2*(1 + F.C*(2*(2*F.C*(1+Z)^F.m + 3 + K))) * e^(F.m+1)) p := by
  intro a b ha hb hab _ hs
  refine ⟨?_, g.conclude hK hσ hZ poly test bound a b ha hb hab hs⟩
  have he := g.one
  have hC := g.Cpos
  have hq := g.shape.q_pos
  have hB := g.Bpos hs
  have hW := g.Wpos hs
  have hlT : time b - time a ≤ T := by
    linarith [g.left, g.right, time_mono ha.2.1, time_mono hb.2.2]
  have hz := bound a b ha hb hab hs
  have hz' : |disp p a b| ≤ F.q * (time b - time a) := by
    have h2 := slope_le g.phys g.base hs test (by positivity)
    rw [div_mul_eq_mul_div, div_le_iff₀ hq] at h2
    linarith
  have hem : e ≤ e^(F.m+1) := le_self_pow₀ he (by omega)
  have hup := upper_cost g.shape (U := e^(F.m+1)) (g.pos hs) hB hW
    (show ε ≤ 1 by linarith [g.eps_le]) hK (zero_le_one.trans hZ) he
    (one_le_pow₀ he) (pow_le_pow_right₀ he (Nat.le_succ _))
    hem (g.slackB hσ hK hs) hz (poly _ hs _ hz') (g.parent ha hb hab hs hz')
  have hlo : -(e * S.B (time b - time a)) ≤ cost (V 0) (p.restrict a b) := by
    have h2 := g.piece ha hb hab hs hlT le_rfl
    have h3 := mul_nonneg (show 0 ≤ 1-ε by linarith [g.eps_le])
      (g.shape.nonneg (time b - time a) (disp p a b) (g.pos hs).le)
    linarith
  have hD : 0 ≤ 2*F.C*(1+Z)^F.m := by positivity
  have hbig : 2*F.C*(1+Z)^F.m + 1 + K ≤ 2*(1 + F.C*(2*(2*F.C*(1+Z)^F.m + 3 + K))) := by
    have := mul_le_mul_of_nonneg_right g.shape.C_ge
      (show 0 ≤ 2*(2*F.C*(1+Z)^F.m + 3 + K) by linarith)
    linarith
  have hlow := hem.trans (le_mul_of_one_le_left (by positivity)
    (show 1 ≤ 2*F.C*(1+Z)^F.m + 1 + K by linarith))
  refine (abs_le.mpr ⟨?_, hup⟩).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hbig (by positivity)) hB.le)
  exact (neg_le_neg (mul_le_mul_of_nonneg_right hlow hB.le)).trans hlo

end TetrominoDeposition.Sh.PanelLayers
