/-
Le Chen. T:sh-order, I11a. P:sh-bar-count A1. Book, Chapter 20. Replacement and the three
supporting lines. Adapted to the bar reward from Shells.Intervals.Step.
-/
module

public import TetrominoDeposition.Sh.UprightOrdinaryProofPieces
public import TetrominoDeposition.Shells.Variables.Perspective

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Upright.Ordinary

open Shells Shells.Variables

open Cell (AxisZ)

/-- What one path is tested against: the two bounds on pieces at the error e,
the shape at every length at least s, and the sites of the path near y. -/
structure Env (S : Scales) (F : Shape) (V : ℝ → ℝ) (B₀ J ε e σ s a T y M : ℝ)
    (X : AxisZ) (p : History) : Prop where
  phys : S.Physical V
  shape : F.Valid S V B₀
  even : ∀ x, V (-x) = V x
  eps : 0 < ε
  jump : 2 ≤ J
  small : 20*J*ε ≤ 1
  one : 1 ≤ e
  base : S.t₀ ≤ s
  linear : ∀ l, s ≤ l → ∀ x, S.W l ≤ |x| → S.B l * (|x| / S.W l) / F.C ≤ F.Φ l x
  additive : Bar.BarRewardJoin
  cut : Cutting X
  lower : Lower S F (V 0) ε e a T s y M X
  upper : Upper S F (V 0) ε e a T s y M X
  valid : p.Valid X none
  left : a ≤ time p.first
  right : time p.last ≤ a+T
  near : ∀ c, p.On none c → |(p.site c : ℝ) - y| ≤ M
  slack : 0 ≤ σ
  best : ∀ q, Endpoints X none p.first p.last p.start p.finish q → Upright.cost (V 0) p ≤ Upright.cost (V 0) q + σ

/-- The displacement of p from a to b. -/
def disp (p : History) (a b : Layer) : ℝ := (p.site b : ℝ) - p.site a

variable {S : Scales} {F : Shape} {V : ℝ → ℝ} {B₀ J ε e σ s a₀ T y M : ℝ}
  {X : AxisZ} {p : History} {a b c d : Layer} {l : ℝ}

namespace Env
variable (g : Env S F V B₀ J ε e σ s a₀ T y M X p)
include g

lemma pos (hl : s ≤ l) : 0 < l := (g.phys.t₀_pos.trans_le g.base).trans_le hl
lemma Bpos (hl : s ≤ l) : 0 < S.B l := g.phys.pos l (g.pos hl)
lemma Wpos (hl : s ≤ l) : 0 < S.W l := g.phys.W_pos (g.pos hl)
lemma eps_le : ε ≤ 1/40 := by nlinarith [g.small, g.jump, g.eps]
lemma Cpos : 0 < F.C := zero_lt_one.trans_le g.shape.C_ge

/-- E:tt-linear, solved for the displacement. -/
lemma solve (hl : s ≤ l) {G x : ℝ} (hG : 0 ≤ G) (h : F.Φ l x ≤ G * S.B l) :
    |x| ≤ (1 + F.C*G) * S.W l := by
  have hW := g.Wpos hl
  have hC := g.Cpos
  rcases le_or_gt (S.W l) |x| with h1 | h1
  · have h2 := (g.linear l hl x h1).trans h
    rw [div_le_iff₀ hC] at h2
    have h3 : |x| / S.W l ≤ F.C*G := by
      refine le_of_mul_le_mul_left ?_ (g.Bpos hl)
      linarith
    rw [div_le_iff₀ hW] at h3
    nlinarith
  · nlinarith [mul_nonneg (mul_nonneg hC.le hG) hW.le]

/-- The lower bound on the piece of p from a to b, at a scale l. -/
lemma piece (ha : p.On none a) (hb : p.On none b) (hab : a ≤ b)
    (hl : s ≤ l) (hlT : l ≤ T) (hd : time b - time a ≤ l) :
    (1-ε) * F.Φ (time b - time a) (disp p a b) - e * S.B l ≤ Upright.cost (V 0) (p.restrict a b) := by
  obtain ⟨⟨hv, -, -⟩, h1, h2⟩ := cut_endpoints g.cut g.valid ha hb hab
  have h := g.lower l (p.restrict a b) hl hlT hv (g.left.trans (time_mono ha.2.1))
    ((time_mono hb.2.2).trans g.right) hd (.inl (by rw [h1]; exact g.near a ha))
  rw [h1, h2] at h
  exact h

/-- E:tt-parent-slack: replace the piece from a to b between its own ends. -/
lemma parent (ha : p.On none a) (hb : p.On none b) (hab : a ≤ b)
    (hl : s ≤ time b - time a) (hz : |disp p a b| ≤ F.q * (time b - time a)) :
    Upright.cost (V 0) (p.restrict a b) ≤
      (1+ε) * F.Φ (time b - time a) (disp p a b) + e * S.B (time b - time a) + σ := by
  obtain ⟨r, hr, hc⟩ := g.upper a b ha.1 hb.1 (g.left.trans (time_mono ha.2.1))
    ((time_mono hb.2.2).trans g.right) hl (p.site a) (p.site b) (g.near a ha) hz
  have h1 := cut_endpoints g.cut g.valid (on_first g.valid) ha ha.2.1
  have h2 := cut_endpoints g.cut g.valid hb (on_last g.valid) hb.2.2
  obtain ⟨q, hq, hqc⟩ := splice g.additive g.cut h1 hr h2 (V 0)
  rw [at_first g.valid] at hq
  have h3 := g.best q hq
  have h4 := three g.additive g.cut g.valid ha hb hab (V 0)
  simp only [disp]
  linarith

/-- Sum of the three supporting lines, with half the cost of the middle piece kept. -/
lemma lines {w h₁ h₂ h₃ x₁ x₂ x₃ : ℝ} (hw : |w| ≤ F.δ) (h1 : 0 ≤ h₁) (h2 : 0 < h₂) (h3 : 0 ≤ h₃)
    (hx : x₁+x₂+x₃ = (h₁+h₂+h₃)*w) (far : B₀*|w| ≤ |x₂/h₂|) :
    (h₁+h₂+h₃) * F.Φ 1 w + F.Φ h₂ x₂ / 2 ≤ F.Φ h₁ x₁ + F.Φ h₂ x₂ + F.Φ h₃ x₃ := by
  obtain ⟨m, hm⟩ := g.shape.support w hw
  have h4 := g.shape.support_all (fun u => (hm u).1) h1 x₁
  have h5 := g.shape.support_all (fun u => (hm u).1) h3 x₃
  have h6 := mul_le_mul_of_nonneg_left ((hm (x₂/h₂)).2 far) h2.le
  rw [show h₂ * (F.Φ 1 w + m*(x₂/h₂ - w)) = h₂ * F.Φ 1 w + m*(x₂ - h₂*w) by field_simp,
    ← mul_div_assoc, ← g.shape.at_ratio h2 x₂] at h6
  have h7 : m*(x₁ - h₁*w) + m*(x₂ - h₂*w) + m*(x₃ - h₃*w) = 0 := by
    rw [← mul_add, ← mul_add]
    rw [show x₁ - h₁*w + (x₂ - h₂*w) + (x₃ - h₃*w) = 0 by linarith, mul_zero]
  linarith

/-- A subinterval much faster than its parent has cost of the order of the errors. -/
lemma fast (hB : 1 < B₀) (ha : p.On none a) (hb : p.On none b) (hc : p.On none c)
    (hd : p.On none d) (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b)
    (hs : s ≤ time d - time c) (hJ : time b - time a ≤ J*(time d - time c))
    (hz : |disp p a b| ≤ F.δ * (time b - time a))
    (far : B₀ * (|disp p a b| / (time b - time a)) ≤ |disp p c d| / (time d - time c)) :
    F.Φ (time d - time c) (disp p c d) ≤ 4*(4*e*S.B (time b - time a) + σ) := by
  have t1 := time_mono hac
  have t2 := time_mono hdb
  have hl : s ≤ time b - time a := by linarith
  have hl0 := g.pos hl
  have hh0 := g.pos hs
  have hlT : time b - time a ≤ T := by
    linarith [g.left, g.right, time_mono ha.2.1, time_mono hb.2.2]
  let w := disp p a b / (time b - time a)
  have hw : |w| = |disp p a b| / (time b - time a) := by rw [abs_div, abs_of_pos hl0]
  have hwδ : |w| ≤ F.δ := by rw [hw, div_le_iff₀ hl0]; exact hz
  have hzq : |disp p a b| ≤ F.q * (time b - time a) := by
    refine hz.trans (mul_le_mul_of_nonneg_right ?_ hl0.le)
    nlinarith [g.shape.small, g.shape.δ_pos]
  have hw' : |disp p c d / (time d - time c)| = |disp p c d| / (time d - time c) := by
    rw [abs_div, abs_of_pos hh0]
  have h0 := g.parent ha hb (hac.trans (hcd.trans hdb)) hl hzq
  have e0 := g.shape.at_ratio hl0 (disp p a b)
  have p1 := g.piece ha hc hac hl hlT (by linarith)
  have p2 := g.piece hc hd hcd hl hlT (by linarith)
  have p3 := g.piece hd hb hdb hl hlT (by linarith)
  have c1 := cut_sum g.additive g.cut g.valid ha hc hb hac (hcd.trans hdb) (V 0)
  have c2 := cut_sum g.additive g.cut g.valid hc hd hb hcd hdb (V 0)
  have h1 := g.lines (w := w) (h₁ := time c - time a) (h₂ := time d - time c)
    (h₃ := time b - time d) (x₁ := disp p a c) (x₂ := disp p c d) (x₃ := disp p d b) hwδ
    (by linarith) hh0 (by linarith)
    (by
      rw [show time c - time a + (time d - time c) + (time b - time d) = time b - time a by ring]
      simp only [w]
      rw [mul_div_cancel₀ _ hl0.ne']
      simp only [disp]; ring)
    (by rw [hw, hw']; exact far)
  rw [show time c - time a + (time d - time c) + (time b - time d) = time b - time a by ring] at h1
  have h2 : (time b - time a) * F.Φ 1 w ≤ J * F.Φ (time d - time c) (disp p c d) := by
    have h3 : F.Φ 1 w ≤ F.Φ 1 (disp p c d / (time d - time c)) := by
      refine g.shape.mono_speed g.even zero_le_one ?_
      rw [hw, hw']
      refine le_trans ?_ far
      exact le_mul_of_one_le_left (by positivity) hB.le
    rw [g.shape.at_ratio hh0]
    calc _ ≤ J*(time d - time c) * F.Φ 1 (disp p c d / (time d - time c)) :=
          mul_le_mul hJ h3 (g.shape.nonneg _ _ zero_le_one) (by nlinarith [g.jump])
      _ = _ := by ring
  have h4 := g.shape.nonneg (time d - time c) (disp p c d) hh0.le
  have h5 := g.shape.nonneg 1 w zero_le_one
  have h6 : 0 ≤ (time b - time a) * F.Φ 1 w := mul_nonneg hl0.le h5
  have h7 := mul_le_mul_of_nonneg_left h2 g.eps.le
  have h8 := mul_le_mul_of_nonneg_right g.small h4
  have h9 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1-ε by linarith [g.eps_le])
  have h10 := mul_le_mul_of_nonneg_right g.eps_le h4
  rw [e0] at h0
  change _ ≤ (1+ε) * ((time b - time a) * F.Φ 1 w) + _ + σ at h0
  nlinarith

end Env

end TetrominoDeposition.Sh.Upright.Ordinary
