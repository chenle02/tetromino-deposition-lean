/-
Le Chen. T:sh-order, I11a. P:sh-bar-count A1. Book, Chapter 20. Descent through nested
intervals. Adapted to the bar reward from Shells.Intervals.Descent.
-/
module

public import TetrominoDeposition.Sh.UprightOrdinaryProofStep
public import TetrominoDeposition.Shells.Intervals.Extend
public import TetrominoDeposition.Shells.Intervals.Test

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Upright.Ordinary

open Shells Shells.Variables

open Cell (AxisZ)
open Shells.Intervals (extend slope_le)

variable {S : Scales} {F : Shape} {V : ℝ → ℝ} {B₀ J ε e σ s a₀ T y M K : ℝ}
  {X : AxisZ} {p : History} {a b c d : Layer} {l : ℝ}

namespace Env
variable (g : Env S F V B₀ J ε e σ s a₀ T y M X p)
include g

lemma Bmono (hl : s ≤ l) : S.B s ≤ S.B l :=
  g.phys.mono (mem_Ioi.mpr (g.pos le_rfl)) (mem_Ioi.mpr (g.pos hl)) hl

lemma slackB (hσ : σ ≤ K * S.B s) (hK : 0 ≤ K) (hl : s ≤ l) : σ ≤ K * S.B l :=
  hσ.trans (mul_le_mul_of_nonneg_left (g.Bmono hl) hK)

/-- The two cases of the step. The first bound is absolute. The second one
improves at the ratio J and loses at most B₀ at a smaller ratio. -/
lemma step (hB : 1 < B₀) (hr : B₀ * (S.R * J^S.b)^2 ≤ J/4) (hK : 0 ≤ K) (hσ : σ ≤ K * S.B s)
    (ha : p.On none a) (hb : p.On none b) (hc : p.On none c) (hd : p.On none d)
    (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b)
    (hs : s ≤ time d - time c) (hJ : time b - time a ≤ J*(time d - time c))
    (hz : |disp p a b| ≤ F.δ * (time b - time a)) {Y : ℝ} (hY : 0 ≤ Y)
    (hY' : |disp p a b| ≤ Y * S.W (time b - time a)) :
    |disp p c d| ≤ (1 + 4*F.C*(4+K)*J) * e * S.W (time d - time c) ∨
      |disp p c d| ≤ B₀ * Y * S.W (time d - time c) ∧
      (time b - time a = J*(time d - time c) → |disp p c d| ≤ Y * S.W (time d - time c)) := by
  have hle : time d - time c ≤ time b - time a := by linarith [time_mono hac, time_mono hdb]
  have hl := hs.trans hle
  have hl0 := g.pos hl
  have hh0 := g.pos hs
  have hW := g.Wpos hs
  have hj : 0 < J := by linarith [g.jump]
  have ht := g.base.trans hs
  rcases le_or_gt (B₀ * (|disp p a b| / (time b - time a)))
      (|disp p c d| / (time d - time c)) with far | near
  · left
    have h1 := g.fast hB ha hb hc hd hac hcd hdb hs hJ hz far
    have h2 := g.slackB hσ hK hl
    have hBh := g.Bpos hs
    have h3 : S.B (time b - time a) ≤ J * S.B (time d - time c) := by
      have h4 := (g.phys.ratios _ _ ht hle).2.2
      rw [div_le_iff₀ hBh] at h4
      refine h4.trans (mul_le_mul_of_nonneg_right ?_ hBh.le)
      have h5 : (time b - time a)/(time d - time c) ≤ J := (div_le_iff₀ hh0).mpr hJ
      refine Real.sqrt_le_iff.mpr ⟨hj.le, h5.trans ?_⟩
      nlinarith [g.jump]
    have hBl := g.Bpos hl
    have h6 : F.Φ (time d - time c) (disp p c d) ≤
        (4*(4+K)*J*e) * S.B (time d - time c) := by
      refine h1.trans ?_
      calc 4*(4*e*S.B (time b - time a) + σ) ≤ 4*((4+K)*e*S.B (time b - time a)) := by
            nlinarith [mul_nonneg hK hBl.le, g.one, mul_nonneg (mul_nonneg hK hBl.le)
              (show 0 ≤ e-1 by linarith [g.one])]
        _ ≤ 4*((4+K)*e*(J * S.B (time d - time c))) := by
            have := g.one
            gcongr
        _ = _ := by ring
    have he := g.one
    refine (g.solve hs (by positivity) h6).trans (mul_le_mul_of_nonneg_right ?_ hW.le)
    have hC := g.Cpos
    nlinarith
  · right
    have hB0 : 0 < B₀ := by linarith
    have h1 : |disp p c d| ≤ B₀ * ((time d - time c)/(time b - time a)) *
        (Y * S.W (time b - time a)) := by
      rw [div_lt_iff₀ hh0] at near
      calc |disp p c d| ≤ B₀ * (|disp p a b| / (time b - time a)) * (time d - time c) := near.le
        _ = B₀ * ((time d - time c)/(time b - time a)) * |disp p a b| := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hY' (by positivity)
    refine ⟨h1.trans ?_, fun he => h1.trans ?_⟩
    · have h2 := g.phys.upperWidth ht hle
      calc _ ≤ B₀ * ((time d - time c)/(time b - time a)) *
            (Y * ((time b - time a)/(time d - time c) * S.W (time d - time c))) := by gcongr
        _ = _ := by field_simp
    · have h2 := g.phys.smallWidth ht hle
      have h3 : (time b - time a)/(time d - time c) = J := by rw [he]; field_simp
      have h4 : (time d - time c)/(time b - time a) = 1/J := by rw [he]; field_simp
      rw [h3] at h2
      rw [h4]
      calc _ ≤ B₀ * (1/J) * (Y * ((S.R * J^S.b)^2 * S.W (time d - time c))) := by gcongr
        _ = (B₀ * (S.R * J^S.b)^2) / J * (Y * S.W (time d - time c)) := by ring
        _ ≤ 1 * (Y * S.W (time d - time c)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [div_le_one hj]; linarith
        _ = _ := one_mul _

/-- The induction over the lengths q J^{-i}, and one last step to any length. -/
lemma descend (hB : 1 < B₀) (hr : B₀ * (S.R * J^S.b)^2 ≤ J/4) (hK : 0 ≤ K)
    (hσ : σ ≤ K * S.B s) {Y : ℝ} (h1 : (1 + 4*F.C*(4+K)*J) * e ≤ Y)
    (full : ∀ a b, p.On none a → p.On none b → |disp p a b| ≤ Y * S.W p.duration)
    (test : Y / F.δ * S.W s ≤ s) (ha : p.On none a) (hb : p.On none b) (hab : a ≤ b)
    (hs : s ≤ time b - time a) : |disp p a b| ≤ B₀ * Y * S.W (time b - time a) := by
  have hj : 1 < J := by linarith [g.jump]
  have hj0 : 0 < J := by linarith
  have hδ := g.shape.δ_pos
  have hC := g.Cpos
  have hY : 0 < Y := lt_of_lt_of_le (by have := g.one; positivity) h1
  have slow {l x : ℝ} (hl : s ≤ l) (hx : |x| ≤ Y * S.W l) : |x| ≤ F.δ * l := by
    have h2 := slope_le g.phys g.base hl test (by positivity)
    rw [div_mul_eq_mul_div, div_le_iff₀ hδ] at h2
    linarith
  have hq : ∀ {a b}, p.On none a → p.On none b → time b - time a ≤ p.duration := by
    intro a b ha hb
    change _ ≤ time p.last - time p.first
    linarith [time_mono ha.2.1, time_mono hb.2.2]
  have main : ∀ i : ℕ, ∀ a b, p.On none a → p.On none b → a ≤ b →
      time b - time a = p.duration / J^i → s ≤ time b - time a →
      |disp p a b| ≤ Y * S.W (time b - time a) := by
    intro i
    induction i with
    | zero =>
      intro a b ha hb _ he _
      rw [he, pow_zero, div_one]
      exact full a b ha hb
    | succ i ih =>
      intro c d hc hd hcd he hs
      have hl : p.duration / J^i = J * (time d - time c) := by
        rw [he, pow_succ, ← div_div, mul_div_cancel₀ _ hj0.ne']
      have h0 := g.pos hs
      have hle : time d - time c ≤ p.duration / J^i := by rw [hl]; nlinarith
      have hd0 : 0 ≤ p.duration := by
        have := time_mono g.valid.2.2.1
        change 0 ≤ time p.last - time p.first
        linarith
      obtain ⟨a, b, ha, hb, hac, hdb, hlen⟩ := extend g.valid hc hd hle
        (div_le_self hd0 (one_le_pow₀ hj.le))
      have h2 := ih a b ha hb (hac.trans (hcd.trans hdb)) hlen (by rw [hlen]; linarith)
      have hsl : s ≤ time b - time a := by rw [hlen]; linarith
      rcases g.step hB hr hK hσ ha hb hc hd hac hcd hdb hs (by rw [hlen, hl])
        (slow hsl h2) hY.le h2 with h3 | h3
      · exact h3.trans (mul_le_mul_of_nonneg_right h1 (g.Wpos hs).le)
      · exact h3.2 (by rw [hlen, hl])
  have h0 := g.pos hs
  obtain ⟨i, hi, hi'⟩ := exists_nat_pow_near ((one_le_div h0).mpr (hq ha hb)) hj
  have hp : 0 < J^i := by positivity
  rw [le_div_iff₀ h0] at hi
  rw [div_lt_iff₀ h0] at hi'
  have hle : time b - time a ≤ p.duration / J^i := by rw [le_div_iff₀ hp]; linarith
  have hd0 : 0 ≤ p.duration := h0.le.trans (hq ha hb)
  obtain ⟨c, d, hc, hd, hca, hbd, hlen⟩ := extend g.valid ha hb hle
    (div_le_self hd0 (one_le_pow₀ hj.le))
  have hsl : s ≤ time d - time c := by rw [hlen]; linarith
  have h2 := main i c d hc hd (hca.trans (hab.trans hbd)) hlen hsl
  rcases g.step hB hr hK hσ hc hd ha hb hca hab hbd hs
    (by rw [hlen, div_le_iff₀ hp]; rw [pow_succ] at hi'; linarith)
    (slow hsl h2) hY.le h2 with h3 | h3
  · refine h3.trans (mul_le_mul_of_nonneg_right (h1.trans ?_) (g.Wpos hs).le)
    nlinarith
  · exact h3.1

/-- Split at each visited site: a cost of order G gives a range of order G. -/
lemma visits (ha : p.On none a) (hb : p.On none b) (hc : p.On none c) (hac : a ≤ c) (hcb : c ≤ b)
    (hs : s ≤ time b - time a) {G : ℝ} (hG : 0 ≤ G)
    (cost : Upright.cost (V 0) (p.restrict a b) ≤ G * S.B (time b - time a)) :
    |disp p a c| ≤ (1 + F.C*(2*(G+2*e))) * S.W (time b - time a) := by
  have t1 := time_mono hac
  have t2 := time_mono hcb
  have hlT : time b - time a ≤ T := by
    linarith [g.left, g.right, time_mono ha.2.1, time_mono hb.2.2]
  have p1 := g.piece ha hc hac hs hlT (by linarith)
  have p2 := g.piece hc hb hcb hs hlT (by linarith)
  have h1 := cut_sum g.additive g.cut g.valid ha hc hb hac hcb (V 0)
  have h2 := g.shape.decreasing (time c - time a) (time b - time a) (disp p a c)
    (by linarith) (by linarith)
  have h3 := g.shape.nonneg (time b - time c) (disp p c b) (by linarith)
  have h4 := g.shape.nonneg (time b - time a) (disp p a c) (g.pos hs).le
  have he := g.eps_le
  have h5 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1-ε by linarith)
  have h6 := mul_nonneg (show 0 ≤ 1-ε by linarith) h3
  have h7 := mul_le_mul_of_nonneg_right he h4
  have he1 := g.one
  refine g.solve hs (by linarith) ?_
  nlinarith

/-- The last paragraph of the proof. The final constant is polynomial in e. -/
lemma conclude (hK : 0 ≤ K) (hσ : σ ≤ K * S.B s) {Z : ℝ} (hZ : 1 ≤ Z)
    (poly : ∀ l, s ≤ l → ∀ x, |x| ≤ F.q*l → F.Φ l x ≤ F.C * S.B l * (1 + |x|/S.W l)^F.m)
    (test : Z*e / F.q * S.W s ≤ s)
    (bound : ∀ a b, p.On none a → p.On none b → a ≤ b → s ≤ time b - time a →
      |disp p a b| ≤ Z*e * S.W (time b - time a)) :
    Portions S (V 0) s
      (2*(1 + F.C*(2*(2*F.C*(1+Z)^F.m + 3 + K))) * e^(F.m+1)) p := by
  intro a b ha hb hab h hs
  have he := g.one
  have hC := g.Cpos
  have hq := g.shape.q_pos
  have hB := g.Bpos hs
  have hW := g.Wpos hs
  have hlT : time b - time a ≤ T := by
    linarith [g.left, g.right, time_mono ha.2.1, time_mono hb.2.2]
  let G := (2*F.C*(1+Z)^F.m + 1 + K) * e^(F.m+1)
  have hz := bound a b ha hb hab hs
  have hz' : |disp p a b| ≤ F.q * (time b - time a) := by
    have h2 := slope_le g.phys g.base hs test (by positivity)
    rw [div_mul_eq_mul_div, div_le_iff₀ hq] at h2
    linarith
  have hem : e ≤ e^(F.m+1) := le_self_pow₀ he (by omega)
  have h1 : F.Φ (time b - time a) (disp p a b) ≤
      F.C*(1+Z)^F.m * e^(F.m+1) * S.B (time b - time a) := by
    refine (poly _ hs _ hz').trans ?_
    have h2 : 1 + |disp p a b| / S.W (time b - time a) ≤ (1+Z)*e := by
      have := (div_le_iff₀ hW).mpr hz
      nlinarith
    calc _ ≤ F.C * S.B (time b - time a) * ((1+Z)*e)^F.m := by gcongr
      _ = F.C*(1+Z)^F.m * e^F.m * S.B (time b - time a) := by rw [mul_pow]; ring
      _ ≤ _ := by gcongr; omega
  have hup : Upright.cost (V 0) (p.restrict a b) ≤ G * S.B (time b - time a) := by
    have h2 := g.parent ha hb hab hs hz'
    have h3 := g.slackB hσ hK hs
    have h4 := g.shape.nonneg (time b - time a) (disp p a b) (g.pos hs).le
    have h5 := mul_le_mul_of_nonneg_right g.eps_le h4
    have h6 : e * S.B (time b - time a) ≤ e^(F.m+1) * S.B (time b - time a) :=
      mul_le_mul_of_nonneg_right hem hB.le
    have h7 : K * S.B (time b - time a) ≤ K * (e^(F.m+1) * S.B (time b - time a)) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hB.le (one_le_pow₀ he)) hK
    simp only [G]
    nlinarith
  have hlo : -(e * S.B (time b - time a)) ≤ Upright.cost (V 0) (p.restrict a b) := by
    have h2 := g.piece ha hb hab hs hlT le_rfl
    have h3 := mul_nonneg (show 0 ≤ 1-ε by linarith [g.eps_le])
      (g.shape.nonneg (time b - time a) (disp p a b) (g.pos hs).le)
    linarith
  have hG : 0 ≤ G := by positivity
  have hD : 0 ≤ F.C*(1+Z)^F.m := by positivity
  have hEp : 1 ≤ e^(F.m+1) := one_le_pow₀ he
  have hCge := g.shape.C_ge
  have hin : G + 2*e ≤ (2*F.C*(1+Z)^F.m + 3 + K) * e^(F.m+1) := by
    simp only [G]; linarith
  have hG2 : 0 ≤ (2*F.C*(1+Z)^F.m + 3 + K) * e^(F.m+1) := by positivity
  have hfac : (1 + F.C*(2*(G+2*e))) ≤
      (1 + F.C*(2*(2*F.C*(1+Z)^F.m + 3 + K))) * e^(F.m+1) := by
    have := mul_le_mul_of_nonneg_left hin (show 0 ≤ 2*F.C by linarith)
    linarith
  have hbig : G ≤ 2*(1 + F.C*(2*(2*F.C*(1+Z)^F.m + 3 + K))) * e^(F.m+1) := by
    have h8 := mul_le_mul_of_nonneg_right hCge (show 0 ≤ 2*(G+2*e) by linarith)
    linarith
  refine ⟨?_, ?_⟩
  · refine (abs_le.mpr ⟨?_, hup⟩).trans (mul_le_mul_of_nonneg_right hbig hB.le)
    have h9 : e ≤ G := by
      refine hem.trans (le_mul_of_one_le_left (by linarith) ?_)
      nlinarith
    nlinarith
  · intro c d hc hd hcI hdI
    have h2 := (g.visits ha hb hc hcI.1 hcI.2 hs hG hup).trans
      (mul_le_mul_of_nonneg_right hfac hW.le)
    have h3 := (g.visits ha hb hd hdI.1 hdI.2 hs hG hup).trans
      (mul_le_mul_of_nonneg_right hfac hW.le)
    have h4 : (p.site c : ℝ) - p.site d = disp p a c - disp p a d := by simp only [disp]; ring
    rw [h4]
    refine (abs_sub _ _).trans ?_
    change _ ≤ 2*(1 + F.C*(2*(2*F.C*(1+Z)^F.m + 3 + K))) * e^(F.m+1) * S.W (time b - time a)
    linarith

end Env

end TetrominoDeposition.Sh.Upright.Ordinary
