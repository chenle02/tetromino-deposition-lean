/-
Le Chen. T:sh-order, I11a. P:sh-bar-count A1. Book, Chapter 20. Confinement of the two
ends and of all visits. Adapted to the bar reward from Shells.Intervals.Confine.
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

variable {S : Scales} {F : Shape} {V : ℝ → ℝ} {B₀ ε e e' σ s a T y M K : ℝ}
  {X : AxisZ} {p : History} {b c d : Layer} {l : ℝ}

lemma Lower.mono {v : ℝ} (f : S.Physical V) (h : Lower S F v ε e a T s y M X) (hs : 0 < s)
    (he : e ≤ e') : Lower S F v ε e' a T s y M X := by
  intro l p h1 h2 h3 h4 h5 h6 h7
  have := mul_le_mul_of_nonneg_right he (f.pos l (hs.trans_le h1)).le
  linarith [h l p h1 h2 h3 h4 h5 h6 h7]

lemma Upper.mono {v : ℝ} (f : S.Physical V) (h : Upper S F v ε e a T s y M X) (hs : 0 < s)
    (he : e ≤ e') : Upper S F v ε e' a T s y M X := by
  intro c d h1 h2 h3 h4 l h5 i j h6 h7
  obtain ⟨p, hp, hc⟩ := h c d h1 h2 h3 h4 h5 i j h6 h7
  have := mul_le_mul_of_nonneg_right he (f.pos l (hs.trans_le h5)).le
  exact ⟨p, hp, by linarith⟩

/-- E:tt-linear at one length, solved for the displacement. -/
lemma solve_at (g : F.Valid S V B₀) (hB : 0 < S.B l) (hW : 0 < S.W l)
    (linear : ∀ x, S.W l ≤ |x| → S.B l * (|x| / S.W l) / F.C ≤ F.Φ l x)
    {G x : ℝ} (hG : 0 ≤ G) (h : F.Φ l x ≤ G * S.B l) : |x| ≤ (1 + F.C*G) * S.W l := by
  have hC : 0 < F.C := zero_lt_one.trans_le g.C_ge
  rcases le_or_gt (S.W l) |x| with h1 | h1
  · have h2 := (linear x h1).trans h
    rw [div_le_iff₀ hC] at h2
    have h3 : |x| / S.W l ≤ F.C*G := by
      refine le_of_mul_le_mul_left ?_ hB
      linarith
    rw [div_le_iff₀ hW] at h3
    nlinarith
  · nlinarith [mul_nonneg (mul_nonneg hC.le hG) hW.le]

/-- The cost of the whole path, and its final site from its initial one. -/
lemma confine_end (f : S.Physical V) (g : F.Valid S V B₀) (hε' : ε ≤ 1/2)
    (he : 1 ≤ e) (hs : S.t₀ ≤ s) (hK : 0 ≤ K) (low : Lower S F (V 0) ε e a T s y M X)
    (up : Upper S F (V 0) ε e a T s y M X) (hc : IsLayer none c) (hd : IsLayer none d)
    (ha : a ≤ time c) (hb : time d ≤ a+T) (hl : s ≤ time d - time c)
    (linear : ∀ x, S.W (time d - time c) ≤ |x| →
      S.B (time d - time c) * (|x| / S.W (time d - time c)) / F.C ≤ F.Φ (time d - time c) x)
    (poly : ∀ x, |x| ≤ F.q*(time d - time c) → F.Φ (time d - time c) x ≤
      F.C * S.B (time d - time c) * (1 + |x|/S.W (time d - time c))^F.m)
    (cone : K * S.W (time d - time c) ≤ F.q * (time d - time c))
    (near : |(p.start:ℝ)-y| ≤ M) (hσ : σ ≤ K * S.B (time d - time c))
    (h : Tested X c d (V 0) (K * S.W (time d - time c)) σ p) :
    Upright.cost (V 0) p ≤ (2*F.C*(1+K)^F.m + 1 + K) * e * S.B (time d - time c) ∧
    |(p.finish:ℝ)-p.start| ≤
      (1 + F.C*(2*(2*F.C*(1+K)^F.m + 2 + K))) * e * S.W (time d - time c) := by
  obtain ⟨⟨hp, rfl, rfl⟩, h⟩ := h
  set l := time p.last - time p.first with hldef
  have hl0 : 0 < l := (f.t₀_pos.trans_le hs).trans_le hl
  have hB := f.pos l hl0
  have hW := f.W_pos hl0
  have hC : 0 < F.C := zero_lt_one.trans_le g.C_ge
  have hq := g.q_pos
  have hD : 0 ≤ 2*F.C*(1+K)^F.m := by positivity
  have hcost : Upright.cost (V 0) p ≤ (2*F.C*(1+K)^F.m + 1 + K) * e * S.B l := by
    have key : ∀ j : ℤ, |(j:ℝ)-p.start| ≤ K * S.W l →
        ∃ r, Endpoints X none p.first p.last p.start j r ∧
          Upright.cost (V 0) r ≤ (2*F.C*(1+K)^F.m) * S.B l + e * S.B l := by
      intro j hj
      obtain ⟨r, hr, hrc⟩ := up p.first p.last hc hd ha hb hl p.start j near (hj.trans cone)
      refine ⟨r, hr, hrc.trans (add_le_add_left ?_ _)⟩
      have h1 := poly _ (hj.trans cone)
      have h2 : (1 + |(j:ℝ)-p.start|/S.W l)^F.m ≤ (1+K)^F.m := by
        have := (div_le_iff₀ hW).mpr hj
        gcongr
      have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ F.C * S.B l))
      have h4 := g.nonneg l ((j:ℝ)-p.start) hl0.le
      change (1+ε) * F.Φ l _ ≤ _
      nlinarith
    have h5 : Upright.cost (V 0) p ≤ (2*F.C*(1+K)^F.m) * S.B l + e * S.B l + σ := by
      rcases h with h | ⟨hj, h⟩
      · obtain ⟨r, hr, hrc⟩ := key p.start (by rw [sub_self, abs_zero]; positivity)
        linarith [h r hr.1 hr.2.1]
      · obtain ⟨r, hr, hrc⟩ := key p.finish hj
        linarith [h r hr]
    have h6 := mul_nonneg (mul_nonneg hD hB.le) (sub_nonneg.mpr he)
    have h7 := mul_nonneg (mul_nonneg hK hB.le) (sub_nonneg.mpr he)
    linarith
  refine ⟨hcost, ?_⟩
  have h1 := low l p hl (by linarith) hp ha hb le_rfl (.inl near)
  change (1-ε) * F.Φ l _ - _ ≤ _ at h1
  have h2 := g.nonneg l ((p.finish:ℝ)-p.start) hl0.le
  have h3 := mul_le_mul_of_nonneg_right hε' h2
  refine (solve_at g hB hW linear (G := 2*(2*F.C*(1+K)^F.m + 2 + K)*e) (by positivity)
    (by linarith)).trans (mul_le_mul_of_nonneg_right ?_ hW.le)
  linarith

/-- All visited sites, once both ends are near. -/
lemma confine_all (additive : Bar.BarRewardJoin) (f : S.Physical V) (g : F.Valid S V B₀) (hε' : ε ≤ 1/2)
    (he : 1 ≤ e) (hs : S.t₀ ≤ s) (hcut : Cutting X) (low : Lower S F (V 0) ε e a T s y M X)
    (hp : p.Valid X none) (ha : a ≤ time p.first) (hb : time p.last ≤ a+T)
    (hl : s ≤ p.duration)
    (linear : ∀ x, S.W p.duration ≤ |x| →
      S.B p.duration * (|x| / S.W p.duration) / F.C ≤ F.Φ p.duration x)
    (h1 : |(p.start:ℝ)-y| ≤ M) (h2 : |(p.finish:ℝ)-y| ≤ M) {G : ℝ} (hG : 0 ≤ G)
    (cost : Upright.cost (V 0) p ≤ G * e * S.B p.duration) (hc : p.On none b) :
    |(p.site b : ℝ) - p.start| ≤ (1 + F.C*(2*(G+2))) * e * S.W p.duration := by
  have hl0 : 0 < p.duration := (f.t₀_pos.trans_le hs).trans_le hl
  have hB := f.pos _ hl0
  have hW := f.W_pos hl0
  have hC : 0 < F.C := zero_lt_one.trans_le g.C_ge
  have t1 := time_mono hc.2.1
  have t2 := time_mono hc.2.2
  have hdur : p.duration = time p.last - time p.first := rfl
  obtain ⟨⟨v1, -, -⟩, i1, j1⟩ := cut_endpoints hcut hp (on_first hp) hc hc.2.1
  obtain ⟨⟨v2, -, -⟩, i2, j2⟩ := cut_endpoints hcut hp hc (on_last hp) hc.2.2
  have hlT : p.duration ≤ T := by linarith
  have p1 := low p.duration (p.restrict p.first b) hl hlT v1 ha (t2.trans hb)
    (show time b - time p.first ≤ _ by linarith) (.inl (by rw [i1, at_first hp]; exact h1))
  have p2 := low p.duration (p.restrict b p.last) hl hlT v2 (ha.trans t1) hb
    (show time p.last - time b ≤ _ by linarith) (.inr (by rw [j2]; exact h2))
  rw [i1, j1, at_first hp] at p1
  have h3 := split_cost additive hcut hp hc (V 0)
  change (1-ε) * F.Φ (time b - time p.first) _ - _ ≤ _ at p1
  change (1-ε) * F.Φ (time p.last - time b) _ - _ ≤ _ at p2
  have h4 := g.decreasing (time b - time p.first) p.duration ((p.site b:ℝ)-p.start)
    (by linarith) (by linarith)
  have h5 := mul_nonneg (show 0 ≤ 1-ε by linarith) (g.nonneg (time p.last - time b)
    (((p.restrict b p.last).finish:ℝ)-(p.restrict b p.last).start) (by linarith))
  have h6 := g.nonneg p.duration ((p.site b:ℝ)-p.start) hl0.le
  have h7 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 1-ε by linarith)
  have h8 := mul_le_mul_of_nonneg_right hε' h6
  refine (solve_at g hB hW linear (G := 2*(G+2)*e) (by positivity)
    (by linarith)).trans (mul_le_mul_of_nonneg_right ?_ hW.le)
  linarith

end TetrominoDeposition.Sh.Upright.Ordinary
