/-
Le Chen. Tightness of all maximizing starts from the stationary profile. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.GapStationaryWinnerPoint

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter

namespace TetrominoDeposition.Ages.Diagram

open Graphical Cell

namespace GapRow
universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
  {ν : Measure (Profile ℝ)} {cap : ℝ}

private lemma choose_probe {k ε : ℝ} (hk : 0 < k) (K : ℝ) (he : 0 < ε) :
    ∃ z : ℝ, 1 ≤ z ∧ 4*K*Real.exp (-k*z) ≤ ε/4 := by
  let z := max 1 ((16*K/ε)/k)
  have hz : 16*K/ε ≤ k*z := (div_le_iff₀' hk).mp (le_max_right _ _)
  refine ⟨z,le_max_left _ _,?_⟩
  rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  linarith only [(div_le_iff₀ he).mp hz,mul_le_mul_of_nonneg_left
    (Real.add_one_le_exp (k*z)) he.le,he]

private lemma two_sides {t r : ℝ} {y : ℤ} (hy : 0 < y) (hr : |(y:ℝ)| ≤ r) :
    {u : Profile ℝ × Ω | ∃ (i : ℤ) (q : ℝ), X.HasScore 0 t 0 i 0 u.2 q ∧
      X.evolve t u.1 u.2 0 = u.1 i + q ∧ 2*r < |(i:ℝ)|} ⊆
      beyond X t y ∪ beyond X t (-y) := by
  rintro u ⟨i,q,hi,hq,hfar⟩
  have h : 2*|(y:ℝ)| < |(i:ℝ)| := (mul_le_mul_of_nonneg_left hr zero_le_two).trans_lt hfar
  rcases lt_trichotomy 0 i with hpos|rfl|hneg
  · exact .inl ⟨i,q,hi,hq,h,.inl ⟨hy,hpos⟩⟩
  · rw [Int.cast_zero,abs_zero] at h
    exact (not_lt_of_ge (by positivity) h).elim
  · exact .inr ⟨i,q,hi,hq,by simpa only [Int.cast_neg,abs_neg] using h,
      .inr ⟨neg_neg_of_pos hy,hneg⟩⟩

lemma winner_tight (Y : X.GapRow ν cap) (G : X.GapSetup ν cap) {ε : ℝ} (he : 0 < ε) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ n in atTop,
      (ν.prod X.law).real {u | ∃ (i : ℤ) (q : ℝ),
        X.HasScore 0 (Y.time n) 0 i 0 u.2 q ∧
        X.evolve (Y.time n) u.1 u.2 0 = u.1 i + q ∧ A*Y.W n < |(i:ℝ)|} ≤
      ε + 2*ν.real {P | 1/8 < |Y.S n P|} := by
  have hν := G.limit.1
  obtain ⟨z,hz,hz'⟩ := choose_probe G.hk G.K he
  obtain ⟨m,hm⟩ := exists_nat_gt (16+64*z*G.K)
  have hz₀ := zero_lt_one.trans_le hz
  have hm₁ : 1 ≤ (m:ℝ) := by linarith only [hm,mul_pos hz₀ G.hK]
  refine ⟨2*(m:ℝ),by linarith only [hm₁],?_⟩
  filter_upwards [Y.point_small hm₁ zero_lt_one (show 0 < ε/4 by positivity) G] with n hp
  obtain ⟨y,hy,hy'⟩ := Y.time_site G hm₁ n
  have hB := G.B_pos (Y.one n)
  have hy₀ : 0 < y := by
    have h : 0 < (m:ℝ)/2*Y.B n := by positivity
    exact Int.cast_pos.mp (pos_of_mul_pos_left (h.trans_le hy') (G.H_pos (Y.one n)).le)
  obtain ⟨l,D,_,hD,hl,_,hD',_,htail,_⟩ :=
    flat_terminal G.scores G.ha G.horizons (Y.one n)
  have hsite : 8*Y.B n+32*(z*D) ≤ |(y:ℝ)| * Y.H n := by
    rw [abs_of_pos (Int.cast_pos.mpr hy₀)]
    have hu : D ≤ G.K*Y.B n := hD'
    refine le_trans ?_ hy'
    linarith only [mul_le_mul_of_nonneg_left hu hz₀.le,mul_le_mul_of_nonneg_right hm.le hB.le]
  have hr := Y.beyond_bound G hz hl hD htail y hsite (hp y hy)
  have hleft := Y.beyond_bound G hz hl hD htail (-y)
    (by simpa only [Int.cast_neg,abs_neg] using hsite)
    (hp (-y) (by simpa only [Int.cast_neg,abs_neg] using hy))
  simp only [mul_assoc 2 (m:ℝ)]
  refine (measureReal_mono (two_sides hy₀ hy)).trans
    ((measureReal_union_le _ _).trans ((add_le_add hr hleft).trans ?_))
  linarith only [hz']

end GapRow

end TetrominoDeposition.Ages.Diagram
