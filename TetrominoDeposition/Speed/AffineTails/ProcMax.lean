/-
Le Chen. Unit (iii) AffineTails: the maximum `maxScore` over a finite set of
outputs `y ∈ J` and finite set of slope offsets `θ ∈ Θ` of `wScoreR` on windows
`(c_x, t]` (cut position `x` real, window `(Real.toNNReal x, t]`). On intervals
free of the finite cone ring times, each score is affine in `x`; used for the
first-passage `sSup` bound without strips.
-/
module

public import TetrominoDeposition.Speed.AffineTails.PiecewiseScore

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open TetrominoDeposition.Graphical TetrominoDeposition.Cell

namespace TetrominoDeposition.Speed
namespace AffineTails

set_option linter.unusedSectionVars false

universe v

variable {S : Type v} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
  {N : S → Counts} {B : S → Bits}

/-- Maximum of window scores over finite output set `J` and slope set `Θ`. -/
def maxScore (P : Measure S) (N : S → Counts) (B : S → Bits)
    (read : Counts × Marks → ScoreField) (u ν : ℝ) (J : Finset ℤ) (Θ : Finset ℝ)
    (t : Time) (x : ℝ) (ω : S) : ℝ :=
  sSup ((fun p : ℤ × ℝ => wScoreR P N B read u ν p.2 p.1 (wCT (Real.toNNReal x) t) ω) ''
    ((J ×ˢ Θ : Finset (ℤ × ℝ)) : Set (ℤ × ℝ)))

lemma maxScore_image_finite (read : Counts × Marks → ScoreField) (u ν : ℝ) (J : Finset ℤ)
    (Θ : Finset ℝ) (t : Time) (x : ℝ) (ω : S) :
    ((fun p : ℤ × ℝ => wScoreR P N B read u ν p.2 p.1 (wCT (Real.toNNReal x) t) ω) ''
      ((J ×ˢ Θ : Finset (ℤ × ℝ)) : Set (ℤ × ℝ))).Finite :=
  (J ×ˢ Θ).finite_toSet.image _

lemma le_maxScore {read : Counts × Marks → ScoreField} {u ν : ℝ} {J : Finset ℤ} {Θ : Finset ℝ}
    {t : Time} {x : ℝ} {ω : S} {y : ℤ} {θ : ℝ} (hy : y ∈ J) (hθ : θ ∈ Θ) :
    wScoreR P N B read u ν θ y (wCT (Real.toNNReal x) t) ω ≤
      maxScore P N B read u ν J Θ t x ω := by
  apply le_csSup ((maxScore_image_finite read u ν J Θ t x ω).bddAbove)
  exact ⟨(y, θ), Finset.mem_product.mpr ⟨hy, hθ⟩, rfl⟩

lemma maxScore_le_of {read : Counts × Marks → ScoreField} {u ν R : ℝ}
    {J : Finset ℤ} {Θ : Finset ℝ} {t : Time} {x : ℝ} {ω : S}
    (hJ : J.Nonempty) (hΘ : Θ.Nonempty)
    (hbound : ∀ y ∈ J, ∀ θ ∈ Θ, wScoreR P N B read u ν θ y (wCT (Real.toNNReal x) t) ω ≤ R) :
    maxScore P N B read u ν J Θ t x ω ≤ R := by
  apply csSup_le
  · obtain ⟨y₀, hy₀⟩ := hJ
    obtain ⟨θ₀, hθ₀⟩ := hΘ
    exact ⟨wScoreR P N B read u ν θ₀ y₀ (wCT (Real.toNNReal x) t) ω,
      ⟨(y₀, θ₀), Finset.mem_product.mpr ⟨hy₀, hθ₀⟩, rfl⟩⟩
  · rintro v ⟨p, hp, rfl⟩
    have hp' := Finset.mem_product.mp hp
    exact hbound p.1 hp'.1 p.2 hp'.2

lemma wScoreR_lt_of_maxScore_gt {read : Counts × Marks → ScoreField} {u ν R : ℝ}
    {J : Finset ℤ} {Θ : Finset ℝ} {t : Time} {x : ℝ} {ω : S}
    (hJ : J.Nonempty) (hΘ : Θ.Nonempty)
    (hgt : R < maxScore P N B read u ν J Θ t x ω) :
    ∃ y ∈ J, ∃ θ ∈ Θ, R < wScoreR P N B read u ν θ y (wCT (Real.toNNReal x) t) ω := by
  by_contra hnone
  push Not at hnone
  have hle := maxScore_le_of hJ hΘ hnone
  linarith

lemma wCT_coe_of_le {x : ℝ} {t : Time} (hx0 : 0 ≤ x) (hxt : x ≤ (t : ℝ)) :
    (wCT (Real.toNNReal x) t).val = (Real.toNNReal x, t) := by
  apply Prod.ext
  · have hc : (Real.toNNReal x : Time) ≤ t := by
      apply (NNReal.coe_le_coe).mp
      rw [Real.coe_toNNReal x hx0]
      exact hxt
    exact min_eq_left hc
  · rfl

lemma wScoreR_sub_eq_on_no_ring {read : Counts × Marks → ScoreField}
    (hread_eq : ∀ n, good n → exactDepth n → ∀ b, read (n, b) = scores n b)
    (u ν θ : ℝ) {ω : S} (hgood : good (N ω)) (he : exactDepth (N ω)) (hreg : regular (N ω))
    {t : Time} {J : Finset ℤ} {x1 x2 : ℝ} (hx10 : 0 ≤ x1) (h12 : x1 ≤ x2) (hx2t : x2 ≤ (t : ℝ))
    (hno : ∀ r ∈ ringTimesSet (N ω) t J, ¬ (x1 < r ∧ r ≤ x2))
    {y : ℤ} (hyJ : y ∈ J) :
    wScoreR P N B read u ν θ y (wCT (Real.toNNReal x1) t) ω -
      wScoreR P N B read u ν θ y (wCT (Real.toNNReal x2) t) ω =
      (x1 - x2) * (velocity P N (marks ∘ B) u + ν * θ) := by
  have hl := lScoreR_eq_of_no_ring (P := P) (N := N) (B := B) hread_eq u ν θ ω hgood he hreg hx10 h12 hx2t hno y hyJ
  have hw1 : (wCT (Real.toNNReal x1) t).val.2 - (wCT (Real.toNNReal x1) t).val.1 =
      (t : ℝ) - x1 := by
    rw [wCT_coe_of_le hx10 (le_trans h12 hx2t)]
    simp only [Real.coe_toNNReal x1 hx10]
  have hw2 : (wCT (Real.toNNReal x2) t).val.2 - (wCT (Real.toNNReal x2) t).val.1 =
      (t : ℝ) - x2 := by
    have hx20 : 0 ≤ x2 := le_trans hx10 h12
    rw [wCT_coe_of_le hx20 hx2t]
    simp only [Real.coe_toNNReal x2 hx20]
  rw [wScoreR_eq_lScoreR_sub, wScoreR_eq_lScoreR_sub, hw1, hw2, hl]
  ring

/-- Next ring time (or horizon `t`) strictly above `x0`: a real `b` with `x0 < b ≤ t`
and no element of `ringTimesSet n t J` in `(x0, x0 + (b - x0)/2]`. -/
lemma exists_gap_above {n : Counts} {t : Time} {J : Finset ℤ} {x0 : ℝ}
    (hreg : regular n) (hx0t : x0 < (t : ℝ)) :
    ∃ b : ℝ, x0 < b ∧ b ≤ (t : ℝ) ∧
      ∀ r ∈ ringTimesSet n t J, ¬ (x0 < r ∧ r ≤ x0 + (b - x0) / 2) := by
  classical
  have hTfin := ringTimesSet_finite (n := n) (t := t) (J := J) hreg
  have ht_in_SA : (t : ℝ) ∈ ((insert (t : ℝ) (hTfin.toFinset)).filter (fun r : ℝ => x0 < r)) := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_insert_self _ _, hx0t⟩
  have hSAne : ((insert (t : ℝ) (hTfin.toFinset)).filter (fun r : ℝ => x0 < r)).Nonempty := ⟨(t : ℝ), ht_in_SA⟩
  have hb_in_SA : (((insert (t : ℝ) (hTfin.toFinset)).filter (fun r : ℝ => x0 < r)).min' hSAne) ∈ ((insert (t : ℝ) (hTfin.toFinset)).filter (fun r : ℝ => x0 < r)) := Finset.min'_mem _ hSAne
  have hb_gt : x0 < (((insert (t : ℝ) (hTfin.toFinset)).filter (fun r : ℝ => x0 < r)).min' hSAne) := (Finset.mem_filter.mp hb_in_SA).2
  have hb_le_t : (((insert (t : ℝ) (hTfin.toFinset)).filter (fun r : ℝ => x0 < r)).min' hSAne) ≤ (t : ℝ) := by
    have hmem : (((insert (t : ℝ) (hTfin.toFinset)).filter (fun r : ℝ => x0 < r)).min' hSAne) ∈ insert (t : ℝ) (hTfin.toFinset) := (Finset.mem_filter.mp hb_in_SA).1
    rcases Finset.mem_insert.mp hmem with heq | hmemT
    · rw [heq]
    · have hr := (Set.Finite.mem_toFinset hTfin).mp hmemT
      obtain ⟨tv, htT, htv⟩ := hr
      have ht' : tv ≤ t ∧ ∃ a₀ ∈ coneAnchors n t J, ring n a₀ tv := htT
      rw [← htv]
      exact_mod_cast ht'.1
  refine ⟨(((insert (t : ℝ) (hTfin.toFinset)).filter (fun r : ℝ => x0 < r)).min' hSAne), hb_gt, hb_le_t, ?_⟩
  intro r hr hrange
  have hr_in_SA : r ∈ ((insert (t : ℝ) (hTfin.toFinset)).filter (fun r : ℝ => x0 < r)) := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_insert_of_mem ((Set.Finite.mem_toFinset hTfin).mpr hr), hrange.1⟩
  have hmin := Finset.min'_le _ r hr_in_SA
  linarith [hrange.2]

lemma maxScore_sub_le_of_no_ring {read : Counts × Marks → ScoreField}
    (hread_eq : ∀ n, good n → exactDepth n → ∀ b, read (n, b) = scores n b)
    (u ν : ℝ) {Θ : Finset ℝ} {J : Finset ℤ} (hJne : J.Nonempty) (hΘne : Θ.Nonempty)
    {ω : S} (hgood : good (N ω)) (he : exactDepth (N ω)) (hreg : regular (N ω))
    {t : Time} {x1 x2 : ℝ} (hx10 : 0 ≤ x1) (h12 : x1 ≤ x2) (hx2t : x2 ≤ (t : ℝ))
    (hno : ∀ r ∈ ringTimesSet (N ω) t J, ¬ (x1 < r ∧ r ≤ x2))
    {G : ℝ} (hG : ∀ θ ∈ Θ, |velocity P N (marks ∘ B) u + ν * θ| ≤ G) :
    maxScore P N B read u ν J Θ t x1 ω - maxScore P N B read u ν J Θ t x2 ω ≤
      (x2 - x1) * G := by
  have hne_img : ((fun p : ℤ × ℝ => wScoreR P N B read u ν p.2 p.1 (wCT (Real.toNNReal x1) t) ω) ''
      ((J ×ˢ Θ : Finset (ℤ × ℝ)) : Set (ℤ × ℝ))).Nonempty := by
    obtain ⟨y₀, hy₀⟩ := hJne
    obtain ⟨θ₀, hθ₀⟩ := hΘne
    exact ⟨wScoreR P N B read u ν θ₀ y₀ (wCT (Real.toNNReal x1) t) ω,
      ⟨(y₀, θ₀), Finset.mem_product.mpr ⟨hy₀, hθ₀⟩, rfl⟩⟩
  have hm_le : maxScore P N B read u ν J Θ t x1 ω ≤
      maxScore P N B read u ν J Θ t x2 ω + (x2 - x1) * G := by
    apply csSup_le hne_img
    rintro v ⟨p, hp, rfl⟩
    have hp' := Finset.mem_product.mp hp
    have hy : p.1 ∈ J := hp'.1
    have hθ : p.2 ∈ Θ := hp'.2
    have hsub := wScoreR_sub_eq_on_no_ring (P := P) (N := N) (B := B) hread_eq u ν p.2 hgood he hreg
      hx10 h12 hx2t hno hy
    have hle2 := le_maxScore (P := P) (N := N) (B := B) (read := read) (u := u) (ν := ν) (J := J) (Θ := Θ)
      (t := t) (x := x2) (ω := ω) (y := p.1) (θ := p.2) hy hθ
    have hgl := abs_le.mp (hG p.2 hθ)
    have hdiff : wScoreR P N B read u ν p.2 p.1 (wCT (Real.toNNReal x1) t) ω -
        wScoreR P N B read u ν p.2 p.1 (wCT (Real.toNNReal x2) t) ω ≤ (x2 - x1) * G := by
      rw [hsub]
      have hnn : (0 : ℝ) ≤ x2 - x1 := by linarith
      nlinarith [mul_le_mul_of_nonneg_left hgl.1 hnn, mul_le_mul_of_nonneg_left hgl.2 hnn]
    linarith
  linarith

/-- At the `sSup` of a nonempty set `Sstop` bounded above with `sSup Sstop < t`, where
points `u` above `sSup Sstop` satisfy `maxScore u <= Thr` and membership in `Sstop`
implies `u >= 0`, the max score at `sSup Sstop` is at most `Thr`. -/
lemma maxScore_at_sSup_le {read : Counts × Marks → ScoreField}
    (hread_eq : ∀ n, good n → exactDepth n → ∀ b, read (n, b) = scores n b)
    (u ν Thr : ℝ) {J : Finset ℤ} {Θ : Finset ℝ} (hJne : J.Nonempty) (hΘne : Θ.Nonempty)
    {ω : S} (hgood : good (N ω)) (he : exactDepth (N ω)) (hreg : regular (N ω))
    {t : Time} {G : ℝ} (hG : ∀ θ ∈ Θ, |velocity P N (marks ∘ B) u + ν * θ| ≤ G) (hG0 : 0 ≤ G)
    {Sstop : Set ℝ} (hSne : Sstop.Nonempty) (hbb : BddAbove Sstop) (hsup_lt : sSup Sstop < (t : ℝ))
    (hmem0 : ∀ u' ∈ Sstop, 0 ≤ u')
    (hnot_above : ∀ u' : ℝ, sSup Sstop < u' → ¬ (Thr < maxScore P N B read u ν J Θ t u' ω)) :
    maxScore P N B read u ν J Θ t (sSup Sstop) ω ≤ Thr := by
  obtain ⟨u₀, hu₀⟩ := hSne
  have hs0 : (0 : ℝ) ≤ sSup Sstop := by
    have h1 := le_csSup hbb hu₀
    have h2 := hmem0 u₀ hu₀
    linarith
  obtain ⟨b, hb_gt, hb_le_t, hgap⟩ := exists_gap_above (n := N ω) (t := t) (J := J) hreg hsup_lt
  by_contra hle
  have hεpos : 0 < maxScore P N B read u ν J Θ t (sSup Sstop) ω - Thr := by linarith
  have hδpos : 0 < min ((b - sSup Sstop) / 4)
      ((maxScore P N B read u ν J Θ t (sSup Sstop) ω - Thr) / (2 * (G + 1))) := by
    apply lt_min
    · linarith
    · apply div_pos hεpos
      linarith
  have hδ_le_quarter : min ((b - sSup Sstop) / 4)
      ((maxScore P N B read u ν J Θ t (sSup Sstop) ω - Thr) / (2 * (G + 1))) ≤
      (b - sSup Sstop) / 4 := min_le_left _ _
  have hδ_le_ε : min ((b - sSup Sstop) / 4)
      ((maxScore P N B read u ν J Θ t (sSup Sstop) ω - Thr) / (2 * (G + 1))) ≤
      (maxScore P N B read u ν J Θ t (sSup Sstop) ω - Thr) / (2 * (G + 1)) := min_le_right _ _
  have hu_gt : sSup Sstop < sSup Sstop + min ((b - sSup Sstop) / 4)
      ((maxScore P N B read u ν J Θ t (sSup Sstop) ω - Thr) / (2 * (G + 1))) := by linarith
  have hno_u : ∀ r ∈ ringTimesSet (N ω) t J,
      ¬ (sSup Sstop < r ∧ r ≤ sSup Sstop + min ((b - sSup Sstop) / 4)
        ((maxScore P N B read u ν J Θ t (sSup Sstop) ω - Thr) / (2 * (G + 1)))) := by
    intro r hr hru
    apply hgap r hr
    constructor
    · exact hru.1
    · linarith [hru.2, hδ_le_quarter]
  have hu_le_t : sSup Sstop + min ((b - sSup Sstop) / 4)
      ((maxScore P N B read u ν J Θ t (sSup Sstop) ω - Thr) / (2 * (G + 1))) ≤ (t : ℝ) := by
    linarith [hδ_le_quarter]
  have hlip := maxScore_sub_le_of_no_ring (P := P) (N := N) (B := B) hread_eq u ν hJne hΘne
    hgood he hreg hs0 (le_of_lt hu_gt) hu_le_t hno_u hG
  have hu_le_max : maxScore P N B read u ν J Θ t (sSup Sstop + min ((b - sSup Sstop) / 4)
      ((maxScore P N B read u ν J Θ t (sSup Sstop) ω - Thr) / (2 * (G + 1)))) ω ≤ Thr :=
    le_of_not_gt (hnot_above _ hu_gt)
  have hδ_small : min ((b - sSup Sstop) / 4)
      ((maxScore P N B read u ν J Θ t (sSup Sstop) ω - Thr) / (2 * (G + 1))) * G ≤
      (maxScore P N B read u ν J Θ t (sSup Sstop) ω - Thr) / 2 := by
    have hden : (0 : ℝ) < 2 * (G + 1) := by linarith
    have hmul := mul_le_mul_of_nonneg_right hδ_le_ε hG0
    have hdiv : ((maxScore P N B read u ν J Θ t (sSup Sstop) ω - Thr) / (2 * (G + 1))) * G ≤
        (maxScore P N B read u ν J Θ t (sSup Sstop) ω - Thr) / 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hden]
      nlinarith [hεpos]
    linarith [hmul.trans hdiv]
  nlinarith [hlip, hu_le_max, hδ_small]

end AffineTails
end TetrominoDeposition.Speed
