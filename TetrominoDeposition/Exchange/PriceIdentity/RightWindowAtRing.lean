/-
Le Chen. hMax constancy on ring-free intervals and max-plus step at a ring time.
-/

module
public import TetrominoDeposition.Exchange.PriceIdentity.LeftWindowAtRing

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Exchange.PriceIdentity

open Graphical Cell PriceTable

lemma pval_eq_of_quiet_right {n : Counts} {b : Bits} {s_base s₁ s₂ : Time}
    (hs12 : s₁ ≤ s₂) {y : ℤ}
    (hno : ∀ v, s₁ < v → v ≤ s₂ → ¬ ring n y v) (x : ℤ) :
    PriceSample.pval n b s_base s₁ x y = PriceSample.pval n b s_base s₂ x y := by
  have hwin : ∀ v, ring n y v → (v ∈ Ioc s_base s₁ ↔ v ∈ Ioc s_base s₂) := by
    intro v hr
    constructor
    · rintro ⟨hv1, hv2⟩
      exact ⟨hv1, le_trans hv2 hs12⟩
    · rintro ⟨hv1, hv2⟩
      by_cases hv_le : v ≤ s₁
      · exact ⟨hv1, hv_le⟩
      · exfalso
        exact hno v (lt_of_not_ge hv_le) hv2 hr
  have hweq := weightsAt_eq_of_site_window (b := b) (s := s_base) (t := s₁) (t' := s₂)
    (x := x) (y := y) hwin
  have hpass : passage n (marks b) s_base s₁ x y =
      passage n (marks b) s_base s₂ x y := by
    unfold passage
    rw [hweq]
  rw [WbMeas.pval_eq_wbmap, WbMeas.pval_eq_wbmap, hpass]

lemma hMax_eq_of_quiet_right {n : Counts} {b : Bits} {s₁ s₂ : Time}
    (hs12 : s₁ ≤ s₂) {y : ℤ}
    (hno : ∀ v, s₁ < v → v ≤ s₂ → ¬ ring n y v) :
    PriceSample.hMax n b s₁ y = PriceSample.hMax n b s₂ y := by
  unfold PriceSample.hMax
  rw [show (fun x => PriceSample.pval n b 0 s₁ x y) =
      (fun x => PriceSample.pval n b 0 s₂ x y) from
    funext (fun x => pval_eq_of_quiet_right (b := b) hs12 hno x)]

lemma exists_hMax_gap_finset {n : Counts} (hreg : regular n) {u : Time}
    (hu0 : (0 : Time) < u) (F : Finset ℤ) :
    ∃ s_lo : Time, s_lo < u ∧ ∀ s ∈ Ioo s_lo u, ∀ s' ∈ Ioo s_lo u, ∀ y ∈ F,
      PriceSample.hMax n b s y = PriceSample.hMax n b s' y := by
  obtain ⟨s_lo, hsu, havoid⟩ := exists_low_avoiding_finset hreg hu0 F
  refine ⟨s_lo, hsu, ?_⟩
  intro s hs s' hs' y hy
  rcases le_total s s' with hle | hle
  · apply hMax_eq_of_quiet_right hle
    intro v hv0 hv1
    exact havoid v (lt_trans hs.1 hv0) (lt_of_le_of_lt hv1 hs'.2) y hy
  · exact (hMax_eq_of_quiet_right hle (by
      intro v hv0 hv1
      exact havoid v (lt_trans hs'.1 hv0) (lt_of_le_of_lt hv1 hs.2) y hy)).symm

lemma hMax_at_ring_on_gap {n : Counts} {b : Bits} {u s : Time} {y : ℤ}
    (hn : good n) (hu0 : (0 : Time) < u) (hr : ring n y u)
    {s₀ s' : Time} {F : Finset ℤ}
    (havoid : ∀ v, s₀ < v → v < u → ∀ a ∈ F, ¬ ring n a v)
    (hs'0 : s₀ < s') (hs'u : s' < u) (hs0 : s₀ < s) (hsu : s < u)
    (hFc : ∀ c ∈ readers (cell (b (y, leftLim (n y) u))), y + c ∈ F) :
    PriceSample.hMax n b u y =
      (readers (cell (b (y, leftLim (n y) u)))).sup (fun c =>
        ((weight (cell (b (y, leftLim (n y) u))) 0 c : ℝ) : WithBot ℝ) +
          PriceSample.hMax n b s (y + c)) := by
  have h0s' : (0 : Time) < s' := lt_of_le_of_lt (bot_le : (0 : Time) ≤ s₀) hs'0
  have hbase := hMax_at_ring_eq (b := b) hn hu0 hr hs'u h0s' hFc
    (fun v hv0 hvu a haF => havoid v (lt_trans hs'0 hv0) hvu a haF)
  rw [hbase]
  apply Finset.sup_congr rfl
  intro c hc
  have hycF : y + c ∈ F := hFc c hc
  congr 1
  rcases lt_trichotomy s' s with hlt | heq | hgt
  · apply hMax_eq_of_quiet_right (le_of_lt hlt)
    intro v hv0 hv1
    exact havoid v (lt_trans hs'0 hv0) (lt_of_le_of_lt hv1 hsu) (y + c) hycF
  · subst s'
    rfl
  · exact (hMax_eq_of_quiet_right (le_of_lt hgt) (by
      intro v hv0 hv1
      exact havoid v (lt_trans hs0 hv0) (lt_of_le_of_lt hv1 hs'u) (y + c) hycF)).symm

lemma exists_hMax_ring_step_below {n : Counts} {b : Bits} (hn : good n)
    {u : Time} (hu0 : (0 : Time) < u) {y : ℤ} (hr : ring n y u) :
    ∃ s_lo : Time, s_lo < u ∧ ∀ s ∈ Ioo s_lo u,
      PriceSample.hMax n b u y =
        (readers (cell (b (y, leftLim (n y) u)))).sup (fun c =>
          ((weight (cell (b (y, leftLim (n y) u))) 0 c : ℝ) : WithBot ℝ) +
            PriceSample.hMax n b s (y + c)) := by
  let R := readers (cell (b (y, leftLim (n y) u)))
  set F : Finset ℤ := {y} ∪ (R.image (fun c => y + c)) with hF
  obtain ⟨s₀, hs₀u, havoid⟩ := exists_low_avoiding_finset hn.1 hu0 F
  refine ⟨s₀, hs₀u, ?_⟩
  intro s hs
  obtain ⟨s', hs'0, hs'u⟩ := exists_between hs.2
  apply hMax_at_ring_on_gap hn hu0 hr havoid (lt_trans hs.1 hs'0) hs'u hs.1 hs.2
  intro c hc
  rw [hF]
  exact Finset.mem_union.mpr (Or.inr (Finset.mem_image_of_mem (fun c => y + c) (show c ∈ R from hc)))

lemma exists_hMax_nonring_eq_below {n : Counts} {b : Bits} (hn : good n)
    {u : Time} (hu0 : (0 : Time) < u) {y : ℤ} (hnr : ¬ ring n y u) :
    ∃ s_lo : Time, s_lo < u ∧ ∀ s ∈ Ioo s_lo u,
      PriceSample.hMax n b s y = PriceSample.hMax n b u y := by
  set F : Finset ℤ := {y} with hF
  obtain ⟨s₀, hs₀u, havoid⟩ := exists_low_avoiding_finset hn.1 hu0 F
  refine ⟨s₀, hs₀u, ?_⟩
  intro s hs
  apply hMax_eq_of_quiet_right (le_of_lt hs.2)
  intro v hv0 hvu
  by_cases hv_eq : v = u
  · subst v
    exact hnr
  · have hv_lt_u : v < u := lt_of_le_of_ne hvu hv_eq
    exact havoid v (lt_trans hs.1 hv0) hv_lt_u y (by simp [hF])

end TetrominoDeposition.Exchange.PriceIdentity
