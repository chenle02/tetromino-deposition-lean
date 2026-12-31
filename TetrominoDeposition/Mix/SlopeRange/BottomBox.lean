/-
Bottom straight-score deviation tests of the flat chain (slopes `u0` and `-u0`, duration
`a0`, sites within `m` of `i`, deviation `b*Y/4`, centres `mn a0 σ`) together with their
covering depth tests, as a measurable `boxInput` test family. Almost-sure equivalence
and tail bounds from `score_slab_tail_at` and `reach_tail_at`. Centres `mn` are equal to
`X.mean` on the diagrams used, so the family is chosen before the space and diagram.
-/

module

public import TetrominoDeposition.Mix.SlopeRange.LevelPort

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Classical
set_option maxHeartbeats 800000

namespace TetrominoDeposition.Mix.SlopeRange

open Graphical TetrominoDeposition.Mix
open Ages (Diagram)

universe v

def bottomScoreSpecs (a r : Graphical.Time) (u0 a0 : ℝ) (i : ℤ) (m : ℕ) (ε : ℝ)
    (mn : ℝ → ℝ → ℝ) : Finset ScoreSpec :=
  (({u0, -u0} : Finset ℝ) ×ˢ Finset.Icc (i - (m : ℤ)) (i + (m : ℤ))).image
    fun p => ⟨a, r, p.1, p.2, mn a0 p.1, ε⟩

def bottomDepthSpecs (a r : Graphical.Time) (L : ℝ) (i : ℤ) (m : ℕ) : Finset DepthSpec :=
  (Finset.Icc (i - (m : ℤ)) (i + (m : ℤ))).image fun y => ⟨a, r, y, L⟩

def bottomBoxFamily (ρ : ℝ) (Z : Set ℤ) (a r : Graphical.Time) (u0 a0 : ℝ) (i : ℤ) (m : ℕ)
    (ε : ℝ) (mn : ℝ → ℝ → ℝ) (L : ℝ) : Set (Z → Time → ℕ × ℝ) :=
  familyBoxSet ρ Z (bottomScoreSpecs a r u0 a0 i m ε mn) (bottomDepthSpecs a r L i m)

lemma bottomBox_measurable (ρ : ℝ) (Z : Set ℤ) (a r : Graphical.Time) (u0 a0 : ℝ) (i : ℤ)
    (m : ℕ) (ε : ℝ) (mn : ℝ → ℝ → ℝ) (L : ℝ) :
    MeasurableSet (bottomBoxFamily ρ Z a r u0 a0 i m ε mn L) :=
  familyBox_measurable _ _ _ _

def bottomScoreBad {Ω : Type v} [MeasurableSpace Ω] (X : Diagram Ω) (t a0 u0 : ℝ) (i : ℤ)
    (m : ℕ) (ε : ℝ) (mn : ℝ → ℝ → ℝ) : Set Ω :=
  ⋃ p ∈ ({u0, -u0} : Finset ℝ) ×ˢ Finset.Icc (i - (m : ℤ)) (i + (m : ℤ)),
    {ω | ε < |X.score (t - a0) a0 p.1 p.2 ω - mn a0 p.1|}

def bottomDepthBad {Ω : Type v} [MeasurableSpace Ω] (X : Diagram Ω) (t a0 L : ℝ) (i : ℤ)
    (m : ℕ) : Set Ω :=
  ⋃ y ∈ Finset.Icc (i - (m : ℤ)) (i + (m : ℤ)),
    {ω | ∃ x q, X.HasScore (t - a0) a0 0 x y ω q ∧ L < |(x : ℝ) - y|}

lemma mean_zero {Ω : Type*} [MeasurableSpace Ω] (X : Diagram Ω) (u : ℝ) : X.mean 0 u = 0 := by
  unfold Diagram.mean
  have h : (fun ω => X.score 0 0 u 0 ω) =ᵐ[X.law] fun _ => 0 := by
    filter_upwards [Cell.search_event X.clocks.1] with ω hω
    exact Diagram.score_instant hω.1 hω.2 0 u 0
  rw [integral_congr_ae h, integral_const]
  simp

lemma bottomBox_iff {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
    {ρ : ℝ} {Z : Set ℤ} {Aout Bout a r : Graphical.Time}
    {t a0 u0 ε L : ℝ} {i : ℤ} {m : ℕ} {mn : ℝ → ℝ → ℝ}
    (hρ : X.d = ρ) (_hmnX : ∀ p u, X.mean p u = mn p u)
    (ha : (↑a : ℝ) = t - a0) (hr : (↑r : ℝ) = a0)
    (hAa : Aout ≤ a) (hBa : a + r ≤ Bout) (hLL : 0 ≤ L)
    (hZ : ∀ y ∈ Finset.Icc (i - (m : ℤ)) (i + (m : ℤ)), ∀ z : ℤ,
      |z - y| ≤ ((reachD L : ℕ) : ℤ) → z ∈ Z) :
    ∀ᵐ ω ∂X.law, (boxInput (eClocks X) (sNoise X) Z Aout Bout ω ∈
        bottomBoxFamily ρ Z a r u0 a0 i m ε mn L) ↔
      ω ∈ (bottomScoreBad X t a0 u0 i m ε mn ∪ bottomDepthBad X t a0 L i m) := by
  have hsa : ∀ s ∈ bottomScoreSpecs a r u0 a0 i m ε mn, Aout ≤ s.a := by
    intro s hs
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hs
    exact hAa
  have hsb : ∀ s ∈ bottomScoreSpecs a r u0 a0 i m ε mn, s.a + s.r ≤ Bout := by
    intro s hs
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hs
    exact hBa
  have hda : ∀ d ∈ bottomDepthSpecs a r L i m, Aout ≤ d.a := by
    intro d hd
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hd
    exact hAa
  have hdb : ∀ d ∈ bottomDepthSpecs a r L i m, d.a + d.r ≤ Bout := by
    intro d hd
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hd
    exact hBa
  have hdL : ∀ d ∈ bottomDepthSpecs a r L i m, 0 ≤ d.L := by
    intro d hd
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hd
    exact hLL
  have hdZ : ∀ d ∈ bottomDepthSpecs a r L i m,
      ∀ z : ℤ, |z - d.y| ≤ ((reachD d.L : ℕ) : ℤ) → z ∈ Z := by
    intro d hd
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hd
    exact hZ y (by simpa using hy)
  have hcov : ∀ s ∈ bottomScoreSpecs a r u0 a0 i m ε mn,
      ∃ d ∈ bottomDepthSpecs a r L i m, d.a = s.a ∧ d.r = s.r ∧ d.y = s.y := by
    intro s hs
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hs
    have hy : p.2 ∈ Finset.Icc (i - (m : ℤ)) (i + (m : ℤ)) := (Finset.mem_product.mp hp).2
    exact ⟨⟨a, r, p.2, L⟩, Finset.mem_image.mpr ⟨p.2, hy, rfl⟩, rfl, rfl, rfl⟩
  have hset : ((⋃ s ∈ bottomScoreSpecs a r u0 a0 i m ε mn,
        {ω | s.ε < |X.score (↑s.a) (↑s.r) s.u s.y ω - s.c|}) ∪
      (⋃ d ∈ bottomDepthSpecs a r L i m,
        {ω | ∃ x q, X.HasScore (↑d.a) (↑d.r) 0 x d.y ω q ∧ d.L < |(x : ℝ) - d.y|})) =
      (bottomScoreBad X t a0 u0 i m ε mn ∪ bottomDepthBad X t a0 L i m) := by
    unfold bottomScoreSpecs bottomDepthSpecs bottomScoreBad bottomDepthBad
    rw [Finset.set_biUnion_finset_image, Finset.set_biUnion_finset_image]
    simp only [ha, hr]
  filter_upwards [familyBox_iff hρ hsa hsb hda hdb hdL hdZ hcov] with ω hω
  exact hω.trans (by rw [hset])

/-- Tail bound for the bottom bad union: straight-score tails at `b*Y/4` plus depth tails. -/
theorem bottomBox_tail_bound {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
    {ρ : ℝ} {Z : Set ℤ} {Aout Bout a r : Graphical.Time}
    {t a0 u0 b Y l L P : ℝ} {i : ℤ} {m : ℕ} {mn : ℝ → ℝ → ℝ} {ε : ℝ}
    (hρ : X.d = ρ) (hmnX : ∀ p u, X.mean p u = mn p u)
    (ha : (↑a : ℝ) = t - a0) (hr : (↑r : ℝ) = a0)
    (hAa : Aout ≤ a) (hBa : a + r ≤ Bout) (hLL : 0 ≤ L)
    (hZ : ∀ y ∈ Finset.Icc (i - (m : ℤ)) (i + (m : ℤ)), ∀ z : ℤ,
      |z - y| ≤ ((reachD L : ℕ) : ℤ) → z ∈ Z)
    (ha0pos : 0 < a0) (ha0t : a0 ≤ t) (ha0Y : a0 ≤ Y)
    (hu0 : 0 < u0) (hu0' : u0 ≤ 1 / 2)
    (hmY : (m : ℝ) ≤ Y) (hb : 0 < b) (hb1 : b ≤ 1) (hP : 1 ≤ P) (hY1 : 1 ≤ Y)
    (hε : ε = b * Y / 4)
    (hl : l ≤ 1 / (4 * (1 + stickyGain 1) ^ 2) / 16) (_hl0 : 0 < l)
    (hLreach : 12 * (1 + a0) ≤ L) :
    X.law.real {ω | boxInput (eClocks X) (sNoise X) Z Aout Bout ω ∈
        bottomBoxFamily ρ Z a r u0 a0 i m ε mn L} ≤
      (2 * (3 * Y)) * (2 * Real.exp (-(l * (b ^ (2 * P) * Y)))) +
        (3 * Y) * (3 * Real.exp (-(1 / 2) * L)) := by
  subst ε
  let k := 1 / (4 * (1 + stickyGain 1) ^ 2)
  have hg : (0 : ℝ) < 1 + stickyGain 1 := by
    have : (0 : ℝ) < stickyGain 1 := by unfold stickyGain; positivity
    linarith
  have hk : 0 < k := by positivity
  have hl' : l ≤ k / 16 := by simpa [k] using hl
  have hY0 : 0 < Y := zero_lt_one.trans_le hY1
  have hiff := bottomBox_iff (X := X) (u0 := u0) (ε := b * Y / 4) hρ hmnX ha hr hAa hBa hLL hZ
  have hcongr : X.law.real {ω | boxInput (eClocks X) (sNoise X) Z Aout Bout ω ∈
        bottomBoxFamily ρ Z a r u0 a0 i m (b * Y / 4) mn L} =
      X.law.real (bottomScoreBad X t a0 u0 i m (b * Y / 4) mn ∪ bottomDepthBad X t a0 L i m) := by
    refine measureReal_congr ?_
    filter_upwards [hiff] with ω hω
    exact hω
  rw [hcongr]
  have b2 : b ^ (2 * P) ≤ b ^ 2 := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge hb hb1 (by linarith)
  have hscore : X.law.real (bottomScoreBad X t a0 u0 i m (b * Y / 4) mn) ≤
      (2 * (3 * Y)) * (2 * Real.exp (-(l * (b ^ (2 * P) * Y)))) := by
    unfold bottomScoreBad
    have hEach : ∀ p ∈ ({u0, -u0} : Finset ℝ) ×ˢ Finset.Icc (i - (m : ℤ)) (i + (m : ℤ)),
        X.law.real {ω | b * Y / 4 < |X.score (t - a0) a0 p.1 p.2 ω - mn a0 p.1|} ≤
          2 * Real.exp (-(l * (b ^ (2 * P) * Y))) := by
      intro p hp
      have hσ : |p.1| ≤ 1 := by
        have := (Finset.mem_product.mp hp).1
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with g | g <;> rw [g, abs_le] <;> constructor <;> linarith
      have hst := score_slab_tail_at X zero_le_one hσ (sub_nonneg.2 ha0t) ha0pos
        (by positivity : (0 : ℝ) ≤ b * Y / 4) p.2
      rw [hmnX a0 p.1] at hst
      refine hst.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num))
      conv_lhs => rw [neg_mul]
      refine neg_le_neg ?_
      have hm' : b ^ 2 * Y / 16 ≤ min ((b * Y / 4) ^ 2 / a0) (b * Y / 4) := by
        refine le_min ?_ ?_
        · rw [le_div_iff₀ ha0pos]
          calc b ^ 2 * Y / 16 * a0 ≤ b ^ 2 * Y / 16 * Y := by gcongr
            _ = (b * Y / 4) ^ 2 := by ring
        · have hb' : b ^ 2 ≤ b := by nlinarith
          nlinarith [mul_le_mul_of_nonneg_right hb' hY0.le, mul_pos hb hY0]
      calc l * (b ^ (2 * P) * Y) ≤ k / 16 * (b ^ 2 * Y) := by gcongr
        _ = k * (b ^ 2 * Y / 16) := by ring
        _ ≤ k * min ((b * Y / 4) ^ 2 / a0) (b * Y / 4) := mul_le_mul_of_nonneg_left hm' hk.le
    have hU := real_biUnion_le X.law
      (({u0, -u0} : Finset ℝ) ×ˢ Finset.Icc (i - (m : ℤ)) (i + (m : ℤ)))
      (fun p => {ω | b * Y / 4 < |X.score (t - a0) a0 p.1 p.2 ω - mn a0 p.1|})
      (q := 2 * Real.exp (-(l * (b ^ (2 * P) * Y)))) hEach
    have hc1 : (((( {u0, -u0} : Finset ℝ) ×ˢ Finset.Icc (i - (m : ℤ)) (i + (m : ℤ))).card : ℝ) ≤
        2 * (3 * Y)) := by
      rw [Finset.card_product, Nat.cast_mul]
      have h1 : (({u0, -u0} : Finset ℝ).card : ℝ) ≤ 2 := by exact_mod_cast Finset.card_le_two
      have h2 : ((Finset.Icc (i - (m : ℤ)) (i + (m : ℤ))).card : ℝ) ≤ 3 * Y := by
        have e : (Finset.Icc (i - (m : ℤ)) (i + (m : ℤ))).card = 2 * m + 1 := by
          simp only [Int.card_Icc]; omega
        rw [e]; push_cast; linarith
      exact mul_le_mul h1 h2 (Nat.cast_nonneg _) (by norm_num)
    exact hU.trans (mul_le_mul_of_nonneg_right hc1 (by positivity))
  have hdepth : X.law.real (bottomDepthBad X t a0 L i m) ≤
      (3 * Y) * (3 * Real.exp (-(1 / 2) * L)) := by
    unfold bottomDepthBad
    have hEach := fun y (_ : y ∈ Finset.Icc (i - (m : ℤ)) (i + (m : ℤ))) =>
      reach_tail_at X (sub_nonneg.2 ha0t) ha0pos.le hLreach y
    have hU := real_biUnion_le X.law (Finset.Icc (i - (m : ℤ)) (i + (m : ℤ)))
      (fun y => {ω | ∃ x q, X.HasScore (t - a0) a0 0 x y ω q ∧ L < |(x : ℝ) - y|})
      (q := 3 * Real.exp (-(1 / 2) * L)) hEach
    have hc2 : ((Finset.Icc (i - (m : ℤ)) (i + (m : ℤ))).card : ℝ) ≤ 3 * Y := by
      have e : (Finset.Icc (i - (m : ℤ)) (i + (m : ℤ))).card = 2 * m + 1 := by
        simp only [Int.card_Icc]; omega
      rw [e]; push_cast; linarith
    exact hU.trans (mul_le_mul_of_nonneg_right hc2 (by positivity))
  exact (measureReal_union_le _ _).trans (add_le_add hscore hdepth)

end TetrominoDeposition.Mix.SlopeRange
