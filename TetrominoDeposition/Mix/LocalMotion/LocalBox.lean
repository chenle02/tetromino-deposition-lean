/-
Le Chen. Motion test: the straight and depth failures of the last r units
are, almost surely, one measurable test of the box, chosen before the space. Their cost has one
set of constants for all fractions.
-/
module

public import TetrominoDeposition.Mix.LocalMotion.BoxTest
public import TetrominoDeposition.Mix.LocalMotion.SpatialBox
public import TetrominoDeposition.Mix.LocalMotion.Straight
public import TetrominoDeposition.Mix.LocalMotion.Depth

@[expose] public section
noncomputable section

open Function Set MeasureTheory

namespace TetrominoDeposition.Mix.LocalMotion

open Graphical (Counts Time good)
open Ages (Diagram)
open Bridge (score_line score_sites)

universe v

/-- The part of `Fails` that is read in the last r units. -/
def LocalFails {S : Type v} [MeasurableSpace S] (X : Diagram S) (h ε : ℝ) (t r : Time) (y : ℤ)
    (ω : S) : Prop :=
  (∃ u ∈ ({0, h, -h} : Finset ℝ),
    ε * r < |X.score (↑(t - r)) r u y ω - r * X.speed u|) ∨
  ∃ x q, X.HasScore (↑(t - r)) r 0 x y ω q ∧ 24 * (r : ℝ) < |(x : ℝ) - y|

/-- On one good sample the box test is the local failure. -/
theorem local_iff {S : Type v} [MeasurableSpace S] (X : Diagram S) {t r : Time} (hrt : r ≤ t)
    (y : ℤ) {Z : Set ℤ} (hZ : ∀ z : ℤ, |z - y| ≤ (⌊24 * (r : ℝ)⌋₊ + 1 : ℕ) → z ∈ Z)
    (h ε : ℝ) {ω : S} (hω : Fine X ω) (hn : good (eClocks X ω))
    (hw : ∀ i, IsCadlag (sNoise X ω i)) :
    BoxBad X.d X.speed h ε r t y (⌊24 * (r : ℝ)⌋₊ + 1) (cutCounts Z (t - r) t (eClocks X ω))
      (cutNoise Z (t - r) t (sNoise X ω)) ↔ LocalFails X h ε t r y ω := by
  let D := ⌊24 * (r : ℝ)⌋₊ + 1
  let a := t - r
  have hat : a ≤ t := tsub_le_self
  have ht : a + r = t := tsub_add_cancel_of_le hrt
  have hA := cut_agree (Z := Z) hat hn.1 (sNoise X ω) (o := y) (D := D) hZ
  have hm := cut_regular (Z := Z) hat hn.1
  have hu := cutNoise_cadlag (Z := Z) hat hw
  have hfin := hω.finite a t hat y
  have big (x : ℤ) : 24 * (r : ℝ) < |(x : ℝ) - y| ↔ (D : ℤ) ≤ |x - y| := by
    have e : |(x : ℝ) - y| = ((x - y).natAbs : ℕ) := by
      rw [Nat.cast_natAbs]; push_cast; rfl
    rw [e, ← Nat.floor_lt (by positivity), Int.abs_eq_natAbs]
    simp only [D]
    omega
  have far : Far X.d (eClocks X ω) (sNoise X ω) a t y D ↔
      ∃ x q, X.HasScore (↑a) r 0 x y ω q ∧ 24 * (r : ℝ) < |(x : ℝ) - y| := by
    constructor
    · rintro ⟨p, hp, hz⟩
      rw [← ht] at hp hfin
      obtain ⟨q, hq, -⟩ := route_le X hω.good a r hfin hp
      exact ⟨p.2.1, q, hq, (big _).mpr hz⟩
    · rintro ⟨x, q, hq, hz⟩
      obtain ⟨c, ⟨hc, hx⟩, -⟩ := ((score_sites X hω.good a r x y 0 q).mp hq).1
      rw [ht] at hc
      exact ⟨c, hc, by rw [hx]; exact (big x).mp hz⟩
  have ff := far_iff (ρ := X.d) hA hn.1 hm hw hu hat
  have hflow := far_flow (ρ := X.d) (Z := Z) hat hn hw y D
  by_cases hf : Far X.d (eClocks X ω) (sNoise X ω) a t y D
  · exact ⟨fun _ => .inr (far.mp hf), fun _ => .inl (hflow.mpr (ff.mp hf))⟩
  have hr := routes_eq hA hn.1 hm hw hu hat hf
  have val (u : ℝ) : noiseFlow X.d (cutCounts Z a t (eClocks X ω), cutNoise Z a t (sNoise X ω),
      fun z => u * ((z : ℝ) - y)) y t = X.score (↑a) r u y ω := by
    have h1 := box_flow (ρ := X.d) (Z := Z) hat hn hw (fun z => u * ((z : ℝ) - y)) y
    have h2 := score_line X hω.good hω.depth a r y u
    rw [ht, hr] at h2
    refine h1.unique ?_
    simpa only [add_comm] using h2
  constructor
  · rintro (g | ⟨u, hu', g⟩)
    · exact absurd (ff.mpr (hflow.mp g)) hf
    · rw [val u] at g
      exact .inl ⟨u, hu', g⟩
  · rintro (⟨u, hu', g⟩ | g)
    · refine .inr ⟨u, hu', ?_⟩
      rw [val u]
      exact g
    · exact absurd (far.mpr g) hf

/-- The local failures as one test of any box of radius at least 26 r. -/
theorem local_box (ρ : ℝ) (sp : ℝ → ℝ) (h ε : ℝ) {t r : Time} (y : ℤ) (hr : 1 ≤ (r : ℝ))
    (hrt : r ≤ t) {R : ℝ} (hR : 26 * (r : ℝ) ≤ R) :
    ∃ F : Set (closeSites y R → Time → ℕ × ℝ), MeasurableSet F ∧
      ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S), X.d = ρ → X.speed = sp →
        ∀ᵐ ω ∂X.law, boxInput (eClocks X) (sNoise X) (closeSites y R) (t - R.toNNReal) t ω ∈ F ↔
          LocalFails X h ε t r y ω := by
  let D := ⌊24 * (r : ℝ)⌋₊ + 1
  let ψ := fun g : closeSites y R → Time → ℕ × ℝ =>
    (seenCounts (closeSites y R) (restrict Subset.rfl (t - r) t g),
      seenNoise (closeSites y R) (restrict Subset.rfl (t - r) t g))
  have hψ : Measurable ψ :=
    ((seenCounts_measurable _).comp (restrict_measurable _ _ _)).prodMk
      ((seenNoise_measurable _).comp (restrict_measurable _ _ _))
  refine ⟨ψ ⁻¹' {z | BoxBad ρ sp h ε r t y D z.1 z.2},
    hψ (boxBad_measurable ρ sp h ε r t y D), ?_⟩
  rintro S _ X rfl rfl
  have hZ (z : ℤ) (hz : |z - y| ≤ (D : ℤ)) : z ∈ closeSites y R := by
    have h1 : |(z : ℝ) - y| ≤ (D : ℝ) := by exact_mod_cast hz
    have h2 : (⌊24 * (r : ℝ)⌋₊ : ℝ) ≤ 24 * r := Nat.floor_le (by positivity)
    have h3 : (D : ℝ) = (⌊24 * (r : ℝ)⌋₊ : ℝ) + 1 := by simp only [D]; push_cast; ring
    change |(z : ℝ) - y| ≤ R
    linarith
  have time : t - R.toNNReal ≤ t - r := by
    refine tsub_le_tsub_left ?_ t
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by linarith)]
    linarith
  filter_upwards [fine_all X, clean_all X] with ω h1 h2
  change BoxBad _ _ _ _ _ _ _ _ (ψ _).1 (ψ _).2 ↔ _
  simp only [ψ]
  rw [restrict_box Subset.rfl (fun z => (h2.1.1 z).2.1) time tsub_le_self le_rfl,
    seen_counts, seen_noise]
  exact local_iff X hrt y hZ h ε h1 h2.1 h2.2

/-- The cost of the local failures. -/
theorem local_tail : ∃ K A c : ℝ, 0 < K ∧ 0 < A ∧ 0 < c ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (t r : Time) (y : ℤ) (h ε : ℝ),
      1 ≤ (r : ℝ) → 0 < h → h ≤ 1 → 0 < ε → ε ≤ 1 →
        X.law.real {ω | LocalFails X h ε t r y ω} ≤
          K * (2 + (r : ℝ)) ^ A * Real.exp (-(c * ε ^ (2 : ℝ) * r)) := by
  obtain ⟨A, c, hA, hc, H⟩ := straight_tail.{v}
  refine ⟨9, A, min c 12, by norm_num, by linarith, lt_min hc (by norm_num), ?_⟩
  intro S _ X t r y h ε hr hh hh1 hε hε1
  have hr0 : (0 : ℝ) < r := zero_lt_one.trans_le hr
  have ha : (0 : ℝ) ≤ (t - r : Time) := NNReal.coe_nonneg _
  let P := (2 + (r : ℝ)) ^ A
  have hP : 1 ≤ P := Real.one_le_rpow (by linarith) (by linarith)
  rw [Real.rpow_two]
  let E := Real.exp (-(min c 12 * ε ^ 2 * r))
  have hE : 0 < E := Real.exp_pos _
  let B : ℝ → Set S := fun u => {ω | ε * r < |X.score (↑(t - r)) r u y ω - r * X.speed u|}
  let G : Set S := {ω | ∃ x q, X.HasScore (↑(t - r)) r 0 x y ω q ∧ 24 * (r : ℝ) < |(x : ℝ) - y|}
  have hB (u : ℝ) (hu : |u| ≤ 1) : X.law.real (B u) ≤ 2 * P * E := by
    refine (H S X u hu _ r ε ha hr hε hε1 y).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_)) (by positivity)
    have := min_le_left c 12
    gcongr
  have hG : X.law.real G ≤ 3 * E := by
    refine (depth_tail X ha hr y).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_)) (by norm_num)
    have h1 : ε ^ 2 ≤ 1 := pow_le_one₀ hε.le hε1
    have h2 : min c 12 * ε ^ 2 ≤ 12 * 1 :=
      mul_le_mul (min_le_right _ _) h1 (by positivity) (by norm_num)
    nlinarith
  have sub : {ω | LocalFails X h ε t r y ω} ⊆ (B 0 ∪ (B h ∪ B (-h))) ∪ G := by
    rintro ω (⟨u, hu, g⟩ | g)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact .inl (.inl g)
      · exact .inl (.inr (.inl g))
      · exact .inl (.inr (.inr g))
    · exact .inr g
  have b0 := hB 0 (by simp)
  have b1 := hB h (by rwa [abs_of_pos hh])
  have b2 := hB (-h) (by rwa [abs_neg, abs_of_pos hh])
  have u0 := measureReal_mono (μ := X.law) sub (measure_ne_top _ _)
  have u1 := measureReal_union_le (μ := X.law) (B 0 ∪ (B h ∪ B (-h))) G
  have u2 := measureReal_union_le (μ := X.law) (B 0) (B h ∪ B (-h))
  have u3 := measureReal_union_le (μ := X.law) (B h) (B (-h))
  have hPE : E ≤ P * E := le_mul_of_one_le_left hE.le hP
  change X.law.real {ω | LocalFails X h ε t r y ω} ≤ 9 * P * E
  linarith

end TetrominoDeposition.Mix.LocalMotion
