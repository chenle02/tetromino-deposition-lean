/-
Le Chen. **L:mix-a38**, the variance of the tilted score, from L:mix-grid
and the bounds of L:mix-a33 at a tilt. The saving δ comes before the radius P of the tilts,
and all constants come before the fraction. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.TiltedSupplyTarget
import TetrominoDeposition.Mix.TiltedShape
import TetrominoDeposition.Mix.TiltedGood
import TetrominoDeposition.Mix.TiltedVariance
import TetrominoDeposition.Mix.TiltedLift
import TetrominoDeposition.Mix.TiltedTail
import TetrominoDeposition.Mix.SpeedModel
import TetrominoDeposition.Ages.SpeedInputSpread

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Mix

open Ages (Diagram)
open Cell Cell.Chord
open TiltedVariance TiltedParts

/-- The two bounds of L:mix-a33 at a tilt fail together with a probability of at most 2 e^{-m}. -/
lemma TiltedVariance.cost_fail {S : Type*} [MeasurableSpace S] {X : Diagram S} {r A P K U b M : ℝ}
    (h₁ : X.law.real (paysTilted X 0 r A 0 1 P K b M)ᶜ ≤ Real.exp (-b))
    (h₂ : X.law.real (reachesTilted X 0 r A P U b M 0)ᶜ ≤ Real.exp (-b)) :
    X.law.real (paysTilted X 0 r A 0 1 P K b M ∩ reachesTilted X 0 r A P U b M 0)ᶜ ≤
      2 * Real.exp (-b) := by
  rw [compl_inter]
  exact (measureReal_union_le _ _).trans (by linarith)

/-- The velocity of r is small against the one of the base age, so the sites on the grid are close
together. -/
lemma TiltedVariance.sites_close {A V r G : ℝ} {m : ℕ} (hr : 0 < r) (hG : 0 < G)
    (h : A ^ 2 / r ≤ 1 / (6 * G * (m + 1)) * V) : 2 * G * m * A ^ 2 ≤ V / 3 * r := by
  rw [div_le_iff₀ hr] at h
  have hm : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have h₁ : 6 * G * (m + 1) * A ^ 2 ≤ V * r := by
    calc _ ≤ 6 * G * (m + 1) * (1 / (6 * G * (m + 1)) * V * r) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by field_simp
  nlinarith [mul_nonneg hG.le (sq_nonneg A)]

/-- **L:mix-a38.** -/
theorem tiltedVarianceSupply.{v} : TiltedVarianceSupply.{v} := by
  intro hS hW hU hT hG
  obtain ⟨c, C, E, p, rg, hc, hC, hE, hp, hrg, hG⟩ := grid_zero hG
  obtain ⟨C₁, θ₁, t₁, hC₁, hθ₁, ht₁, hshape⟩ := shape_exists hS hU
  obtain ⟨t₂, ht₂, ht₁₂, hvel⟩ := velocity_small hW t₁ ht₁
  obtain ⟨a, b, R, t₀, ha, hab, hb, hR, ht₀, hW⟩ := hW
  obtain ⟨δ, L, N, hδ, hδ₁, hL, hN, hgs⟩ := good_squares (c := c) (C := C) (b := b) hc
    (by linarith) hC₁ hθ₁ (by linarith) hb.le hp
  refine ⟨δ, hδ, fun P hP => ?_⟩
  have hT₀ := costTilted_zero hT
  obtain ⟨K, U, t₃, hK, hU₁, ht₃, hcost⟩ := hT₀ P hP
  obtain ⟨H, t₄, hH, ht₄, hfour⟩ := tilted_fourth hT₀ hP
  have hKU : 0 < K + U := by linarith
  choose rv hrv hvel using fun m : ℕ => hvel (1 / (6 * (K + U) * (m + 1))) (by positivity)
  obtain ⟨G, hG'⟩ : ∃ G : ℝ, G = max (E * N * R) (2 * (P * (K + U) + U)) := ⟨_, rfl⟩
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : ℕ, m₀ = max 3 ⌈2 * (K + U)⌉₊ := ⟨_, rfl⟩
  have hm₀' : (0:ℝ) < m₀ := by
    have : 3 ≤ m₀ := by rw [hm₀]; exact le_max_left _ _
    exact_mod_cast (by omega : 0 < m₀)
  refine ⟨L * G ^ 2 + (1442 + 16 * H) + (1 + H) * (m₀:ℝ) ^ δ,
    fun m => max (max (rg m) (rv m)) (max t₀ (max t₃ t₄)), by positivity,
    fun m => (hrg m).trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro S _ X m r A u hm hr hA hu
  have hrg' := ((le_max_left _ _).trans (le_max_left _ _)).trans hr
  have hrv' := ((le_max_right _ _).trans (le_max_left _ _)).trans hr
  have hr₀ := ((le_max_left _ _).trans (le_max_right _ _)).trans hr
  have hr₃ := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hr
  have hr₄ := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hr
  have hrpos : 0 < r := by linarith
  have hA₀ : 0 < A := by linarith [hA.1]
  have hx : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hx₀ : (0:ℝ) < m := by linarith
  obtain ⟨Y, hNY, hBY, hsp, hid⟩ := film_copy X
  have hscale : ∀ {s B : ℝ}, IsScale Y s B ↔ IsScale X s B := by
    intro s B; unfold IsScale; rw [hsp]
  have hAY := hscale.2 hA
  obtain ⟨hZ, hZ₄, hHZ⟩ := hfour Film Y m r A u hm hr₄ hAY hu
  obtain ⟨hZ₂, hsmall⟩ := variance_moment (M := m * A) (by positivity) hZ hZ₄ hHZ
  have hscore := (Ages.SpeedInputProof.score_int Y 0 (m * r) (u / A) 0).aestronglyMeasurable
  have hY₂ : MemLp (Y.score 0 (m * r) (u / A) 0) 2 Y.law := by
    have := hZ₂.add (memLp_const (m * r * Y.speed 0))
    refine this.congr_norm hscore (Filter.Eventually.of_forall fun f => ?_)
    simp
  have hvarY : variance (Y.score 0 (m * r) (u / A) 0) Y.law =
      variance (fun f => Y.score 0 (m * r) (u / A) 0 f - m * r * Y.speed 0) Y.law :=
    (variance_sub_const hscore _).symm
  refine ⟨(hid (m * r) (u / A) 0).memLp_iff.2 hY₂, ?_⟩
  rw [(hid (m * r) (u / A) 0).variance_eq, hvarY]
  have hmδ : (0:ℝ) < (m:ℝ) ^ (-δ) := Real.rpow_pos_of_pos hx₀ _
  have hG₀ : 0 ≤ L * G ^ 2 + (1442 + 16 * H) := by positivity
  rcases lt_or_ge m m₀ with hlt | hge
  · -- few intervals
    refine hsmall.trans ?_
    have h₁ : 1 ≤ (m₀:ℝ) ^ δ * (m:ℝ) ^ (-δ) := by
      rw [Real.rpow_neg hx₀.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hx₀ _)]
      exact Real.rpow_le_rpow hx₀.le (by exact_mod_cast hlt.le) hδ.le
    calc (1 + H) * (m * A) ^ 2 ≤ (1 + H) * (m * A) ^ 2 * ((m₀:ℝ) ^ δ * (m:ℝ) ^ (-δ)) :=
          le_mul_of_one_le_right (by positivity) h₁
      _ = (0 + (1 + H) * (m₀:ℝ) ^ δ) * (m:ℝ) ^ (-δ) * (m * A) ^ 2 := by ring
      _ ≤ _ := by gcongr
  · -- many intervals
    have hm₃ : 3 ≤ m := le_trans (by rw [hm₀]; exact le_max_left _ _) hge
    have hKm : 2 * (K + U) ≤ m := by
      refine (Nat.le_ceil _).trans ?_
      have : ⌈2 * (K + U)⌉₊ ≤ m := le_trans (by rw [hm₀]; exact le_max_right _ _) hge
      exact_mod_cast this
    obtain ⟨⟨B₂, hB₂⟩, hV⟩ := hshape S X t₂ ht₁₂
    obtain ⟨hV₀, hV⟩ := hV B₂ hB₂
    have hclose := sites_close hrpos hKU (hvel m S X r A B₂ hrv' hB₂ hA)
    have hpays := (hcost Film Y r A 0 m m hr₃ hAY le_rfl hx hx).1 1 0 le_rfl
    rw [Real.log_one, add_zero, mul_one] at hpays
    have hreach := (hcost Film Y r A 0 m m hr₃ hAY le_rfl hx hx).2 0
    have hgrid := (hG Film Y m r A hm₃ hrg' hAY).2 0 0 le_rfl
    have hblocks : ∀ n : ℕ, 0 < n → n ≤ m →
        ∃ B, IsScale Y (n * r) B ∧ B ≤ R * (n:ℝ) ^ b * A := by
      intro n hn _
      have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
      have hrn : r ≤ n * r := le_mul_of_one_le_left hrpos.le hn₁
      obtain ⟨B, hB⟩ := (hshape S X (n * r)
        (ht₁₂.trans (((hrv m).trans hrv').trans hrn))).1
      refine ⟨B, hscale.2 hB, ?_⟩
      have h₁ := (hW S X r (n * r) A B hr₀ hrn hA hB).2.1
      rwa [mul_div_cancel_right₀ _ hrpos.ne', div_le_iff₀ hA₀] at h₁
    have hvar := film_variance hNY hBY (m := m) (r := r) (A := A) (w := u / A)
      (a := m * r * Y.speed 0) (H := H) (W := L * G ^ 2 * (m:ℝ) ^ (2 - δ) * A ^ 2) hm hrpos.le hA₀
      (by positivity) (cost_fail hpays hreach) hgrid hZ hZ₂ hZ₄ hHZ
      fun f g hf hg h₁ h₂ h₃ same => by
        refine hgs Y (B₂ ^ 2 / t₂) (by rw [hsp]; exact hV) hV₀ f g r A R E K U P G u m hm hrpos
          hA₀ hR (by linarith) hP (by linarith) (by linarith) hu
          (by rw [hG']; exact le_max_left _ _) (by rw [hG']; exact le_max_right _ _) hKm hclose
          hblocks ?_ ?_ h₁.1 h₁.2 h₂ h₃ same
        · rw [hNY]; exact hf
        · rw [hNY]; exact hg
    refine hvar.trans ?_
    have e : (m:ℝ) ^ (2 - δ) = (m:ℝ) ^ (-δ) * (m:ℝ) ^ 2 := by
      rw [show 2 - δ = -δ + 2 by ring, Real.rpow_add hx₀, Real.rpow_two]
    have h₁ : 1 ≤ (m:ℝ) ^ (-δ) * (m:ℝ) ^ 2 := by
      rw [← e]; exact Real.one_le_rpow hx (by linarith)
    calc _ = L * G ^ 2 * ((m:ℝ) ^ (-δ) * (m:ℝ) ^ 2) * A ^ 2 + (1442 + 16 * H) * A ^ 2 * 1 := by
          rw [e]; ring
      _ ≤ L * G ^ 2 * ((m:ℝ) ^ (-δ) * (m:ℝ) ^ 2) * A ^ 2 +
          (1442 + 16 * H) * A ^ 2 * ((m:ℝ) ^ (-δ) * (m:ℝ) ^ 2) := by gcongr
      _ = (L * G ^ 2 + (1442 + 16 * H) + 0) * (m:ℝ) ^ (-δ) * (m * A) ^ 2 := by ring
      _ ≤ _ := by gcongr; positivity

end TetrominoDeposition.Mix
