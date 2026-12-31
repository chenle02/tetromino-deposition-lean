/-
Le Chen. Closure of S1 stage 2 PhysicalScaleDrop: strict drop plus stage-1 inputs give a
physical Scales S with S.B = B. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Cell.PhysicalScaleDropTarget
public import TetrominoDeposition.Cell.PhysicalScaleRatioClosure
public import TetrominoDeposition.Cell.PhysicalScaleDropUpper

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter Topology

namespace TetrominoDeposition.Cell

open Graphical

universe u

/-- S1 stage 2 closure: strict drop and stage-1 inputs produce S with S.B = B and S.Physical v. -/
theorem physicalScaleDrop : PhysicalScaleDrop.{u} := by
  intro α hα v B hPB hFB hSS hdropEx
  obtain ⟨hBpos, hcont, hmono, htend, hinv, hsqrt⟩ := hPB
  obtain ⟨J, hJ, θ, hθ0, hθ1, T, hdrop⟩ := hdropEx
  obtain ⟨a₁, c, t₀s, ha₁, hc, ht₀s, hlow⟩ := physicalScaleLowerRatio α hα v B
    (by exact ⟨hBpos, hcont, hmono, htend, hinv, hsqrt⟩) hFB hSS
  obtain ⟨b, Cup, Tup, hb0, hb12, hCup1, hTup1, hup⟩ :=
    PhysicalScaleDrop.upper_power_ratio_of_drop
      (u := fun s : ℝ => (B s) ^ 2 / s) (fun s => rfl) hBpos
      (PhysicalScaleDrop.u_antitone_of_sqrt_ratio hBpos hsqrt)
      hJ hθ0 hθ1 hdrop
  obtain ⟨a, hadef⟩ : ∃ a : ℝ, a = min a₁ (b / 2) := ⟨_, rfl⟩
  have ha0 : 0 < a := by
    rw [hadef]
    exact lt_min ha₁ (by linarith)
  have ha_le1 : a ≤ a₁ := by rw [hadef]; exact min_le_left _ _
  have hab : a < b := by
    rw [hadef]
    have h := min_le_right a₁ (b / 2)
    linarith
  obtain ⟨R, hRdef⟩ : ∃ r : ℝ, r = max 1 (max (1 / c) Cup) := ⟨_, rfl⟩
  have hR1 : 1 ≤ R := by rw [hRdef]; exact le_max_left _ _
  have hRpos : 0 < R := lt_of_lt_of_le one_pos hR1
  have hR_c : 1 / c ≤ R := by
    rw [hRdef]
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hR_Cup : Cup ≤ R := by
    rw [hRdef]
    exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hRc : 1 ≤ c * R := by
    have h := (div_le_iff₀ hc).mp hR_c
    nlinarith [h]
  refine ⟨{ B := B, t₀ := max t₀s (max Tup 1), a := a, b := b, R := R }, rfl, ?_⟩
  have ht0_ge : (1 : ℝ) ≤ max t₀s (max Tup 1) :=
    le_trans (le_max_right Tup 1) (le_max_right t₀s (max Tup 1))
  refine
    { t₀_ge := ht0_ge,
      a_pos := ha0,
      ab := hab,
      b_lt := hb12,
      R_ge := hR1,
      pos := hBpos,
      inverse := hinv,
      mono := hmono,
      continuous := hcont,
      ratios := ?_ }
  intro s t hs hst
  change max t₀s (max Tup 1) ≤ s at hs
  have hs_t0s : t₀s ≤ s := le_trans (le_max_left t₀s (max Tup 1)) hs
  have hs_Tup : Tup ≤ s := le_trans (le_trans (le_max_left Tup 1) (le_max_right t₀s (max Tup 1))) hs
  have hs0 : 0 < s := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one ht0_ge) hs
  have ht0 : 0 < t := lt_of_lt_of_le hs0 hst
  have hts_pos : (0 : ℝ) < t / s := div_pos ht0 hs0
  have h1div : (1 : ℝ) ≤ t / s := by
    apply (le_div_iff₀ hs0).mpr
    rw [one_mul]
    exact hst
  have hrp_le : (t / s) ^ a ≤ (t / s) ^ a₁ :=
    Real.rpow_le_rpow_of_exponent_le h1div ha_le1
  have hlow' : c * (t / s) ^ a ≤ B t / B s :=
    le_trans (mul_le_mul_of_nonneg_left hrp_le hc.le) (hlow s t hs_t0s hst)
  have hlow_div : (t / s) ^ a / R ≤ c * (t / s) ^ a := by
    apply (div_le_iff₀ hRpos).mpr
    have hm := mul_le_mul_of_nonneg_right hRc (Real.rpow_nonneg hts_pos.le a)
    nlinarith [hm]
  refine ⟨le_trans hlow_div hlow', ?_, hsqrt s t hs0 hst⟩
  exact le_trans (hup s t hs_Tup hst)
    (mul_le_mul_of_nonneg_right hR_Cup (Real.rpow_nonneg hts_pos.le b))

end TetrominoDeposition.Cell
