/-
Le Chen. Fit the four whole-path cuts into the local estimate at horizon n. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.TripleLocalTarget

@[expose] public section
noncomputable section

open MeasureTheory Filter

namespace TetrominoDeposition.Endgame.Triple.Physical

open Graphical

/-- Set m to the integer cut radius divided by the width. Keep both the
lower bound needed by LocalBounds and the exact identity of radii. -/
lemma cut_radius {b : ℕ → ℝ} {ε : ℝ} (he : 0 < ε)
    (hb : ∀ᶠ n : ℕ in atTop, 1 ≤ b n) :
    ∀ᶠ n : ℕ in atTop, ∃ m : ℝ, 1 / 16 * (n : ℝ) ^ ε ≤ m ∧
      m * b n ^ 2 = ((Doubling.radius b ε n / 8 : ℕ) : ℝ) := by
  have ht := (tendsto_rpow_atTop he).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hb, ht.eventually (eventually_ge_atTop 16)] with n hb hn
  let r := Doubling.radius b ε n
  have hp : 0 < b n ^ 2 := pow_pos (zero_lt_one.trans_le hb) _
  have hx : 16 ≤ (n : ℝ) ^ ε * b n ^ 2 :=
    le_trans hn (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hb))
  have hr : (n : ℝ) ^ ε * b n ^ 2 ≤ (r : ℝ) := Nat.le_ceil _
  have hk : (r : ℝ) < 8 * (((r / 8 : ℕ) : ℝ) + 1) := by
    exact_mod_cast (show r < 8 * (r / 8 + 1) by omega)
  refine ⟨((r / 8 : ℕ) : ℝ) / b n ^ 2, (le_div_iff₀ hp).mpr ?_, div_mul_cancel₀ _ hp.ne'⟩
  linarith only [hx, hr, hk]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {data : LocalData Ω}
  {ν : Gaussian.Law} {ε : ℝ}

/-- One constant and one threshold for all four paths. Even the path of
duration 2n is tested at horizon n and with width b(n)². -/
lemma path_moments (he : 0 < ε) (hb : ∀ᶠ n : ℕ in atTop, 1 ≤ data.B n)
    (hl : LocalBounds P data ν) {q L : ℝ} (hq : 1 ≤ q) (hL : 0 < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ i : CutGain,
      Moment (P.prod ν) (fun w => pathLoss data n (Doubling.radius data.B ε n) w i)
        q C ((n : ℝ) ^ (-L)) := by
  obtain ⟨C, hC, hc⟩ := hl.2.2 (1 / 16) ε q L (by norm_num) he hq hL
  refine ⟨C, hC, ?_⟩
  filter_upwards [hc, cut_radius he hb] with n h hcut
  obtain ⟨m, hm, hr⟩ := hcut
  let r := Doubling.radius data.B ε n
  have hh (s : Time) (hs : s ≤ 2 * (n : Time)) (y : ℤ) :
      Moment (P.prod ν) (data.loss .path s y (r / 8 : ℕ)) q C ((n : ℝ) ^ (-L)) := by
    have h₀ := (h s hs y m hm .path).2
    rw [LocalData.width, hr] at h₀
    exact h₀
  have hn : (n : Time) ≤ 2 * (n : Time) := by rw [two_mul]; exact le_add_self
  intro i
  cases i
  · exact hh n hn 0
  · exact hh _ le_rfl 0
  · exact hh n hn r
  · exact hh n hn (-(r : ℤ))

end TetrominoDeposition.Endgame.Triple.Physical
