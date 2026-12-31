/-
Le Chen. The chosen boxes. An added launch lies inside a panel and in a box about a
centre near its line. So the path is in the tube of this line while it uses the launch, and it
is near the line there. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Lines.Join
public import TetrominoDeposition.Shells.Count.ExcStep

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Lines

open Cell (AxisZ Tag)
open Diameter (splice_before_lt_after)

variable {Y : AxisZ} {p : History} {N : Set (ℝ × Tag)} {w : ℝ × Tag} {a s : ℝ} {K : ℕ}

/-- A time inside the panel m is in no other panel. -/
theorem panel_unique (hs : 0 < s) {m m' : ℕ} {u : ℝ} (h₁ : a+m*s < u) (h₂ : u < a+m*s+s)
    (h₃ : a+m'*s ≤ u) (h₄ : u ≤ a+m'*s+s) : m' = m := by
  have h₅ : (m':ℝ)*s < (m+1)*s := by linarith
  have h₆ : (m:ℝ)*s < (m'+1)*s := by linarith
  have h₇ : (m':ℝ) < m+1 := lt_of_mul_lt_mul_right h₅ hs.le
  have h₈ : (m:ℝ) < m'+1 := lt_of_mul_lt_mul_right h₆ hs.le
  have h₉ : m' < m+1 := by exact_mod_cast h₇
  have h₁₀ : m < m'+1 := by exact_mod_cast h₈
  omega

/-- While it uses a launch the path is within one site of it. -/
theorem Hit.site_near (h : Hit N p w) (cut : Cutting Y) (hp : p.Valid Y none) {b : Layer}
    (hb : IsLayer none b) (h₀ : before w.1 ≤ b) (h₁ : b ≤ after w.1) :
    |(p.site b:ℝ)-w.2.1| ≤ 1 := by
  have ht : time b = w.1 := le_antisymm (Interior.time_mono h₁) (Interior.time_mono h₀)
  rcases hb with hb | hb | hb
  · rw [hb,ht,h.2.2.2]; simp
  · rw [hb,ht,← h.2.2.2]
    exact Count.Exc.step cut hp h.2.1 h.2.2.1
  · exact (hb.1 rfl).elim

/-- The hypothesis single of the joined theorem. -/
theorem Hit.inside (h : Hit N p w) (cut : Cutting Y) (hp : p.Valid Y none) (hs : 0 < s)
    {J : ℕ → Set ℤ} {m : ℕ} (h₁ : a+m*s < w.1) (h₂ : w.1 < a+m*s+s)
    (hJ : siteWindow w.2.1 1 ⊆ J m) : Inside a s J K p (before w.1) (after w.1) := by
  intro b hb h₃ h₄ m' _ h₅ h₆
  have ht : time b = w.1 := le_antisymm (Interior.time_mono h₄) (Interior.time_mono h₃)
  have t₁ := Interior.time_mono h₅
  have t₂ := Interior.time_mono h₆
  change a+m'*s ≤ time b at t₁
  change time b ≤ a+m'*s+s at t₂
  rw [ht] at t₁ t₂
  rw [panel_unique hs h₁ h₂ t₁ t₂]
  exact hJ (h.site_near cut hp hb h₃ h₄)

/-- A site in a box within κ of the line at the start of its panel is near the line at
each time of the panel, in units of W_r. -/
theorem launch_near {S : Variables.Scales} {r t d D ρ κ c : ℝ} {z : Datum} {m : ℕ} {u : ℝ}
    (hW : 0 < S.W r) (hd : 0 < d) (hz : |z.2.1-z.1| ≤ D*d) (hD : 0 ≤ D)
    (hc : |c-S.W r*z.at d (m*t)| ≤ κ*S.W r) (h₀ : m*t ≤ u) (h₁ : u ≤ m*t+t) {i : ℤ}
    (hi : i ∈ siteWindow c (ρ*S.W r)) : |(i:ℝ)/S.W r-z.at d u| ≤ ρ+κ+D*t := by
  refine tube_near hW hd hz hD h₀ h₁ (box_tube (w := S.W r) (g := ρ+κ) hc ?_ hi)
  linarith

end TetrominoDeposition.Shells.Lines
