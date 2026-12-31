/-
Le Chen. The second conclusion: a path whose middle part is in the tube of a line, with
short outside parts that stay near their ends, is near the line on all its layers. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Lines.Follow
public import TetrominoDeposition.Shells.Lines.Ends

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Lines

open Cell (AxisZ Tag)
open Diameter (splice_before_lt_after)
open Variables (Scales)

variable {S : Scales} {v a s r d t g D e s₀ H : ℝ} {K : ℕ} {l : Datum}
  {p : History} {N : Set (ℝ × Tag)} {n : ℕ} {q : ℕ → ℝ × Tag}

/-- Inside the tube the path is near the line, at a layer in one of the panels. -/
theorem Inside.near (hr : 0 < r) (hW : 0 < S.W r) (hd : 0 < d) (hs : s = r*t)
    (hz : |l.2.1-l.1| ≤ D*d) (hD : 0 ≤ D) {c c' b : Layer}
    (h : Inside a s (tube (S.W r) g d t l) K p c c') (hb : IsLayer none b) (h₀ : c ≤ b)
    (h₁ : b ≤ c') {m : ℕ} (hm : m < K) (h₂ : before (a+m*s) ≤ b)
    (h₃ : b ≤ before (a+m*s+s)) : |(p.site b:ℝ)/S.W r-l.at d ((time b-a)/r)| ≤ g+D*t := by
  have t₁ := Interior.time_mono h₂
  have t₂ := Interior.time_mono h₃
  change a+m*s ≤ time b at t₁
  change time b ≤ a+m*s+s at t₂
  rw [hs] at t₁ t₂
  refine tube_near hW hd hz hD ?_ ?_ (h b hb h₀ h₁ m hm h₂ h₃)
  · rw [le_div_iff₀ hr]; linarith
  · rw [div_le_iff₀ hr]; linarith

/-- A layer close in time and place to a layer near the line. -/
theorem near_moved (hr : 0 < r) (hW : 0 < S.W r) (hd : 0 < d) (hz : |l.2.1-l.1| ≤ D*d)
    (hD : 0 ≤ D) {b c : Layer} {ρ τ κ : ℝ}
    (hc : |(p.site c:ℝ)/S.W r-l.at d ((time c-a)/r)| ≤ κ)
    (hsite : |(p.site b:ℝ)-p.site c| ≤ ρ*S.W r) (ht : |time b-time c| ≤ τ*r) :
    |(p.site b:ℝ)/S.W r-l.at d ((time b-a)/r)| ≤ ρ+κ+D*τ := by
  have h₁ : |(p.site b:ℝ)/S.W r-(p.site c:ℝ)/S.W r| ≤ ρ := by
    rw [← sub_div,abs_div,abs_of_pos hW,div_le_iff₀ hW]
    exact hsite
  have h₂ := at_move hd hz ((time c-a)/r) ((time b-a)/r)
  have h₃ : |(time c-a)/r-(time b-a)/r| ≤ τ := by
    rw [← sub_div,abs_div,abs_of_pos hr,div_le_iff₀ hr]
    have : time c-a-(time b-a) = -(time b-time c) := by ring
    rwa [this,abs_neg]
  have h₄ := mul_le_mul_of_nonneg_left h₃ hD
  have h₅ := abs_sub_le ((p.site b:ℝ)/S.W r) ((p.site c:ℝ)/S.W r) (l.at d ((time b-a)/r))
  have h₆ := abs_sub_le ((p.site c:ℝ)/S.W r) (l.at d ((time c-a)/r)) (l.at d ((time b-a)/r))
  linarith

/-- The layers of a path from the first through the last used launch lie in its panels. -/
theorem panel_layer (hs : 0 < s) {b : Layer} (h₀ : before a ≤ b) (h₁ : time b < a+K*s) :
    ∃ m < K, before (a+m*s) ≤ b ∧ b ≤ before (a+m*s+s) := by
  obtain ⟨m,hm,h₂,h₃⟩ := panel_of hs (Interior.time_mono h₀) h₁
  rcases h₂.eq_or_lt with h₂ | h₂
  · change a+m*s = time b at h₂
    refine ⟨m,hm,?_,Prod.Lex.le_iff.mpr (.inl h₃)⟩
    rw [h₂]
    exact Prod.Lex.le_iff.mpr (.inr ⟨rfl,by change (0:Fin 3) ≤ _; exact Fin.zero_le _⟩)
  · exact ⟨m,hm,Prod.Lex.le_iff.mpr (.inl h₂),Prod.Lex.le_iff.mpr (.inl h₃)⟩

/-- All layers of the path are near the line. ρ bounds the range of the outside parts in
units W_r and τ their durations in units r. -/
theorem Listed.near (h : Listed N p n q) (hr : 0 < r) (hW : 0 < S.W r) (hd : 0 < d)
    (hs : s = r*t) (ht : 0 < t) (hz : |l.2.1-l.1| ≤ D*d) (hD : 0 ≤ D) {ρ τ : ℝ} (hρ : 0 ≤ ρ)
    (hτ : 0 ≤ τ) (hin : Inside a s (tube (S.W r) g d t l) K p (before (q 0).1) (after (q n).1))
    (hq₀ : a ≤ (q 0).1) (hqn : (q n).1 < a+K*s)
    (h₀ : (q 0).1-time p.first ≤ τ*r) (h₁ : time p.last-(q n).1 ≤ τ*r)
    (range₀ : ∀ b, p.On none b → b ≤ before (q 0).1 →
      |(p.site b:ℝ)-p.site (before (q 0).1)| ≤ ρ*S.W r)
    (range₁ : ∀ b, p.On none b → after (q n).1 ≤ b →
      |(p.site b:ℝ)-p.site (after (q n).1)| ≤ ρ*S.W r)
    (he : ρ+(g+D*t)+D*τ ≤ e) : Near S a r d e l p := by
  have hs' : 0 < s := by rw [hs]; positivity
  have hmid {b : Layer} (hb : IsLayer none b) (h₂ : before (q 0).1 ≤ b)
      (h₃ : b ≤ after (q n).1) : |(p.site b:ℝ)/S.W r-l.at d ((time b-a)/r)| ≤ g+D*t := by
    obtain ⟨m,hm,h₄,h₅⟩ := panel_layer hs' ((Interior.cyl_before hq₀).trans h₂)
      ((Interior.time_mono h₃).trans_lt hqn)
    exact hin.near hr hW hd hs hz hD hb h₂ h₃ hm h₄ h₅
  have hqq : before (q 0).1 ≤ after (q n).1 :=
    (Interior.cyl_before (h.le n.zero_le le_rfl)).trans (splice_before_lt_after _).le
  have hDτ := mul_nonneg hD hτ
  intro b hb
  rcases le_or_gt b (before (q 0).1) with h₂ | h₂
  · refine (near_moved hr hW hd hz hD (hmid (.inl rfl) le_rfl hqq) (range₀ b hb h₂)
      (τ := τ) ?_).trans he
    have t₁ := Interior.time_mono h₂
    have t₂ := Interior.time_mono hb.2.1
    change time b ≤ (q 0).1 at t₁
    change |time b-(q 0).1| ≤ _
    exact abs_le.mpr ⟨by linarith,by linarith [mul_nonneg hτ hr.le]⟩
  rcases le_or_gt b (after (q n).1) with h₃ | h₃
  · exact (hmid hb.1 h₂.le h₃).trans (by linarith)
  · refine (near_moved hr hW hd hz hD (hmid (.inr (.inl rfl)) hqq le_rfl)
      (range₁ b hb h₃.le) (τ := τ) ?_).trans he
    have t₁ := Interior.time_mono h₃.le
    have t₂ := Interior.time_mono hb.2.2
    change (q n).1 ≤ time b at t₁
    change |time b-(q n).1| ≤ _
    exact abs_le.mpr ⟨by linarith [mul_nonneg hτ hr.le],by linarith⟩

end TetrominoDeposition.Shells.Lines
