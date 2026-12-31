/-
Le Chen. The first conclusion: the best path in the tube of a line, with cost near its
target, follows the line. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Lines.Tubes
public import TetrominoDeposition.Shells.Lines.Low

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Lines

open Cell (AxisZ)
open Variables (Scales)

variable {S : Scales} {v a s r d t g D E σ s₀ e : ℝ} {K : ℕ} {l : Datum} {X : AxisZ}
  {y : ℕ → ℤ} {k : ℤ}

/-- A path in the tube is near the line. The panels have length s = r t, and K of them
fill the strip of length d r. -/
theorem tubed_near (hr : 0 < r) (hW : 0 < S.W r) (hd : 0 < d) (ht : 0 < t) (hK : 0 < K)
    (hs : s = r*t) (hKd : (K:ℝ)*t = d) (hz : |l.2.1-l.1| ≤ D*d) (hD : 0 ≤ D)
    (he : g+D*t ≤ e) {p : History} (hp : Tubed a s (tube (S.W r) g d t l) K X p) :
    Near S a r d e l p := by
  have hs' : 0 < s := by rw [hs]; positivity
  have hend : a+K*s = a+d*r := by rw [hs,← hKd]; ring
  intro b hb
  -- the panel of b, the last one for the last layer
  have hb₀ : before a ≤ b := hp.1.2.1.symm.trans_le hb.2.1
  have hb₁ : b ≤ before (a+K*s) := hb.2.2.trans_eq hp.1.2.2
  obtain ⟨m,hm,h₁,h₂⟩ : ∃ m < K, before (a+m*s) ≤ b ∧ b ≤ before (a+m*s+s) := by
    classical
    have hex : ∃ m : ℕ, b ≤ before (a+m*s) := ⟨K,hb₁⟩
    have hf := Nat.find_spec hex
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
    · rw [h0] at hf
      simp only [Nat.cast_zero,zero_mul,add_zero] at hf
      refine ⟨0,hK,by simpa using hb₀,hf.trans (Interior.cyl_before ?_)⟩
      simp [hs'.le]
    · obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
      have hmK : m+1 ≤ K := hm.symm.le.trans (Nat.find_min' hex hb₁)
      have hmin : ¬ b ≤ before (a+m*s) := Nat.find_min hex (by omega)
      refine ⟨m,hmK,(not_le.mp hmin).le,?_⟩
      rw [hm] at hf
      convert hf using 2
      push_cast; ring
  have hj := hp.2 m hm b hb h₁ h₂
  have t₁ := Interior.time_mono h₁
  have t₂ := Interior.time_mono h₂
  change a+m*s ≤ time b at t₁
  change time b ≤ a+m*s+s at t₂
  rw [hs] at t₁ t₂
  refine (tube_near hW hd hz hD (u := (time b-a)/r) ?_ ?_ hj).trans he
  · rw [le_div_iff₀ hr]; linarith
  · rw [div_le_iff₀ hr]; linarith

/-- The best path in the tube gives the first conclusion. -/
theorem Best.follows (cut : Cutting X) (hr : 0 < r) (hW : 0 < S.W r) (hd : 0 < d) (ht : 0 < t)
    (hK : 0 < K) (hs : s = r*t) (hKd : (K:ℝ)*t = d) (hz : |l.2.1-l.1| ≤ D*d) (hD : 0 ≤ D)
    (he : g+D*t ≤ e) (hy₀ : y 0 = round (S.W r*l.1)) (hy : y K = round (S.W r*l.2.1))
    (h : Best a s v (tube (S.W r) g d t l) (y 0) K (y K) k X)
    (near : |v*(K*s)-k-target σ (l.2.2*S.B r) K K| ≤ E)
    (hσ : σ*K = s₀*S.B r) (hE : E ≤ e*S.B r) : Follows S v a r d e s₀ l X := by
  have hs' : 0 < s := by rw [hs]; positivity
  have hend : a+K*s = a+d*r := by rw [hs,← hKd]; ring
  obtain ⟨p,hp,hi,hf,hc⟩ := h.path cut hs'.le
  refine ⟨p,hend ▸ hp.1,hi.trans hy₀,hf.trans hy,
    tubed_near hr hW hd ht hK hs hKd hz hD he hp,?_⟩
  have h₁ := (abs_le.mp near).2
  have h₂ : target σ (l.2.2*S.B r) K K = -(s₀*S.B r)+l.2.2*S.B r := by
    have : (K:ℝ) ≠ 0 := by exact_mod_cast hK.ne'
    rw [target,hσ,div_self this,mul_one]
  rw [h₂] at h₁
  rw [hc]
  linarith

end TetrominoDeposition.Shells.Lines
