/-
Le Chen. The lower half of E:tt-correct for the least costs in the tube, in the form used
by the greedy choice of levels. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Lines.Greedy

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Lines

open Cell (AxisZ Tag)

variable {X Y : AxisZ} {N : Set (ℝ × Tag)} {a s v : ℝ} {J : ℕ → Set ℤ} {x₀ : ℤ}

/-- An old part that starts after the panel before m has cost at least
-(C L/2) √(n-m+2) b. Then the least cost through n+1 panels is bounded below from the least
cost through m panels, for some m ≤ n. -/
theorem Best.down (cut : Cutting Y) (h : More X Y N) (hs : 0 < s) {n : ℕ} {y k : ℕ → ℤ}
    {L C R b : ℝ} (hb : 0 ≤ b) (hC : 0 ≤ C) (hL : 0 ≤ L) (hR : 0 ≤ R) (hy : y 0 = x₀)
    (best : ∀ m ≤ n+1, Best a s v J x₀ m (y m) (k m) Y)
    (finish : ∀ m < n, ∀ q ∈ N, a+m*s ≤ q.1 → q.1 < a+m*s+s → ∀ i ∈ J m,
      |(i:ℝ)-q.2.1| ≤ 1 → ∃ r : History,
      r.Across Y none (after q.1) (before (a+m*s+s)) ∧ r.Confined none (J m) ∧
        r.start = i ∧ r.finish = y (m+1) ∧ r.cost v ≤ L*b)
    (old : ∀ m ≤ n, ∀ c d, IsLayer none c → IsLayer none d →
      before (a+((m:ℝ)-1)*s) ≤ c → before a ≤ c → d ≤ before (a+n*s+s) → ∀ o : History,
        o.Across X none c d →
        (∀ k ≤ n, before (a+k*s) ≤ c → c ≤ before (a+k*s+s) → o.start ∈ J k) →
          -(C*L/2*Real.sqrt ((n-m:ℕ)+2)*b) ≤ o.cost v)
    (new : ∀ q ∈ N, ∀ q' ∈ N, a+n*s ≤ q.1 → q.1 ≤ q'.1 → q'.1 < a+n*s+s → ∀ o : History,
      o.Across Y none (before q.1) (after q'.1) → o.Confined none (J n) →
        o.start = q.2.1 → |(o.finish:ℝ)-q'.2.1| ≤ 1 → -(R*b) ≤ o.cost v) :
    ∃ m ≤ n, v*(m*s)-k m-L*b-C*L*Real.sqrt ((n-m:ℕ)+2)*b-R*b ≤ v*((n+1:ℕ)*s)-k (n+1) := by
  have h₀ : k 0 = 0 := by
    have hh := best 0 (Nat.zero_le _)
    rw [hy] at hh
    exact le_antisymm hh.1.2 (hh.2 0 best_zero.1)
  obtain ⟨p,hp,hi,-,hc⟩ := (best (n+1) le_rfl).path cut hs.le
  obtain ⟨m,hm,h₁⟩ := step_lower (V := fun m => v*(m*s)-k m) (y := y)
    (M := fun m => C*L/2*Real.sqrt ((n-m:ℕ)+2)*b) cut h hs (mul_nonneg hL hb)
    (by simp [h₀]) (fun m => by positivity) (mul_nonneg hR hb)
    (fun m _ hm q hq hq₁ hq₂ => (best m (hm.trans n.le_succ)).le cut hs.le hq hq₁ hq₂)
    finish old new hp hi
  refine ⟨m,hm,?_⟩
  rw [hc] at h₁
  linarith

end TetrominoDeposition.Shells.Lines
