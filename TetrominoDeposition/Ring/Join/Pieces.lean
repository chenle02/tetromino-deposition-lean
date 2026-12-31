/-
Le Chen. Joins, stage J2 step 7 (d): the end pieces. Book, Chapter 16 (L:tt-join: each end
piece contains an interval of length h_J/2 next to its grid time; move there by E
opportunities, stay elsewhere).

At either end a walk of weight ≥ 0 over the fixed interval of length h_J/2 next to the
level-J grid time (`last_fail` on (g₂, g₂ + h_J/2] and on (g₁ − h_J/2, g₁]) joins the
chain between the two level-J grid points; `joined_inner` then gives the connection for
every window at the real ends (`ends_joined`). The walk intervals lie inside (a, b)
(`end_times`), and the level-0 grid times are 3t/8 to 2t apart (`central_gap`).
-/
module

public import TetrominoDeposition.Ring.Join.Chain

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Ring.Join

open Graphical Cell

/-- J2 step 7 (d), deterministic. The top walk from x to x̂ over (g₂, b'], the chain
from x̂ to ŷ over (g₁, g₂] at cost ≤ K and the bottom walk from ŷ to y over (a', g₁], both
walks of weight ≥ 0, with a ≤ a' ≤ g₁ ≤ g₂ ≤ b' < b, give a connection over [a, b] for
every window at cost K + v((b − a) − (g₂ − g₁)). -/
lemma ends_joined {n : Counts} {m : Cell.Bits} {v : ℝ} {a a' g₁ g₂ b' b : Time}
    {x xh yh y : ℤ} {K : ℝ} (hn : regular n)
    (h1 : a ≤ a') (h2 : a' ≤ g₁) (h3 : g₁ ≤ g₂) (h4 : g₂ ≤ b') (h5 : b' < b)
    (top : ∃ cs q, Route n (marks m) g₂ x (Ioc g₂ b') cs xh q ∧ 0 ≤ q)
    (mid : ∃ cs q, Route n (marks m) g₁ xh (Ioc g₁ g₂) cs yh q ∧ v * ((g₂ : ℝ) - g₁) - q ≤ K)
    (bot : ∃ cs q, Route n (marks m) a' yh (Ioc a' g₁) cs y q ∧ 0 ≤ q) :
    Joined n m v a b x y (K + v * (((b : ℝ) - a) - ((g₂ : ℝ) - g₁))) := by
  have top' : ∃ cs d, Route n (marks m) g₂ x (Ioc g₂ b') cs xh d ∧
      v * ((b' : ℝ) - g₂) - d ≤ v * ((b' : ℝ) - g₂) := by
    obtain ⟨cs, q, hr, hq⟩ := top
    exact ⟨cs, q, hr, by have : (0 : ℝ) ≤ q := (by exact_mod_cast hq); linarith⟩
  have bot' : ∃ cs e, Route n (marks m) a' yh (Ioc a' g₁) cs y e ∧
      v * ((g₁ : ℝ) - a') - e ≤ v * ((g₁ : ℝ) - a') := by
    obtain ⟨cs, q, hr, hq⟩ := bot
    exact ⟨cs, q, hr, by have : (0 : ℝ) ≤ q := (by exact_mod_cast hq); linarith⟩
  have upper := join_cost h3 h4 top' mid
  obtain ⟨cs, q, hr, hq⟩ := join_cost h2 (h3.trans h4) upper bot'
  exact joined_inner hn h1 (h2.trans (h3.trans h4)) h5 hr (by linarith)

/-- The walk intervals fit inside (a, b): the bottom one ends h/2 above a, the top one
ends h/2 below b (h = h_J, grid times `gridUp h a` and `gridDown h b`). -/
lemma end_times {h a b : ℝ} (hh : 0 < h) (ha : 0 ≤ a) :
    a + h / 2 ≤ gridUp h a - h / 2 ∧ gridDown h b + h / 2 ≤ b - h / 2 := by
  have h1 := gridUp_bounds hh ha
  have h2 := gridDown_bounds (b := b) hh
  constructor <;> linarith [h1.1, h2.2]

/-- The central link: when t/2 ≤ b − a ≤ 2t the level-0 grid times of the two ends
(mesh t/32) are 3t/8 to 2t apart. -/
lemma central_gap {t a b : ℝ} (ht : 0 < t) (ha : 0 ≤ a) (hab : t / 2 ≤ b - a)
    (hab2 : b - a ≤ 2 * t) :
    3 * t / 8 ≤ gridDown (levelLen t 0) b - gridUp (levelLen t 0) a ∧
      gridDown (levelLen t 0) b - gridUp (levelLen t 0) a ≤ 2 * t := by
  have e : levelLen t 0 = t / 32 := by simp [levelLen]
  have hh : 0 < t / 32 := by positivity
  have h1 := gridUp_bounds hh ha
  have h2 := gridDown_bounds (b := b) hh
  rw [e]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

end TetrominoDeposition.Ring.Join
