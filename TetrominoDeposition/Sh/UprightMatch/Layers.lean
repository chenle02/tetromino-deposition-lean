/-
Le Chen. T:sh-order, I14b, I14c. The bar form of Exchange/MatchLayers.
-/
module

public import TetrominoDeposition.Sh.UprightMatch.Defs
public import TetrominoDeposition.Sh.UprightMatch.All
public import TetrominoDeposition.Sh.UprightMatch.Strip
public import TetrominoDeposition.Sh.UprightMatch.Middle

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set

namespace TetrominoDeposition.Sh.Upright.MatchPort

open Exchange Exchange.Match

open Cell (AxisZ Tag)
open Shells Shells.Variables Shells.PassageAgreement Shells.Lines

variable {X Y : AxisZ} {o : ZeroOption} {p : History} {Q : Set (ℝ × Tag)} {t₀ t₁ : Fin 4 → ℝ}

/-- Between two layers with no portion between them the path sees no change. This holds for
the prefix, the suffix and the three gaps. -/
theorem gap_same (h : ∀ t z, Launch Y t z ↔ Launch X t z ∨ (t,z) ∈ Q) {I : Fin 4 → Set ℝ}
    (hin : ∀ q ∈ Q, ∃ i, q.1 ∈ I i)
    (hu : ∀ i, ∀ t ∈ I i, p.first ≤ before t → after t ≤ p.last → Used Q p t →
      t ∈ Icc (t₀ i) (t₁ i))
    {c d : Layer} (hc : p.first ≤ c) (hd : d ≤ p.last)
    (hcd : ∀ i, d ≤ before (t₀ i) ∨ after (t₁ i) ≤ c) : SeesSame Y X p c d := by
  refine sees_unused h fun t h1 h2 hut => ?_
  obtain ⟨i,hi⟩ : ∃ i, t ∈ I i := by
    obtain ⟨e,hq⟩ := hut
    exact hin _ hq
  have h3 := hu i t hi (hc.trans h1) (h2.trans hd) hut
  rcases hcd i with h4 | h4
  · exact (after_le_before.mp (h2.trans h4)).not_ge h3.1
  · exact (after_le_before.mp (h4.trans h1)).not_ge h3.2

/-- The cost of a path is that of its four portions and of the five other parts. -/
theorem four_parts (hc : Cutting X) (hp : p.Valid X o) (h01 : ∀ i, t₀ i ≤ t₁ i)
    (hlt : ∀ i j, i < j → t₁ i < t₀ j) (h0 : ∀ i, p.On o (before (t₀ i)))
    (h1 : ∀ i, p.On o (after (t₁ i))) (v : ℝ) :
    (cost v p) = (cost v (p.restrict p.first (before (t₀ 0)))) +
      (cost v (p.restrict (before (t₀ 0)) (after (t₁ 0)))) +
      (cost v (p.restrict (after (t₁ 0)) (before (t₀ 1)))) +
      (cost v (p.restrict (before (t₀ 1)) (after (t₁ 1)))) +
      (cost v (p.restrict (after (t₁ 1)) (before (t₀ 2)))) +
      (cost v (p.restrict (before (t₀ 2)) (after (t₁ 2)))) +
      (cost v (p.restrict (after (t₁ 2)) (before (t₀ 3)))) +
      (cost v (p.restrict (before (t₀ 3)) (after (t₁ 3)))) +
      (cost v (p.restrict (after (t₁ 3)) p.last)) := by
  have hs (i) : before (t₀ i) ≤ after (t₁ i) :=
    (before_after _).le.trans (Interior.cyl_after (h01 i))
  have hg (i j) (hij : i < j) : after (t₁ i) ≤ before (t₀ j) := after_le_before.mpr (hlt i j hij)
  refine nine_parts hc hp (l := ![before (t₀ 0),after (t₁ 0),before (t₀ 1),after (t₁ 1),
    before (t₀ 2),after (t₁ 2),before (t₀ 3),after (t₁ 3)]) ?_ ?_ v
  · intro i
    fin_cases i
    exacts [h0 0,h1 0,h0 1,h1 1,h0 2,h1 2,h0 3,h1 3]
  · refine Fin.monotone_iff_le_succ.mpr fun i => ?_
    fin_cases i
    exacts [hs 0,hg 0 1 (by decide),hs 1,hg 1 2 (by decide),hs 2,hg 2 3 (by decide),hs 3]

/-- Near a face a path that follows a line is near the end of this line. The face is the
early one for x = 0 and the late one for x = d. -/
lemma near_face {S : Scales} {a r d e D x : ℝ} {l : Datum} {q : History} (hn : Near S a r d e l q)
    (hd : 0 < d) (hs : |l.2.1-l.1| ≤ D*d) {b : Layer} (hb : q.On none b)
    (hx : |(time b-a)/r - x| ≤ e) : |(q.site b:ℝ)/S.W r - l.at d x| ≤ (1+D)*e := by
  have hD : 0 ≤ D := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hs) hd
  have h1 : |l.at d ((time b-a)/r) - l.at d x| ≤ D*e := by
    have h2 : l.at d ((time b-a)/r) - l.at d x = (l.2.1-l.1)/d*((time b-a)/r-x) := by
      unfold Datum.at
      ring
    rw [h2,abs_mul,abs_div,abs_of_pos hd]
    exact mul_le_mul ((div_le_iff₀ hd).mpr hs) hx (abs_nonneg _) hD
  have h3 := abs_sub_le ((q.site b:ℝ)/S.W r) (l.at d ((time b-a)/r)) (l.at d x)
  linarith [hn b hb]

lemma at_zero (l : Datum) (d : ℝ) : l.at d 0 = l.1 := by simp [Datum.at]

lemma at_end (l : Datum) {d : ℝ} (hd : d ≠ 0) : l.at d d = l.2.1 := by
  simp [Datum.at,div_self hd]

/-- The first two portions follow the lines of the same index: the two lines meet the
common face at the points y, which are separated by δ, and the join is short. -/
theorem same_index {k : ℕ} {y : Fin k → ℝ} {δ f ε x x' : ℝ} {i j : Fin k}
    (hy : ∀ i j, i < j → y i + δ ≤ y j) (h1 : |x - y i| ≤ f) (h2 : |x' - y j| ≤ f)
    (h3 : |x - x'| ≤ ε) (hδ : 2*f + ε < δ) : i = j := by
  rw [abs_le] at h1 h2 h3
  rcases lt_trichotomy i j with h | h | h
  · linarith [hy i j h]
  · exact h
  · linarith [hy j i h]

end TetrominoDeposition.Sh.Upright.MatchPort
