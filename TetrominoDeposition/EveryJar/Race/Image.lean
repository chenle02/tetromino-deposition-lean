/-
Le Chen. T:line-variance (c), E:jar-gap. Book, Chapter 13, Step 2 of L:jar-gap. The winning site and
every accepting site keep their offsets in the copy.
-/
module

public import TetrominoDeposition.EveryJar.RaceTarget
public import TetrominoDeposition.EveryJar.Cut

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace TetrominoDeposition.EveryJar.Race

open Graphical Landing

variable {P Q : JarBoard} {k : ℤ}

/-- The winner on the assigned side has unchanged offset in the new letter. -/
private lemma copy_depart (g : Mark) (a : ℤ)
    (h : ∀ x, P x ≤ Q (jarImage k x)) :
    jarDepart g P a ≤ jarDepart g Q (jarAssign (jarThreshold g P k) (some a)) := by
  by_cases hd : jarDepart g P a = ⊥
  · rw [hd]
    exact bot_le
  obtain ⟨hl, hr⟩ := (jar_cut_choice g k).2.2 P a hd
  have win : ∃ j ∈ footprint g,
      jarImage k (a + j) = jarAssign (jarThreshold g P k) (some a) + j ∧
      P (a + j) + (jarPeak g j : WithBot ℤ) = jarDepart g P a := by
    rcases lt_or_ge a (jarThreshold g P k) with ha | ha
    · obtain ⟨j, hj, hk, he⟩ := hl ha
      exact ⟨j, hj, by simp [jarImage, jarAssign, not_lt.2 hk, not_le.2 ha], he⟩
    · obtain ⟨j, hj, hk, he⟩ := hr ha
      refine ⟨j, hj, ?_, he⟩
      rw [jarImage, ite_eq_left hk, jarAssign, ite_eq_left ha]
      omega
  obtain ⟨j, hj, he, hw⟩ := win
  have hx := h (a + j)
  rw [he] at hx
  rw [← hw]
  exact (add_le_add hx (le_refl (jarPeak g j : WithBot ℤ))).trans
    (le_jarBest (g := g) hj)

/-- The image of a taker moves with the letter. The image of any other site stays. -/
private lemma copy_spread (hc : JarNextCut) (g : Mark) (a : ℤ)
    (h : ∀ x, P x ≤ Q (jarImage k x)) (y : ℤ) :
    jarSpread g P a y ≤ jarSpread g Q (jarAssign (jarThreshold g P k) (some a))
      (jarImage (jarNextCut g P k a) y) := by
  have hside := hc g P k a y
  by_cases hy : JarAccepts g P a y
  · have hoff : jarImage (jarNextCut g P k a) y -
        jarAssign (jarThreshold g P k) (some a) = y - a := by
      simp only [JarLeftAfter, hy, true_and, not_true_eq_false, false_and, or_false] at hside
      rw [jarImage, jarAssign]
      split_ifs <;> omega
    rw [jarSpread, max_eq_right hy.2, jarSpread]
    apply le_max_of_le_right
    rw [jarOffer, jarOffer, hoff]
    split
    · exact add_le_add (copy_depart g a h) le_rfl
    · exact le_rfl
  · have him : jarImage (jarNextCut g P k a) y = jarImage k y := by
      simp only [JarLeftAfter, hy, false_and, not_false_eq_true, true_and, false_or] at hside
      unfold jarImage
      split_ifs <;> omega
    have ho : jarOffer g P a y ≤ P y := by
      by_contra hn
      exact hy ⟨ne_bot_of_gt (not_le.1 hn), (not_le.1 hn).le⟩
    rw [jarSpread, max_eq_left ho, him, jarSpread]
    exact le_max_of_le_left (h y)

/-- The ordinary search skips the extra launch. The enlarged search reads it
at the threshold and can only increase. -/
private lemma copy_word (hc : JarNextCut) (w : List JarLaunch) (s : JarState)
    (Q : JarBoard) (h : ∀ x, s.1 x ≤ Q (jarImage s.2 x)) :
    (w.foldl jarRead s).1 = jarSearch s.1 (jarOrdinary w) ∧
    ∀ x, (w.foldl jarRead s).1 x ≤ jarSearch Q (jarLineWord s w)
      (jarImage (w.foldl jarRead s).2 x) := by
  induction w generalizing s Q with
  | nil => exact ⟨rfl, h⟩
  | cons z w ih =>
    rcases z with ⟨_ | a, g⟩
    · exact ih s (jarSpread g Q (jarThreshold g s.1 s.2))
        (fun x => le_max_of_le_left (h x))
    · exact ih (jarRead s (some a, g))
        (jarSpread g Q (jarAssign (jarThreshold g s.1 s.2) (some a)))
        (copy_spread hc g a h)

theorem image_of (h : JarNextCut) : RaceImage := by
  intro d hd p w
  refine copy_word h w (jarStart d p, 0) (jarStart (d + 1) p) ?_
  intro x
  simp only [jarImage, jarStart, jarPoint]
  by_cases hx : 0 < x
  · simp only [hx, ite_true]
    by_cases he : x = d
    · subst he
      simp [show x ≠ 0 by omega, show x + 1 ≠ 0 by omega]
    · simp [show x ≠ 0 by omega, he, show x + 1 ≠ 0 by omega]
  · simp only [hx, ite_false]
    by_cases he : x = 0
    · subst he
      simp [show (0 : ℤ) ≠ d by omega, show (0 : ℤ) ≠ d + 1 by omega]
    · simp [he, show x ≠ d by omega, show x ≠ d + 1 by omega]

end TetrominoDeposition.EveryJar.Race
