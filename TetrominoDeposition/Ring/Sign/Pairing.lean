/-
Le Chen. The transposed update and the heights: one pairing for both. For T:ring-sign, Step 1:
Book, Chapter 13, with Chapters 2 and 5.
-/
module

public import TetrominoDeposition.Ring.CouplingTarget
public import TetrominoDeposition.Ring.Peak
public import TetrominoDeposition.Ring.Launch

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set

namespace TetrominoDeposition.Ring.Sign

open Graphical

variable {L : ℕ}

lemma pull_le {η : ZMod L → ℤ} {a : Letter L} {z : ZMod L} {t : ℤ} :
    pullBack η a z ≤ t ↔ η z ≤ t ∧ ∀ j ∈ footprint a.2, ∀ c ∈ readers a.2,
      a.1 + c = z → η (a.1 + j) + weight a.2 j c ≤ t := by
  unfold pullBack
  rw [Finset.fold_max_le]
  refine and_congr_right fun _ => ⟨fun h j hj c hc e => h (j,c) (by simp [hj, hc, e]), ?_⟩
  rintro h ⟨j,c⟩ hp
  simp only [Finset.mem_filter, Finset.mem_product] at hp
  exact h j hp.1.1 c hp.1.2 hp.2

lemma pull_keep (η : ZMod L → ℤ) (a : Letter L) (z : ZMod L) : η z ≤ pullBack η a z :=
  (pull_le.mp le_rfl).1

lemma pull_offer (η : ZMod L → ℤ) {a : Letter L} {j c : ℤ} (hj : j ∈ footprint a.2)
    (hc : c ∈ readers a.2) : η (a.1 + j) + weight a.2 j c ≤ pullBack η a (a.1 + c) :=
  (pull_le.mp le_rfl).2 j hj c hc rfl

lemma pull_cases (η : ZMod L → ℤ) (a : Letter L) (z : ZMod L) :
    pullBack η a z = η z ∨ ∃ j ∈ footprint a.2, ∃ c ∈ readers a.2, a.1 + c = z ∧
      pullBack η a z = η (a.1 + j) + weight a.2 j c := by
  by_contra! h
  have h₁ := pull_keep η a z
  have : pullBack η a z ≤ pullBack η a z - 1 := pull_le.mpr ⟨by have := h.1; omega, by
    intro j hj c hc e
    have h₂ := pull_offer η hj hc
    have h₃ := h.2 j hj c hc e
    rw [e] at h₂
    omega⟩
  omega

lemma pullWord_append (η : ZMod L → ℤ) (u v : List (Letter L)) :
    pullWord η (u ++ v) = pullWord (pullWord η u) v := List.foldl_append

lemma pullWord_snoc (η : ZMod L → ℤ) (u : List (Letter L)) (a : Letter L) :
    pullWord η (u ++ [a]) = pullBack (pullWord η u) a := by
  rw [pullWord_append]
  rfl

variable [NeZero L]

lemma peak_le {p : Surface L} {t : ℝ} : peak p ≤ t ↔ ∀ x, p x ≤ t := by
  simp [peak, Finset.sup'_le_iff]

/-- The best sum of a height and a score at one site. -/
def meet (h : Surface L) (η : ZMod L → ℤ) : ℝ := peak fun x => h x + (η x : ℝ)

lemma meet_launch (h : Surface L) (η : ZMod L → ℤ) {a : Letter L}
    (ha : Landing.width a.2 < L) : meet (launch h a) η = meet h (pullBack η a) := by
  have le_meet (f : Surface L) (ζ : ZMod L → ℤ) (x) : f x + (ζ x : ℝ) ≤ meet f ζ :=
    le_peak (fun x => f x + (ζ x : ℝ)) x
  have low {j c : ℤ} (hj : j ∈ footprint a.2) (hc : c ∈ readers a.2) :
      h (a.1 + c) + (weight a.2 j c : ℝ) ≤ launch h a (a.1 + j) := by
    rw [on_foot ha hj]
    exact (Cell.real_row hj fun c => h (a.1 + c)).2 (mem_image_of_mem _ hc)
  apply le_antisymm
  · refine peak_le.mpr fun x => ?_
    by_cases hx : ∃ j ∈ footprint a.2, a.1 + j = x
    · obtain ⟨j, hj, rfl⟩ := hx
      obtain ⟨c, hc, he⟩ := (Cell.real_row hj fun c => h (a.1 + c)).1
      rw [on_foot ha hj, ← he]
      refine le_trans ?_ (le_meet h (pullBack η a) (a.1 + c))
      have : ((η (a.1 + j) + weight a.2 j c : ℤ) : ℝ) ≤ pullBack η a (a.1 + c) := by
        exact_mod_cast pull_offer η hj hc
      push_cast at this
      simp only
      linarith
    · push Not at hx
      rw [off_foot a h x hx]
      refine le_trans ?_ (le_meet h (pullBack η a) x)
      have : ((η x : ℤ) : ℝ) ≤ pullBack η a x := by exact_mod_cast pull_keep η a x
      linarith
  · refine peak_le.mpr fun z => ?_
    rcases pull_cases η a z with e | ⟨j, hj, c, hc, rfl, e⟩
    · rw [e]
      refine le_trans ?_ (le_meet (launch h a) η z)
      by_cases hz : ∃ j ∈ footprint a.2, a.1 + j = z
      · obtain ⟨j, hj, rfl⟩ := hz
        obtain ⟨hr, hw, _⟩ := step_bounds a.2 j hj
        have h₁ := low hj hr
        have h₂ : (1 : ℝ) ≤ weight a.2 j j := by exact_mod_cast hw
        linarith
      · push Not at hz
        rw [off_foot a h z hz]
    · rw [e]
      refine le_trans ?_ (le_meet (launch h a) η (a.1 + j))
      have := low hj hc
      push_cast
      linarith

/-- The scores read the word backwards. -/
theorem meet_run {w : List (Letter L)} (hw : Fits w) (h : Surface L) (η : ZMod L → ℤ) :
    meet (run w h) η = meet h (pullWord η w.reverse) := by
  induction w using List.reverseRecOn generalizing η with
  | nil => rfl
  | append_singleton w a ih =>
    have e : run (w ++ [a]) h = launch (run w h) a := by simp [run]
    rw [e, meet_launch _ _ (hw a (by simp)), ih fun b hb => hw b (by simp [hb])]
    simp [pullWord]

lemma meet_zero_right (h : Surface L) : meet h 0 = peak h := by
  simp [meet]

end TetrominoDeposition.Ring.Sign
