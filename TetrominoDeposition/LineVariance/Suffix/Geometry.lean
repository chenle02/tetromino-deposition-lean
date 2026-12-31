/-
Le Chen. T:line-variance. Backward localization on integer lifts.
The two end tests use the old interval even when a single letter moves both.
-/
module

public import TetrominoDeposition.LineVariance.SuffixTarget
public import TetrominoDeposition.Ring.Cut

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace TetrominoDeposition.LineVariance.Suffix

open Graphical TetrominoDeposition.Ring

variable {L : ℕ}

lemma interval_cons (a : Letter L) (v : List (Letter L)) :
    suffixInterval (a :: v) =
      (if a.1 ∈ anchorBand L (suffixInterval v).1 (suffixInterval v).1
        then (suffixInterval v).1 - 4 else (suffixInterval v).1,
       if a.1 ∈ anchorBand L (suffixInterval v).2 (suffixInterval v).2
        then (suffixInterval v).2 + 4 else (suffixInterval v).2) := by
  rw [suffixInterval]

lemma contains_zero (v : List (Letter L)) :
    (suffixInterval v).1 ≤ 0 ∧ 0 ≤ (suffixInterval v).2 := by
  induction v with
  | nil => exact ⟨le_rfl, le_rfl⟩
  | cons a v ih =>
    simp only [interval_cons]
    constructor <;> split <;> omega

/-- A lift of the anchor suffices, even if the band crosses the periodic seam. -/
lemma mem_band {l b i : ℤ} {r : ZMod L} (hi : (i : ZMod L) = r)
    (hl : l - 3 ≤ i) (hb : i ≤ b) : r ∈ anchorBand L l b :=
  Finset.mem_image.mpr ⟨i, Finset.mem_Icc.mpr ⟨hl, hb⟩, hi⟩

/-- An edge leaving the old interval forces a hit at the corresponding end.
The anchor lift x − j is determined by the covered point and its offset. -/
lemma predecessor {a : Letter L} {v : List (Letter L)} {x z q : ℤ}
    (hx : x ∈ Set.Icc (suffixInterval v).1 (suffixInterval v).2)
    (he : Edge a x z q) :
    z ∈ Set.Icc (suffixInterval (a :: v)).1 (suffixInterval (a :: v)).2 := by
  obtain ⟨hl, hb⟩ := hx
  simp only [interval_cons, Set.mem_Icc]
  rcases he with ⟨j, hj, hcol, c, hc, rfl, _⟩ | ⟨_, rfl, _⟩
  · obtain ⟨hj₀, hj₃⟩ := Finset.mem_Icc.mp (footprint_range _ _ hj)
    obtain ⟨hc₁, hc₄⟩ := Finset.mem_Icc.mp (readers_range hc)
    have ha : ((x - j : ℤ) : ZMod L) = a.1 := by
      rw [Int.cast_sub, ← hcol, add_sub_cancel_right]
    constructor
    · split
      · omega
      · rename_i miss
        by_contra h
        exact miss (mem_band ha (by omega) (by omega))
    · split
      · omega
      · rename_i miss
        by_contra h
        exact miss (mem_band ha (by omega) (by omega))
  · constructor <;> split <;> omega

/-- Split the reversed walk at the earliest letter, retaining the lift at the cut. -/
lemma path_input (v : List (Letter L)) :
    ∀ p ∈ Paths v 0, p.2.1 ∈ Set.Icc (suffixInterval v).1 (suffixInterval v).2 := by
  induction v with
  | nil =>
    rw [paths_nil]
    rintro p hp
    obtain rfl := Set.mem_singleton_iff.mp hp
    exact ⟨le_rfl, le_rfl⟩
  | cons a v ih =>
    rintro ⟨zs, y, q⟩ hp
    change Walk (a :: v).reverse 0 zs y q at hp
    rw [List.reverse_cons, walk_append_iff] at hp
    obtain ⟨x, us, ws, r, d, hu, hw, _, _⟩ := hp
    rw [Walk] at hw
    obtain ⟨z, t, tail, _, he, hnil⟩ := hw
    rw [Walk] at hnil
    obtain ⟨_, rfl, _⟩ := hnil
    exact predecessor (ih (us, x, d) hu) he

/-- Outside the candidate set the insertion fixes the starting value of every
path, so the two maxima agree for the same collection of paths. -/
lemma outside (hL : 9 ≤ L) (v : List (Letter L)) (a : Letter L)
    (ha : a.1 ∉ suffixAnchors v) (h : Surface L) :
    run (a :: v) h 0 = run v h 0 := by
  have width : ∀ g : Mark, Landing.width g ≤ 4 := by decide
  have hv : Fits v := fun b _ => lt_of_le_of_lt (width b.2) (by omega)
  have eq : (fun p : List ℤ × ℤ × ℤ => launch h a p.2.1 + (p.2.2 : ℝ)) '' Paths v 0 =
      (fun p : List ℤ × ℤ × ℤ => h p.2.1 + (p.2.2 : ℝ)) '' Paths v 0 := by
    apply Set.image_congr
    intro p hp
    apply congrArg (· + (p.2.2 : ℝ))
    apply off_foot
    intro j hj hcol
    obtain ⟨hl, hb⟩ := path_input v p hp
    obtain ⟨hj₀, hj₃⟩ := Finset.mem_Icc.mp (footprint_range _ _ hj)
    have he : ((p.2.1 - j : ℤ) : ZMod L) = a.1 := by
      rw [Int.cast_sub, ← hcol, add_sub_cancel_right]
    exact ha (mem_band he (by omega) (by omega))
  have ht := paths_top hv (launch h a) 0
  rw [eq] at ht
  change run v (launch h a) 0 = run v h 0
  simpa only [Int.cast_zero] using ht.unique (paths_top hv h 0)

lemma card_bounds [NeZero L] (v : List (Letter L)) :
    1 ≤ (suffixAnchors v).card ∧ (suffixAnchors v).card ≤ L ∧
      (suffixAnchors v).card ≤ inputLength v + 3 := by
  obtain ⟨hl, hb⟩ := contains_zero v
  refine ⟨Finset.one_le_card.mpr ⟨0, mem_band (Int.cast_zero) (by omega) hb⟩,
    (Finset.card_le_univ _).trans_eq (ZMod.card L), ?_⟩
  unfold suffixAnchors anchorBand inputLength
  refine Finset.card_image_le.trans ?_
  rw [Int.card_Icc, Int.card_Icc]
  omega

end TetrominoDeposition.LineVariance.Suffix
