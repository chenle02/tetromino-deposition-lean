/-
Le Chen. The new cut of L:jar-cut is `jarNextCut`: proof of `JarNextCut`. Book, Chapter 13. The
sites between the winner and an accepting site accept too.
-/
module

public import TetrominoDeposition.EveryJar.ClockTarget
public import TetrominoDeposition.EveryJar.Cut

@[expose] public section
noncomputable section

namespace TetrominoDeposition.EveryJar

open Graphical Landing

namespace Clock

variable {g : Mark} {P : JarBoard} {k a y : ℤ}

lemma mem_jarTakers : y ∈ jarTakers g P a ↔ JarAccepts g P a y := by
  classical
  unfold jarTakers
  simp only [Finset.mem_filter, Finset.mem_image, and_iff_right_iff_imp]
  exact fun h => ⟨y - a, (accepts_range h).1, by ring⟩

lemma depart_of_accepts (h : JarAccepts g P a y) : jarDepart g P a ≠ ⊥ := by
  intro e
  refine h.1 ?_
  unfold jarOffer
  split_ifs
  · rw [e, WithBot.bot_add]
  · rfl

/-- If t accepts then so does every site between the last covered site and t. -/
lemma accepts_below {t j : ℤ} (ht : JarAccepts g P a t) (hj : j ∈ footprint g)
    (h1 : a + j ≤ y) (h2 : y ≤ t) : JarAccepts g P a y := by
  have r := (accepts_range ht).2.2
  have hj' := mem_jar.1 hj
  rcases h2.eq_or_lt with e | h
  · rwa [e]
  · exact covered_accepts (depart_of_accepts ht) (mem_jar.2 (by omega))

/-- If t accepts then so does every site between t and the first covered site. -/
lemma accepts_above {t j : ℤ} (ht : JarAccepts g P a t) (hj : j ∈ footprint g)
    (h1 : y ≤ a + j) (h2 : t ≤ y) : JarAccepts g P a y := by
  have r := (accepts_range ht).2.1
  have hj' := mem_jar.1 hj
  rcases h2.eq_or_lt with e | h
  · rwa [← e]
  · exact covered_accepts (depart_of_accepts ht) (mem_jar.2 (by omega))

end Clock

open Clock

/-- **The cut after a letter.** -/
theorem jar_next_cut : JarNextCut := by
  intro g P k a y
  unfold JarLeftAfter jarNextCut
  split_ifs with hr
  · have hm (s : Finset ℤ) (h : s.Nonempty) : y ≤ s.max' h ↔ ∃ t ∈ s, y ≤ t :=
      ⟨fun hy => ⟨_, s.max'_mem h, hy⟩, fun ⟨t, ht, hy⟩ => hy.trans (s.le_max' t ht)⟩
    rw [hm]
    constructor
    · rintro (⟨h, -⟩ | ⟨-, h⟩)
      · exact ⟨y, Finset.mem_insert_of_mem (mem_jarTakers.2 h), le_rfl⟩
      · exact ⟨k, Finset.mem_insert_self _ _, h⟩
    · rintro ⟨t, ht, hy⟩
      by_cases h : JarAccepts g P a y
      · exact Or.inl ⟨h, hr⟩
      refine Or.inr ⟨h, ?_⟩
      rcases Finset.mem_insert.1 ht with rfl | ht
      · exact hy
      rw [mem_jarTakers] at ht
      by_contra hk
      obtain ⟨j, hj, hl, -⟩ := ((jar_cut_choice g k).2.2 P a (depart_of_accepts ht)).1 hr
      exact h (accepts_below ht hj (by omega) hy)
  · rw [Finset.le_min'_iff]
    constructor
    · rintro (⟨-, h⟩ | ⟨h, hk⟩)
      · exact absurd h hr
      intro b hb
      rcases Finset.mem_insert.1 hb with rfl | hb
      · exact hk
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hb
      rw [mem_jarTakers] at ht
      by_contra hn
      obtain ⟨j, hj, hl, -⟩ :=
        ((jar_cut_choice g k).2.2 P a (depart_of_accepts ht)).2 (not_lt.1 hr)
      exact h (accepts_above ht hj (by omega) (by omega))
    · intro h
      refine Or.inr ⟨fun hy => ?_, h k (Finset.mem_insert_self _ _)⟩
      have := h (y - 1) (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (mem_jarTakers.2 hy)))
      omega

end TetrominoDeposition.EveryJar
