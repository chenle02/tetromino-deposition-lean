/-
Le Chen. T:line-variance (c). Book, Chapter 13. L:jar-cut gives a left interval. Its endpoint is the
explicit cut used by jarRead.
-/
module

public import TetrominoDeposition.EveryJar.ClockTarget
public import TetrominoDeposition.EveryJar.Cut

@[expose] public section

set_option autoImplicit false

namespace TetrominoDeposition.EveryJar.Race

open Graphical Landing

private lemma mem_takers {g : Mark} {P : JarBoard} {a y : ℤ} :
    y ∈ jarTakers g P a ↔ JarAccepts g P a y := by
  classical
  rw [jarTakers, Finset.mem_filter]
  exact ⟨And.right, fun h =>
    ⟨Finset.mem_image.2 ⟨y - a, (accepts_range h).1, add_sub_cancel _ _⟩, h⟩⟩

/-- Left wins extend through the rightmost taker. Right wins stop the left
interval strictly before the first taker. The old cut handles the empty case. -/
theorem nextCut : JarNextCut := by
  intro g P k a y
  obtain ⟨b, hb⟩ := (jar_cut_colours g P k a (fun _ _ => True) (fun _ _ => True)
    (fun _ _ _ => ⟨fun _ => trivial, fun _ => trivial⟩)).1
  rw [jarNextCut]
  split
  · next ha =>
      constructor
      · rintro (⟨ht, -⟩ | ⟨-, hk⟩)
        · exact Finset.le_max' _ _ (Finset.mem_insert_of_mem (mem_takers.2 ht))
        · exact hk.trans (Finset.le_max' _ _ (Finset.mem_insert_self _ _))
      · intro hy
        apply (hb y).2
        refine hy.trans (Finset.max'_le _ _ _ ?_)
        intro x hx
        apply (hb x).1
        rcases Finset.mem_insert.1 hx with he | ht
        · by_cases h : JarAccepts g P a x
          · exact Or.inl ⟨h, ha⟩
          · exact Or.inr ⟨h, he.le⟩
        · exact Or.inl ⟨mem_takers.1 ht, ha⟩
  · next ha =>
      constructor
      · intro hy
        refine Finset.le_min' _ _ _ ?_
        intro x hx
        rcases Finset.mem_insert.1 hx with rfl | ht
        · exact hy.elim (fun h => absurd h.2 ha) And.right
        · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 ht
          have hz' : ¬z ≤ y := fun h =>
            ((hb z).2 (h.trans ((hb y).1 hy))).elim
              (fun h => ha h.2) (fun h => h.1 (mem_takers.1 hz))
          omega
      · intro hy
        rw [Finset.le_min'_iff] at hy
        refine Or.inr ⟨fun h => ?_, hy k (Finset.mem_insert_self _ _)⟩
        have := hy (y - 1) (Finset.mem_insert_of_mem
          (Finset.mem_image.2 ⟨y, mem_takers.2 h, rfl⟩))
        omega

end TetrominoDeposition.EveryJar.Race
