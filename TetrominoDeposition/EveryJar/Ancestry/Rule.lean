/-
Le Chen. T:line-variance (c), S:jar-parent and E:jar-update. Book, Chapter 13.
-/
module

public import TetrominoDeposition.EveryJar.AncestryTarget
public import TetrominoDeposition.EveryJar.Reward
public import TetrominoDeposition.Graphical.Row

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace TetrominoDeposition.EveryJar.Ancestry

open Graphical

/-- The full catalogue confines each reader to the footprint and its two neighbours. -/
private lemma offset_range (g : Mark) {c : ℤ} (hc : c ∈ readers g) :
    -1 ≤ c ∧ c ≤ (Landing.width g : ℤ) := by
  obtain ⟨_, _, _, h₀, h₁, _⟩ := jar_offsets g
  cases he : g.2 with
  | false =>
    rw [h₀ he, Finset.mem_Icc] at hc
    omega
  | true =>
    rw [(h₁ he).1, Finset.mem_Icc] at hc
    exact hc

/-- A zero-cost reader ensures a nonempty set of signed maximizers even at the floor.
The least of them serves every output of the launch. -/
theorem parent_rule : JarParentRule := by
  intro g h
  let W := (readers g).filter fun c => jarScore g h c = (landing g h : ℤ)
  have hW : W.Nonempty := by
    obtain ⟨d, hd, he⟩ := signed_max g h
    exact ⟨d, Finset.mem_filter.mpr ⟨hd, he.symm⟩⟩
  have hm : jarOffset g h = W.min' hW := by
    unfold jarOffset
    exact dite_eq_left hW
  have hw : jarOffset g h ∈ W := hm.symm ▸ W.min'_mem hW
  obtain ⟨hc, he⟩ := Finset.mem_filter.mp hw
  obtain ⟨hl, hu⟩ := offset_range g hc
  refine ⟨hc, hl, hu, ?_, ?_, ?_⟩
  · intro d hd
    constructor
    · rw [he]
      have := read_le g h hd
      unfold jarScore
      omega
    · intro htie
      rw [hm]
      exact W.min'_le d (Finset.mem_filter.mpr ⟨hd, htie.trans he⟩)
  · intro j _
    unfold jarScore at he
    unfold raise weight
    omega
  · intro a y z hyz
    simp only [jarParent, (jar_offsets g).2.2.1, Finset.mem_Icc]
    split <;> split <;> omega

end TetrominoDeposition.EveryJar.Ancestry
