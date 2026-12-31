/-
Le Chen. Path counts and exponential bounds on the line. Book, Chapters 4, 13, 14 and 16.
-/
module

public import TetrominoDeposition.Cell.WordStop

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {n : Counts} {b : Bits} {s r t : Time} {x y z : ℤ} {k : ℕ}

variable {w w' : Set Time} {cs : List ℤ} {q c : ℤ} {X : ClockField}

lemma chain_stream (hn : regular n) (b : Bits) (h : chain (stream true n b) s k y w) :
    chain n s k y w := by
  induction k generalizing y w with
  | zero => trivial
  | succ k ih =>
    obtain ⟨u,hu,j,hj,hr,c,hc,ht⟩ := h
    exact ⟨u,hu,j,hj,((stream_ring hn b true).mp hr).1,c,hc,ih ht⟩

lemma sticky_good (hn : good n) (b : Bits) : good (stream true n b) := by
  refine ⟨((decomposition _ hn.1 b).2 true).1,?_⟩
  intro s t hst y
  obtain ⟨k,hk⟩ := hn.2 s t hst y
  exact ⟨k,fun h => hk (chain_stream hn.1 b h)⟩

lemma sticky_finite (hn : good n) (b : Bits) (hst : s ≤ t) (y : ℤ) :
    (stickyPaths n b s t y).Finite :=
  (path_formula (sticky_good hn b) (marks allSticky) s t hst y).1

lemma sticky_layer (n : Counts) (b : Bits) (s t : Time) (y : ℤ) (k : ℕ) :
    {p ∈ stickyPaths n b s t y | p.1.length = k} =
      wordValue y '' {l ∈ (moveWords k : Set _) | wordValue y l ∈ stickyPaths n b s t y} := by
  ext p
  constructor
  · rintro ⟨hp,hk⟩
    have hw : p.1 ∈ moveWords p.1.length := route_word hp
    have he : p = wordValue y p.1 := route_value hp
    rw [hk] at hw
    exact ⟨p.1,⟨hw,he ▸ hp⟩,he.symm⟩
  · rintro ⟨l,⟨hl,hp⟩,rfl⟩
    exact ⟨hp,word_length hl⟩

end TetrominoDeposition.Cell
