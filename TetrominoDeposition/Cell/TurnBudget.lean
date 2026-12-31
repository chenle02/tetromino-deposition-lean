/-
Le Chen. A gain at an integer tie, with a price interval for tilts. Book, Chapters 13 and 14.
For the comparison of competing sources, Chapter 13 credits the Hexagon preprint contributed by
Scott Armstrong. -/
module

public import TetrominoDeposition.Cell.TurnWitness
public import TetrominoDeposition.Cell.GridGainTarget
public import TetrominoDeposition.Cell.CountPathClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

open scoped ENNReal Topology Classical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {n : Counts} {w : List Launch} {T : Time} {r m q : ℕ}
  {u b δ c M : ℝ} {i j y : ℤ} {e : Bool} {A D : List Letter}

lemma budget_zero (hn : good n) (hd : exactDepth n) (T : Time) :
    budget n (fun _ => true) T 0 ≤ 2*(cellSearch n 0 T 0 : ℝ) := by
  obtain ⟨p,hp,he⟩ := (profile_max (b:=marks (fun _ => true)) (s:=0) (t:=T) (y:=0)
    hn (fun j => |(j:ℝ)|)).1
  have hl := short_route hd bot_le hp
  have hw := cell_size hp
  have h₁ : |p.2.1| ≤ (cellSearch n 0 T 0:ℤ) := by
    rw [sub_zero] at hw
    exact hw.1.trans (Int.ofNat_le.mpr hl)
  have h₂ := hw.2.2.trans (Int.ofNat_le.mpr hl)
  unfold budget
  rw [← he,offer,two_mul]
  exact add_le_add (by exact_mod_cast h₁) (by exact_mod_cast h₂)

lemma near_word (hn : good n) (hd : exactDepth n) (hy : 1 ≤ y)
    (B : Bits) (T : Time) (q : ℕ)
    (hr : 2*cellSearch n 0 T 0 + 1 ≤ r)
    (hp : priceRange y u b (packet T q n B))
    (hg : hasChange y u (keepOrdinary (packet T q n B))) :
    nearChange y u r (keepOrdinary (packet T q n B)) := by
  obtain ⟨A,⟨i,e⟩,D,he,g⟩ := hg
  refine ⟨A,(i,e),D,he,g,?_⟩
  simp only [priceRange,suffixHeight,he] at hp
  obtain ⟨j,hj,hz⟩ := turn_witness hy g b hp.2.1 hp.2.2.1
  rw [← he] at hz
  have hw := ((pairedWords.{0} (-q : ℤ) (2*q+2) T).1 n hn.1 B).2
  have h := (search_budget hn hw hz).trans (budget_zero hn hd T)
  have hh : |j| ≤ (2:ℤ)*cellSearch n 0 T 0 := by exact_mod_cast h
  change |i| ≤ (r:ℤ)
  obtain ⟨hl,hu⟩ := abs_le.mp hh
  apply abs_le.mpr
  omega

end Competition

end TetrominoDeposition.Cell
