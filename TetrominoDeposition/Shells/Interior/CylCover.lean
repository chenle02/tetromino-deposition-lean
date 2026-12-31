/-
Le Chen. Every ordinary layer lies in a closed piece. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.CylSlice
public import TetrominoDeposition.Shells.Interior.CylGrid

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ Tag)
open Variables (Scales Shape)
open Diameter

variable {a l T : ℝ} {n : ℕ} {p : History} {X : AxisZ} {c : Layer}

lemma cyl_edge (hn : n*l = T) (hn' : 0 < n)
    {t : ℝ} (ht : t ∈ Icc a (a+T)) :
    ∃ i : Fin n, t ∈ Icc (edge a l i) (edge a l i + l) := by
  classical
  have he : ∃ j : ℕ, t ≤ edge a l (j+1) := by
    refine ⟨n-1,?_⟩
    rw [Nat.sub_add_cancel hn',edge_last,hn]
    exact ht.2
  let i := Nat.find he
  have hi : i ≤ n-1 := by
    apply Nat.find_min'
    rw [Nat.sub_add_cancel hn',edge_last,hn]
    exact ht.2
  refine ⟨⟨i,by omega⟩,?_,?_⟩
  · change edge a l i ≤ t
    rcases eq_zero_or_pos i with hj|hj
    · rw [hj,edge_first]
      exact ht.1
    have hu : ¬ t ≤ edge a l (i-1+1) := Nat.find_min he (show i-1 < i by omega)
    rw [Nat.sub_add_cancel hj] at hu
    exact le_of_not_ge hu
  change t ≤ edge a l i + l
  rw [← edge_step]
  exact Nat.find_spec he

lemma cyl_edge_layer {s : ℝ} (hc : IsLayer none c) (ht : time c ∈ Icc s (s+l)) :
    c ∈ Icc (before s) (after (s+l)) := by
  have h₁ := cyl_before ht.1
  have h₂ := cyl_after ht.2
  have hh := (splice_before_lt_after (time c)).le
  rcases hc with he|he|he
  · exact ⟨h₁.trans_eq he.symm,he.trans_le (hh.trans h₂)⟩
  · exact ⟨(h₁.trans hh).trans_eq he.symm,he.trans_le h₂⟩
  exact (he.1 rfl).elim

lemma cyl_on {s : ℝ} (hs : Slice a T s l) (hp : slab a T X p)
    (hc : (cylPiece s l p).On none c) : p.On none c := by
  have hw := hs.within hp
  exact ⟨hc.1,hw.1.trans hc.2.1,hc.2.2.trans hw.2.2⟩

end TetrominoDeposition.Shells.Interior
