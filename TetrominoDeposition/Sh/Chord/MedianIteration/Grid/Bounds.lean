/-
Le Chen. P:sh-chord A4c. One maximizing route supplies all child allowances. Book, Chapters 14
and 20. Adapted from Cell/StripGridPieces, StripGridClosure and StripMarkedGrid.
-/
module

public import TetrominoDeposition.Sh.Chord.MedianIteration.Grid.Travel
public import TetrominoDeposition.Sh.Chord.MedianIteration.Retention.Trajectory
public import TetrominoDeposition.Sh.Chord.MedianIteration.ClosingTarget
public import TetrominoDeposition.Cell.SplitPiece

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set

namespace TetrominoDeposition.Sh.Link

open Graphical Cell
open Cell.Chord (point_weight relativeSite recordScore)

/-- The partition is chosen once, before taking the subset of visits.
At each visit one point of the piece lies in the closed halo. -/
theorem markStripGrid : MarkStripGrid := by
  intro N J T s p n W v m₀ a u ν C A R S w w₀ h hw hW hT hl hp hc E he
  obtain ⟨x,k,ho,hclear⟩ := Marked.Retention.pieces hT hl hp
  obtain ⟨d,hs,hd⟩ := hc x k ho
  let t := fun i : ℕ => (i:Time)*s
  let Z := fun i => markPositions N J T ν (t i) (t (i+1)) (x i) (x (i+1)) (k i)
  let y := fun i => relativeSite T ν (t i) (x i)
  refine Marked.Grid.grouped hw hW Z y d E hs ?_ ?_
  · intro i hi
    have htime : t i ≤ t (i+1) := Marked.Retention.times (Nat.le_succ i) s
    have hpiece := ho.2.1 i hi
    exact ⟨(hd i hi).1,
      ⟨t i,⟨le_rfl,htime⟩,x i,0,point_weight _ _ _ _,k i,hpiece,by simp,by simp [y]⟩,
      ⟨t (i+1),⟨htime,le_rfl⟩,x (i+1),k i,hpiece,0,point_weight _ _ _ _,by simp,by simp [y]⟩,
      (hd i hi).2.2.1⟩
  intro i j z hz
  let b := i.val*n+j.val
  have hend : ((b+1:ℕ):Time)*s = t b + s := by
    unfold t
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
  by_contra hn
  apply he i j z hz
  refine hclear b (StripGrid.index_lt i j) ν (Marked.halo T (t b) s ν W z) ?_ ?_
  · intro y r hr
    rw [hend]
    exact hr.1
  intro y r hr hmem
  exact hn ⟨relativeSite T ν r y,hmem,hr.2⟩

namespace Marked.Grid

lemma allowances {T s l : Time} {j n W : ℕ} {f : Film} {pick : Pick}
    {v : ℝ → ℝ} {m₀ r u ν C₀ C A R S w w₀ : ℝ}
    (hs : (n:Time)*l = s) (ht : (j:Time)*s = T) (hw : 0 < w) (hW : w ≤ W)
    (ha : 1 ≤ A) (hc : 13*C₀ ≤ C)
    (hf : pick f ∈ routes (frames f) (flags f) 0 T 0 ∧
      pay .output (m₀+u) (pick f).2 = recordScore T (m₀+u) (tape f))
    (hp : markControl (frames f) (flags f) v m₀ r u ν C₀ A R S w w₀ T l (j*n)) :
    let E := fun (i : Fin j) (k : Fin n) =>
      {x | f ∈ visit T ((i.val:Time)*s+(k.val:Time)*l) l ν W x pick}
    ∃ ℓ : Fin j → Fin n → ℕ, (∑ i, ∑ k, (ℓ i k:ℝ)) ≤ C*A*j*n ∧
      ∀ i, (∀ k, (E i k).Finite ∧ (E i k).ncard ≤ ℓ i k) ∧
        ∀ m : ℕ, ∀ g : Fin (m+1) → Fin n, StrictMono g →
          ∀ x : Fin (m+1) → ℤ, (∀ k, x k ∈ E i (g k)) →
            (∑ k : Fin m, (x k.succ - x k.castSucc).natAbs) ≤ 2 * ∑ k, ℓ i k := by
  intro E
  have hT : T = ((j*n:ℕ):Time)*l := by rw [Nat.cast_mul,mul_assoc,hs,ht]
  have h := markStripGrid (frames f) (flags f) T l j n W v m₀ r u ν C₀ A R S w w₀ (pick f)
    hw hW hT hf.1 hf.2 hp E
  have hbound : 13*C₀*A*j*n ≤ C*A*j*n := by gcongr
  obtain ⟨ℓ,hℓ,he⟩ := h (by
    intro i k x hx t
    have he : t = (i.val:Time)*s+(k.val:Time)*l := by
      unfold t
      rw [Nat.cast_add,Nat.cast_mul,add_mul,mul_assoc,hs]
    rw [he]
    exact hx)
  exact ⟨ℓ,hℓ.trans hbound,he⟩

end Marked.Grid

end TetrominoDeposition.Sh.Link
