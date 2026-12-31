/-
Le Chen. Cut at the before layer internally and at the after layer at the last endpoint.
Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Selected.Miss
public import TetrominoDeposition.Shells.Diameter.MeshLayer
public import TetrominoDeposition.Shells.Diameter.SpliceStay

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Selected

open Diameter (meshLeft meshRight splice_before_lt_after)

def panelFace (a r : ℝ) (n j : ℕ) :=
  if j < n then meshLeft a r j else after (a+(j:ℝ)*r)

variable {a r : ℝ} {n j : ℕ}

lemma panelFace_zero (a r : ℝ) (hn : 0 < n) : panelFace a r n 0 = before a := by
  simp [panelFace,hn,meshLeft]

lemma panelFace_end (a r : ℝ) (n : ℕ) : panelFace a r n n = after (a+n*r) := by
  simp [panelFace]

lemma panelFace_layer (a r : ℝ) (n j : ℕ) : IsLayer none (panelFace a r n j) := by
  unfold panelFace
  split
  · exact .inl rfl
  · exact .inr (.inl rfl)

lemma panelFace_mono (a : ℝ) (hr : 0 < r) (n : ℕ) : Monotone (panelFace a r n) := by
  intro i j hij
  rcases hij.eq_or_lt with e | h
  · rw [e]
  have ht := add_lt_add_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr h) hr) a
  unfold panelFace
  split <;> split <;> exact Prod.Lex.toLex_le_toLex.mpr (.inl ht)

lemma panelFace_right (a r : ℝ) (n j : ℕ) :
    panelFace a r n (j+1) ≤ meshRight a r j ∧
    time (meshRight a r j) = time (panelFace a r n (j+1)) := by
  unfold panelFace
  split
  · exact ⟨(splice_before_lt_after _).le,rfl⟩
  · exact ⟨le_rfl,rfl⟩

lemma panelFace_finish (a r : ℝ) (j : ℕ) :
    meshRight a r j = after (a+j*r+r) := by
  unfold meshRight
  rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_assoc]

end TetrominoDeposition.Shells.Selected
