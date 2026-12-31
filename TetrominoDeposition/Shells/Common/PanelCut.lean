/-
Le Chen. Cuts for free endpoints including a decision on the final face. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Common.PanelScore
public import TetrominoDeposition.Shells.Selected.PanelCost
public import TetrominoDeposition.Shells.Diameter.SpliceStay
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Common

open Cell (AxisZ)
open Variables (Scales)

variable {X : AxisZ} {p : History} {u s w y : ℝ} {k : ℕ}

def face (u s : ℝ) (j : ℕ) := if j = 0 then before u else after (u+j*s)

def clip (p : History) (u s : ℝ) (j : ℕ) :=
  max p.first (min p.last (face u s j))

lemma face_left (u s : ℝ) (j : ℕ) : before (u+j*s) ≤ face u s j := by
  by_cases h : j = 0
  · simp [face,h]
  · rw [face,ite_eq_right h]
    exact (Diameter.splice_before_lt_after _).le

lemma face_right (u s : ℝ) (j : ℕ) : face u s (j+1) = after (u+j*s+s) := by
  simp [face,Nat.cast_add,add_mul,add_assoc]

lemma clip_mono (p : History) (u : ℝ) (hs : 0 < s) : Monotone (clip p u s) := by
  have hf : Monotone (face u s) := by
    apply monotone_nat_of_le_succ
    intro j
    rw [face_right,face]
    split
    · subst j
      simp only [Nat.cast_zero,zero_mul,add_zero]
      exact Prod.Lex.toLex_le_toLex.mpr (.inl (lt_add_of_pos_right _ hs))
    · exact Prod.Lex.toLex_le_toLex.mpr (.inl (lt_add_of_pos_right _ hs))
  exact fun _ _ hij => max_le_max le_rfl (min_le_min le_rfl (hf hij))

lemma clip_on (hp : p.Valid X none) (u s : ℝ) (j : ℕ) :
    p.On none (clip p u s j) := by
  refine ⟨?_,le_max_left _ _,max_le hp.2.2.1 (min_le_left _ _)⟩
  unfold clip
  rcases max_choice p.first (min p.last (face u s j)) with h|h <;> rw [h]
  · exact hp.1
  rcases min_choice p.last (face u s j) with h|h <;> rw [h]
  · exact hp.2.1
  unfold face
  split
  · exact .inl rfl
  · exact .inr (.inl rfl)

lemma clip_inside {j : ℕ} (hn : clip p u s j < clip p u s (j+1)) :
    before (u+j*s) ≤ clip p u s j ∧ clip p u s (j+1) ≤ after (u+j*s+s) := by
  unfold clip at hn ⊢
  rw [face_right] at hn ⊢
  have ht := (max_lt_iff.mp hn).1
  have hu : p.first < min p.last (after (u+j*s+s)) :=
    (lt_max_iff.mp ht).resolve_left (lt_irrefl _)
  have hv : face u s j < p.last := by
    by_contra! he
    rw [min_eq_left he] at hn
    exact hn.not_ge (max_le_max le_rfl (min_le_left _ _))
  rw [min_eq_right hv.le,max_eq_right hu.le]
  exact ⟨(face_left _ _ _).trans (le_max_right _ _),min_le_right _ _⟩

lemma clip_ends (hk : 1 ≤ k) (hp : Segment u (k*s) y w X p) :
    p.first = clip p u s 0 ∧ p.last = clip p u s k := by
  simp only [clip,face,ite_true,ite_eq_right (Nat.ne_of_gt hk)]
  rw [max_eq_left ((min_le_right _ _).trans hp.2.1),
      min_eq_left hp.2.2.1,max_eq_right hp.1.2.2.1]
  exact ⟨rfl,rfl⟩

end TetrominoDeposition.Shells.Common
