/-
Le Chen. Before-to-before panels inside an unrestricted ordinary history. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.Diameter.SpliceSum
public import TetrominoDeposition.Shells.Diameter.Panels
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Diameter

open Cell (AxisZ)

variable {X : AxisZ} {p : History} {a t : ℝ} {m j : ℕ}

def spliceFace (a t : ℝ) (j : ℕ) := before (a+j*t)

def splicePanel (p : History) (a t : ℝ) (j : ℕ) :=
  p.restrict (spliceFace a t j) (spliceFace a t (j+1))

lemma spliceFace_zero (a t : ℝ) : spliceFace a t 0 = before a := by simp [spliceFace]

lemma spliceFace_mono (a : ℝ) (ht : 0 ≤ t) : Monotone (spliceFace a t) := by
  intro i j hij
  have he := add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) ht) a
  rcases he.eq_or_lt with he | he
  · unfold spliceFace
    rw [he]
  · exact Prod.Lex.toLex_le_toLex.mpr (.inl he)

lemma splicePanel_within (ht : 0 ≤ t)
    (hw : p.Within (before a) (before (a+m*t))) (hj : j < m) :
    p.Within (spliceFace a t j) (spliceFace a t (j+1)) := by
  have hm := spliceFace_mono a ht
  rw [← spliceFace_zero a t] at hw
  exact ⟨hw.1.trans (hm (Nat.zero_le j)),hm (Nat.le_succ j),
    (hm (Nat.succ_le_of_lt hj)).trans hw.2.2⟩

lemma splicePanel_start (p : History) (a t : ℝ) (j : ℕ) :
    (splicePanel p a t j).start = p.site (before (a+j*t)) := rfl

lemma splicePanel_end (h : Cutting X) (hp : p.Valid X none) (ht : 0 ≤ t)
    (hw : p.Within (before a) (before (a+m*t))) (hj : j < m) :
    (splicePanel p a t j).finish = p.site (before (a+(↑(j+1:ℕ):ℝ)*t)) :=
  (splice_restrict h hp (.inl rfl) (.inl rfl) (splicePanel_within ht hw hj)).2.2

lemma splice_panels (h : Cutting X) (hp : p.Valid X none) (ht : 0 ≤ t)
    (hw : p.Within (before a) (before (a+m*t))) (v : ℝ) :
    (∀ j < m, panel (a+j*t) t X (splicePanel p a t j)) ∧
    (∀ j, j+1 < m → (splicePanel p a t j).finish = (splicePanel p a t (j+1)).start) ∧
    (∑ j ∈ Finset.range m, (splicePanel p a t j).cost v) =
      (p.restrict (before a) (before (a+m*t))).cost v := by
  refine ⟨fun j hj => ?_,fun j hj => ?_,?_⟩
  · have he := (splice_restrict h hp (.inl rfl) (.inl rfl) (splicePanel_within ht hw hj)).1
    have he' : spliceFace a t (j+1) = before (a+j*t+t) := by
      unfold spliceFace
      rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_assoc]
    unfold panel
    rw [← he']
    exact he
  · exact splicePanel_end h hp ht hw (Nat.lt_of_succ_lt hj)
  · have hf : p.Within (spliceFace a t 0) (spliceFace a t m) := by
      rw [spliceFace_zero]
      exact hw
    have he := splice_cost_sum h hp (spliceFace_mono a ht) (fun j => .inl rfl) hf v
    rw [spliceFace_zero] at he
    exact he

end TetrominoDeposition.Shells.Diameter
