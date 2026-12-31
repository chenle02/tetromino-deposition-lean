/-
Le Chen. Closed strips and their open-left clock intervals. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Selected.TraceQuiet
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Selected

open Cell (AxisZ)
open Variables (Scales)
open Diameter (slab)

open Diameter (meshLeft meshRight mesh_span mesh_faces Visible Probe probe probe_read
  probe_pair slab_on)

variable {m n : ℕ} {site : Fin m → ℤ} {r : Fin m → ℝ} {right : Bool}
  {T v a t L : ℝ} {X Y : AxisZ} {p q : History} {D : Fin n → Finset ℤ}

lemma before_mono : Monotone before := by
  intro x y h
  rcases h.eq_or_lt with he | hl
  · exact (congrArg before he).le
  · exact Prod.Lex.toLex_le_toLex.mpr (.inl hl)

lemma after_mono : Monotone after := by
  intro x y h
  rcases h.eq_or_lt with he | hl
  · exact (congrArg after he).le
  · exact Prod.Lex.toLex_le_toLex.mpr (.inl hl)

lemma inner_band (ha : 0 ≤ a) (hT : a+t ≤ T) :
    Icc (before a) (after (a+t)) ⊆ Icc (before 0) (after (0+T)) :=
  Icc_subset_Icc (before_mono ha) (after_mono (hT.trans_eq (zero_add T).symm))

lemma trace_inside (hL : 0 ≤ L) (ht : (n:ℝ)*L = t) (j : Fin n) :
    Icc (meshLeft a L j) (meshRight a L j) ⊆ Icc (before a) (after (a+t)) := by
  subst t
  exact Icc_subset_Icc (before_mono (le_add_of_nonneg_right
    (mul_nonneg (Nat.cast_nonneg j.val) hL))) (after_mono (add_le_add_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr j.isLt) hL) a))

lemma strip_before {j : ℕ} {u : ℝ}
    (hu : u ∈ Ioc (a + j*L) (a + ((j+1:ℕ):ℝ)*L)) : Window a L j (before u) :=
  ⟨.inl rfl,before_mono hu.1.le,(Diameter.splice_before_lt_after u).le.trans (after_mono hu.2)⟩

lemma strip_locate {u : ℝ} (ht : (n:ℝ)*L = t) (hu : u ∈ Ioc a (a+t)) :
    ∃ j : Fin n, u ∈ Ioc (a + j.val*L) (a + ((j.val+1:ℕ):ℝ)*L) := by
  subst t
  induction n with
  | zero => simp at hu
  | succ n ih =>
    by_cases h : u ≤ a + n*L
    · obtain ⟨j,hj⟩ := ih ⟨hu.1,h⟩
      exact ⟨j.castSucc,hj⟩
    · exact ⟨Fin.last n,lt_of_not_ge h,hu.2⟩

lemma strip_time {j : ℕ} {c d : Layer} (hc : c ∈ Icc (meshLeft a L j) (meshRight a L j))
    (hd : d ∈ Icc (meshLeft a L j) (meshRight a L j)) : |time c - time d| ≤ L := by
  have ht : Monotone time := fun _ _ => Prod.Lex.monotone_fst _ _
  rw [← mesh_span a L j]
  exact abs_sub_le_iff.mpr ⟨sub_le_sub (ht hc.2) (ht hd.1),sub_le_sub (ht hd.2) (ht hc.1)⟩

end TetrominoDeposition.Shells.Selected
