/-
Le Chen. Residue classes of panel tests are separated in space or time. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Diameter.GridTrials
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Diameter

variable {u t W D z : ℝ} {N : ℕ} {i j : ℕ × ℤ}

def colourTrial (N : ℕ) (hN : 0 < N) (i : ℕ × ℤ) : Fin N :=
  ⟨(i.2 % (N:ℤ)).toNat,by
    have h : (0:ℤ) < N := by exact_mod_cast hN
    have := Int.emod_lt_of_pos i.2 h
    omega⟩

private lemma colour_gap (hN : 0 < N) (hlt : i.2 < j.2)
    (he : colourTrial N hN i = colourTrial N hN j) : (i.2:ℝ)+N ≤ j.2 := by
  have hn : (0:ℤ) < N := by exact_mod_cast hN
  have he' := congrArg (fun k : Fin N => (k.val:ℤ)) he
  simp only [colourTrial,Int.toNat_of_nonneg (Int.emod_nonneg _ hn.ne')] at he'
  have hd : (N:ℤ) ∣ j.2 - i.2 := Int.modEq_iff_dvd.mp he'
  have h : i.2 + (N:ℤ) ≤ j.2 := by
    have := Int.le_of_dvd (sub_pos.mpr hlt) hd
    omega
  exact_mod_cast h

lemma trial_apart (hW : 0 < W) (ht : 0 < t) (hd : 2*D < (N:ℝ)) (hN : 0 < N)
    (hne : i ≠ j) (he : colourTrial N hN i = colourTrial N hN j) :
    (trialRegion u t W D z i).apart (trialRegion u t W D z j) := by
  have time (k l : ℕ) (h : k < l) : u+k*t+t ≤ u+l*t := by
    have h' : (k:ℝ)+1 ≤ l := by exact_mod_cast (Nat.succ_le_of_lt h)
    linarith only [mul_le_mul_of_nonneg_right h' ht.le]
  rcases lt_trichotomy i.1 j.1 with h|h|h
  · exact .inl (time _ _ h)
  · refine .inr (.inr (Set.disjoint_left.mpr ?_))
    intro k hi hj
    change |(k:ℝ)-(z+i.2*W)| ≤ D*W at hi
    change |(k:ℝ)-(z+j.2*W)| ≤ D*W at hj
    rw [abs_le] at hi hj
    have hg := mul_lt_mul_of_pos_right hd hW
    rcases lt_or_gt_of_ne (show i.2 ≠ j.2 from fun e => hne (Prod.ext h e)) with h'|h'
    · have hx := mul_le_mul_of_nonneg_right (colour_gap hN h' he) hW.le
      linarith only [hi.2,hj.1,hx,hg]
    · have hx := mul_le_mul_of_nonneg_right (colour_gap hN h' he.symm) hW.le
      linarith only [hi.1,hj.2,hx,hg]
  · exact .inr (.inl (time _ _ h))

end TetrominoDeposition.Shells.Diameter
