/-
Le Chen. A path requests only the marked coordinates of its actual decisions. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.CertDef
public import TetrominoDeposition.Shells.Interior.CertLoose
public import TetrominoDeposition.Shells.Interior.GridCover

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ Tag)

variable {a b : ℝ} {p : History} {X : AxisZ} {n : ℕ} {J : Finset ℤ}

def flagged (a b : ℝ) (p : History) (c : GridCoord n J) : Prop :=
  ∃ t ∈ Ioo (gridEdge a b n c.1) (gridEdge a b n (c.1.val+1)), p.Uses t (gridTag c)

def pathCert (a b : ℝ) (n : ℕ) (J : Finset ℤ) (p : History) : BandCert n J := by
  classical
  exact fun c => if flagged a b p c then some true else none

lemma pathCert_flagged {c : GridCoord n J} (h : pathCert a b n J p c ≠ none) :
    flagged a b p c := by
  classical
  by_contra hf
  exact h (ite_eq_right hf)

lemma pathCert_accept (hp : p.Across X none (before a) (after b))
    (he : GridExact a b n J X) :
    Cell.Accepts true (pathCert a b n J p) (grid a b n J X) := by
  classical
  intro c x h
  by_cases hf : flagged a b p c
  · rw [pathCert,ite_eq_left hf] at h
    obtain rfl := Option.some.inj h
    obtain ⟨_,ht,d,hd,rfl,hz⟩ := hf
    obtain ⟨_,_,_,z,heq,_,hl⟩ := (loose_of_across hp).action d hd
    rw [Option.some.inj (heq.symm.trans hz)] at hl
    have hi : grid a b n J X c = true :=
      (he c).mpr ⟨_,ht,hl⟩
    simp [hi]
  · simp [pathCert,hf] at h

lemma accepted_flagged {c : GridCoord n J} {f : GridCoord n J → Bool}
    (h : Cell.Accepts true (pathCert a b n J p) f) (hf : flagged a b p c) :
    f c = true := by
  classical
  have hh : true ≤ f c := h c true (ite_eq_left hf)
  exact le_antisymm (by simp) hh

end TetrominoDeposition.Shells.Interior
