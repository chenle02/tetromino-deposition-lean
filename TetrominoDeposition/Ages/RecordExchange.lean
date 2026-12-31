/-
Le Chen. A gain in either direction supplies a pair for the record selection. Book, Chapter
14.
-/
module

public import TetrominoDeposition.Ages.RecordExchangeSide
public import TetrominoDeposition.Ages.LargeChange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Ages.Diagram

open Graphical Cell

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω} {ω : Ω}
  {u r l L R C D : ℝ} {j Z P M : ℤ}

/-- Any central winners may be used. The gain selects a side, and the
witnesses for the record event are always given in increasing order. -/
lemma record_exchange (h : LineInput.{v}) (hn : good (X.N ω)) (hd : exactDepth (X.N ω))
    (hl : 0 < l) (hL : 1 ≤ L) (hD : 0 < D) (hR : 1 ≤ R) (hC : L*R ≤ C) (hj : 0 < j)
    (hZ : X.HasScore 0 r u Z 0 ω (X.score 0 r u 0 ω))
    (hP : X.HasScore 0 r u P j ω (X.score 0 r u j ω))
    (hM : X.HasScore 0 r u M (-j) ω (X.score 0 r u (-j) ω))
    (hp : (P : ℝ)-Z ∈ Icc (D/l) (R*(D/l)))
    (hm : (Z : ℝ)-M ∈ Icc (D/l) (R*(D/l)))
    (hg : D/2 < X.tiltGain u r (L*l) ω)
    (bp : X.score 0 r (u+L*l) j ω - X.score 0 r u j ω + ((u+L*l)-u)*j -
      (X.score 0 r (u+L*l) 0 ω - X.score 0 r u 0 ω) ≤ C*D)
    (bm : X.score 0 r (u-L*l) (-j) ω - X.score 0 r u (-j) ω + ((u-L*l)-u)*(-j : ℤ) -
      (X.score 0 r (u-L*l) 0 ω - X.score 0 r u 0 ω) ≤ C*D) :
    ω ∈ X.pairEvent (1/(4*L)) C u r D (D/l) := by
  have hC' : 0 ≤ C :=
    (mul_nonneg (zero_le_one.trans hL) (zero_le_one.trans hR)).trans hC
  have hz : ∃ q, X.HasScore 0 r u Z 0 ω q ∧ X.score 0 r u 0 ω - C*D ≤ q :=
    ⟨_,hZ,sub_le_self _ (mul_nonneg hC' hD.le)⟩
  have hside :
      D/4 < X.score 0 r (u+L*l) 0 ω - X.score 0 r u 0 ω - ((u+L*l)-u)*Z ∨
      D/4 < X.score 0 r (u-L*l) 0 ω - X.score 0 r u 0 ω - ((u-L*l)-u)*Z := by
    unfold tiltGain at hg
    apply or_iff_not_imp_left.mpr
    intro he
    linarith only [hg,le_of_not_gt he]
  rcases hside with hg'|hg'
  · have hc (i : ℤ) (hi : (P : ℝ)-Z < (i : ℝ)-Z) :
        (0 < j ∧ P ≤ i) ∨ (j < 0 ∧ i ≤ P) :=
      .inl ⟨hj,(Int.cast_le (R := ℝ)).mp ((sub_lt_sub_iff_right _).mp hi).le⟩
    obtain ⟨i,h₁,h₂,hi⟩ := exchange_candidate (Z := Z) (u := u) (w := u+L*l)
      h hn hd hl hL hD hR hC (fun i => (i : ℝ)-Z) (by intro i; ring) hc hP hp hg' bp
    exact ⟨Z,i,h₁,h₂,hz,hi,.inl hZ⟩
  · have hc (i : ℤ) (hi : (Z : ℝ)-M < (Z : ℝ)-i) :
        (0 < -j ∧ M ≤ i) ∨ (-j < 0 ∧ i ≤ M) :=
      .inr ⟨neg_neg_of_pos hj,(Int.cast_le (R := ℝ)).mp ((sub_lt_sub_iff_left _).mp hi).le⟩
    obtain ⟨i,h₁,h₂,hi⟩ := exchange_candidate (Z := Z) (u := u) (w := u-L*l)
      h hn hd hl hL hD hR hC (fun i => (Z : ℝ)-i) (by intro i; ring) hc hM hm hg' bm
    exact ⟨i,Z,h₁,h₂,hi,hz,.inr hZ⟩

end TetrominoDeposition.Ages.Diagram
