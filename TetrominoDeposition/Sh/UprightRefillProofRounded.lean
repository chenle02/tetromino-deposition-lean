/-
Le Chen. T:sh-order, I13 R2. L:sh-i13. Regular radii. Adapted from Sh.Refill.Rounded
(SQ2). Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightRefillProofCondition

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function
open scoped NNReal ENNReal Classical Topology

namespace TetrominoDeposition.Sh.Upright.Refill
open Graphical Shells Anchor Exchange Cuts
open Shells.Variables (Scales radius)
universe u v

variable {S : Scales} {D r : ℝ} {o o' : Cut} {d : Data}

lemma same_box (ho : origin o = origin o') :
    boxAt d S D o r = boxAt d S D o' r := by
  obtain ⟨ha,hb⟩ := Prod.mk.inj ho
  unfold boxAt centre
  rw [ha,hb]

lemma Box.durations {Q : Box} {a : Layer} {x : ℤ} {e : ℝ} (h : Q.point e a x) :
    time a - time Q.left ∈ Icc (9*Q.r) (21*Q.r) ∧
    time Q.right - time a ∈ Icc (3*Q.r) (15*Q.r) := by
  have ht := abs_le.mp h.2.1
  unfold age at ht
  change time a - (Q.b.1-15*Q.r-Q.d.H) ∈ _ ∧ (Q.b.1+9*Q.r-Q.d.H)-time a ∈ _
  constructor <;> constructor <;> linarith

lemma Box.marks {Q : Box} {o : Cut} {m : Counts} {v D₀ C δ ε : ℝ}
    {p : Bool → History} (h : Q.Original o m v D₀ C δ ε p) (hr : 0 < Q.r) (J : Bool) :
    |((p J).site Q.left:ℝ)-Q.b.2| ≤ (C+1)*Q.W ∧
    |((p J).site Q.right:ℝ)-Q.b.2| ≤ (C+1)*Q.W := by
  have ht := abs_le.mp h.1
  have edge (a : Layer) (ha : IsLayer none a) (hb : |age Q.d a-o.1| ≤ 55*Q.r) :
      |((p J).site a:ℝ)-Q.b.2| ≤ (C+1)*Q.W := by
    have hi := (h.2.2.2.2.1 J).1 a ⟨ha,hb⟩
    linarith [abs_sub_le ((p J).site a:ℝ) o.2 (Q.b.2:ℝ),h.2.1]
  constructor
  · refine edge _ (.inl rfl) ?_
    change |Q.b.1-15*Q.r-Q.d.H+Q.d.H-o.1| ≤ _
    rw [abs_le];constructor <;> linarith
  · refine edge _ (.inr (.inl rfl)) ?_
    change |Q.b.1+9*Q.r-Q.d.H+Q.d.H-o.1| ≤ _
    rw [abs_le];constructor <;> linarith

end TetrominoDeposition.Sh.Upright.Refill
