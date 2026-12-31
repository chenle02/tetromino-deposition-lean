/- Le Chen. Square V.3. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.AnchorCylinder.Pieces
public import TetrominoDeposition.Sh.Anchor.Base

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Function
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.AnchorCylinder
open Graphical Shells Anchor Exchange Cuts Refill AnchorTestCount
open Shells.Variables (Scales)
universe u

variable {Q : Box} {n m : Counts} {p : History} {J : Bool} {h v σ w : ℝ}

/-- Two fillings may differ arbitrarily outside the spatial walls
during the time strip, provided both are good. -/
def Agrees (Q : Box) (n m : Counts) :=
  ∀ (i : ℤ) (t : Time), (|(Q.d.T:ℝ) - (t:Time) - Q.b.1| ≤ 6*Q.r → |(i:ℝ)-Q.b.2| ≤ Q.D*Q.W) →
    (ring n i t ↔ ring m i t)

lemma Agrees.symm (he : Agrees Q n m) : Agrees Q m n :=
  fun i t h => (he i t h).symm

lemma Agrees.scored (he : Agrees Q n m) (hn : good n) (hm : good m)
    (hs : Scored Q n J p v) : Scored Q m J p v := by
  refine ⟨transfer hn.1 hm.1 ?_ hs.1 ?_,hs.2⟩
  · exact ⟨.inl rfl,.inr (.inl rfl), (pre_le_post _).trans (post_zero _),le_rfl⟩
  intro t _ _
  apply he
  intro ht
  apply hs.2.2 (pre t)
  refine ⟨.inl rfl,?_⟩
  change |-(t:ℝ) + Q.d.T - Q.b.1| ≤ _
  rwa [add_comm,← sub_eq_add_neg]

lemma Agrees.retained (he : Agrees Q n m) (hn : good n) (hm : good m)
    (hp : Retained Q n J h p) : Retained Q m J h p := by
  obtain ⟨⟨a,ha,hh⟩,hc⟩ := hp
  exact ⟨⟨a,he.scored hn hm ha,fun q b hq => hh q b (he.symm.scored hm hn hq)⟩,hc⟩

lemma Agrees.piece {k : ℕ} {x : Bool × Fin k} (he : Agrees Q n m) (hn : good n)
    (hm : good m) (hf : PieceFail Q n σ w k x) : PieceFail Q m σ w k x := by
  obtain ⟨hc,p,q,hp,hq,hb⟩ := hf
  exact ⟨hc,p,q,he.retained hn hm hp,he.retained hn hm hq,hb⟩

end TetrominoDeposition.Sh.AnchorCylinder
