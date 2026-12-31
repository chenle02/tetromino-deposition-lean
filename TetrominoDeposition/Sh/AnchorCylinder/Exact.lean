/- Le Chen. Square V.3. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.AnchorCylinder.Read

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

open Shells.Diameter
open scoped Topology

namespace Observe
variable {Q : Box} {n : Counts} {p q : History} {w : ℝ}

open Anchor.Probe
variable {J : Bool} {i : Ticket Q J} {h σ : ℝ}

lemma fits_iff (hn : good n) {j : Script} {L : ℝ}
    (hp : path n (pre Q.d.T) (post 0) (runAt Q.d j n)) :
    Fits Q n j L ↔ confined Q.d (runAt Q.d j n) Q.b.1 (6*Q.r) Q.b.2 L :=
  trace_iff (G := fun x _ => |(x:ℝ)-Q.b.2| ≤ L) hn hp.1 hp.1

lemma possible_sound (hn : good n) (hi : Possible Q J n i) :
    Scored Q n J (runAt Q.d i.2 n) (value (listOf Q.d J) i) := by
  have hs := sound (z := input Q.d n) hn hi.1
  exact ⟨hs.1,hs.2,(fits_iff hn hs.1).mp hi.2⟩

lemma possible_complete (hn : good n) {a : ℝ} (hp : Scored Q n J p a) :
    ∃ i : Ticket Q J, Possible Q J n i ∧ runAt Q.d i.2 n = p ∧ value (listOf Q.d J) i = a := by
  obtain ⟨i,hi,he,hv⟩ := complete (z := input Q.d n) hn hp.1 hp.2.1
  change runAt Q.d i.2 n = p at he
  subst p
  exact ⟨i,⟨hi,(fits_iff hn hp.1).mpr hp.2.2⟩,rfl,hv⟩

lemma keep_sound (hn : good n) (hi : Keep Q J n h i) :
    Retained Q n J h (runAt Q.d i.2 n) := by
  have hs := possible_sound hn hi.1
  refine ⟨⟨_,hs,?_⟩,(fits_iff hn hs.1).mp hi.2.2⟩
  intro q b hq
  obtain ⟨j,hj,_,rfl⟩ := possible_complete hn hq
  exact hi.2.1 _ hj

lemma keep_complete (hn : good n) (hp : Retained Q n J h p) :
    ∃ i : Ticket Q J, Keep Q J n h i ∧ runAt Q.d i.2 n = p := by
  obtain ⟨⟨a,hs,hb⟩,hc⟩ := hp
  obtain ⟨i,hi,rfl,rfl⟩ := possible_complete hn hs
  exact ⟨i,⟨hi,fun j hj => hb _ _ (possible_sound hn hj),(fits_iff hn hs.1).mpr hc⟩,rfl⟩

theorem event_iff (hr : 0 < Q.r) (ha : Active Q.d Q.r Q.b) (hn : good n) :
    n ∈ event Q σ w ↔ Fail Q n σ w := by
  constructor
  · rintro ⟨J,i,j,hi,hj,he⟩
    exact ⟨J,_,_,keep_sound hn hi,keep_sound hn hj,mt (check_iff hr ha hn
      (possible_sound hn hi.1).1 (possible_sound hn hj.1).1).mpr he⟩
  · rintro ⟨J,p,q,hp,hq,he⟩
    obtain ⟨i,hi,rfl⟩ := keep_complete hn hp
    obtain ⟨j,hj,rfl⟩ := keep_complete hn hq
    exact ⟨J,i,j,hi,hj,mt (check_iff hr ha hn
      (possible_sound hn hi.1).1 (possible_sound hn hj.1).1).mp he⟩

end Observe

end TetrominoDeposition.Sh.AnchorCylinder
