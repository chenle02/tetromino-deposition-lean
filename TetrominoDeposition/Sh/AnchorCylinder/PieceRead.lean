/- Le Chen. Square V.3. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.AnchorCylinder.Exact
public import TetrominoDeposition.Sh.AnchorCylinder.Faces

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

namespace Observe
open Anchor.Probe Shells.Diameter LocalPrice

variable {Q : Box} {n : Counts} {σ w : ℝ} {k : ℕ} {i : Fin k} {J : Bool} {p q : History}

def middle (Q : Box) (k : ℕ) (i : Fin k) := edge Q k i + step Q k/2

lemma centered {c : Layer} :
    band Q.d (middle Q k i) (step Q k/2) c ↔
      IsLayer none c ∧ age Q.d c ∈ piece Q k i := by
  unfold band middle piece
  rw [abs_le,mem_Icc]
  exact and_congr_right fun _ => by constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

def testPiece (Q : Box) (n : Counts) (w : ℝ) (k : ℕ) (i : Fin k) (p q : History) :=
  Trace Q.d n (middle Q k i) (step Q k/2) p q (fun x y => |(x:ℝ)-y| ≤ w*Q.W) ∧
    ¬ Trace Q.d n (middle Q k i) (step Q k/2) p q (· ≠ ·)

lemma testPiece_iff (hr : 0 < Q.r) (ha : Active Q.d Q.r Q.b) (hk : 2400 < k)
    (hn : good n) (hp : path n (pre Q.d.T) (post 0) p)
    (hq : path n (pre Q.d.T) (post 0) q) :
    testPiece Q n w k i p q ↔ PiecePass Q w p q k i := by
  unfold testPiece PiecePass
  rw [trace_iff hn hp.1 hq.1,trace_iff hn hp.1 hq.1]
  simp only [centered, and_imp]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h
    by_contra he
    apply h
    intro c hc ht hsite
    obtain ⟨h₁,h₂,_⟩ := faces hr hk i
    have hi := on_piece.mpr ht
    have hspan : c ∈ Icc (pre Q.d.T) (post 0) :=
      ⟨(in_span hr ha h₁).1.trans hi.1,hi.2.trans (in_span hr ha h₂).2⟩
    exact he ⟨c,⟨on_path hp hc hspan,on_path hq hc hspan,hsite⟩,ht⟩
  · rintro ⟨c,⟨hc,_,he⟩,ht⟩ h
    exact h c hc.1 ht he

def pieceEvent (Q : Box) (σ w : ℝ) (k : ℕ) (u : Bool × Fin k) : Set Counts :=
  {n | Central Q k u.2 ∧ ∃ i j : Ticket Q u.1,
    Keep Q u.1 n (σ*Q.B) i ∧ Keep Q u.1 n (σ*Q.B) j ∧
      ¬ testPiece Q n w k u.2 (runAt Q.d i.2 n) (runAt Q.d j.2 n)}

lemma pieceEvent_meas (Q : Box) (σ w : ℝ) (k : ℕ) (u : Bool × Fin k) :
    MeasurableSet (pieceEvent Q σ w k u) := by
  have hf (i : Script) (L : ℝ) : MeasurableSet {n | Fits Q n i L} :=
    trace_meas _ _ _ i i (fun x _ => |(x:ℝ)-Q.b.2| ≤ L)
  have hp (i : Ticket Q u.1) : MeasurableSet {n | Possible Q u.1 n i} :=
    (((input_meas Q.d) (valid_meas i.2)).inter
      (test_const (i.2.1 = (listOf Q.d u.1).site i.1))).inter (hf i.2 _)
  have hk (i : Ticket Q u.1) : MeasurableSet {n | Keep Q u.1 n (σ*Q.B) i} :=
    (hp i).inter ((test_forall fun j => test_imp (hp j)
      (test_const (value (listOf Q.d u.1) j - value (listOf Q.d u.1) i ≤ σ*Q.B))).inter (hf i.2 _))
  have ht (i j : Script) : MeasurableSet {n | testPiece Q n w k u.2 (runAt Q.d i n)
      (runAt Q.d j n)} :=
    (trace_meas Q.d (middle Q k u.2) (step Q k/2) i j (fun x y => |(x:ℝ)-y| ≤ w*Q.W)).inter
      (trace_meas Q.d (middle Q k u.2) (step Q k/2) i j (· ≠ ·)).compl
  exact (test_const _).inter (test_exists fun i => test_exists fun j =>
    (hk i).inter ((hk j).inter (ht i.2 j.2).compl))

lemma pieceEvent_iff (hr : 0 < Q.r) (ha : Active Q.d Q.r Q.b) (hk : 2400 < k)
    (hn : good n) {u : Bool × Fin k} :
    n ∈ pieceEvent Q σ w k u ↔ PieceFail Q n σ w k u := by
  constructor
  · rintro ⟨hc,i,j,hi,hj,he⟩
    exact ⟨hc,_,_,keep_sound hn hi,keep_sound hn hj,mt (testPiece_iff hr ha hk hn
      (possible_sound hn hi.1).1 (possible_sound hn hj.1).1).mpr he⟩
  · rintro ⟨hc,p,q,hp,hq,he⟩
    obtain ⟨i,hi,rfl⟩ := keep_complete hn hp
    obtain ⟨j,hj,rfl⟩ := keep_complete hn hq
    exact ⟨hc,i,j,hi,hj,mt (testPiece_iff hr ha hk hn
      (possible_sound hn hi.1).1 (possible_sound hn hj.1).1).mp he⟩

end Observe

end TetrominoDeposition.Sh.AnchorCylinder
