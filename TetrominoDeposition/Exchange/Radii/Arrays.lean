/-
Le Chen. The window test and the signature of one system. A signature is the three
arrays, each on its window and up to one additive constant. Two systems that pass the test,
have the same launches in the region and the same signature have the same two weights (X06).
Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.MatchTarget
import TetrominoDeposition.Exchange.WindowsProof

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Exchange.Radii

open Shells

/-- An array on a window, up to one additive constant. -/
def arraySetoid : Setoid (Set ℤ × (ℤ → WithBot ℝ)) where
  r a b := a.1 = b.1 ∧ ∃ c : ℝ, ∀ i ∈ a.1, b.2 i = a.2 i + (c : WithBot ℝ)
  iseqv := by
    refine ⟨fun a => ⟨rfl, 0, fun i _ => by simp⟩, ?_, ?_⟩
    · rintro a b ⟨h, c, hc⟩
      refine ⟨h.symm, -c, fun i hi => ?_⟩
      rw [hc i (h ▸ hi), add_assoc, ← WithBot.coe_add, add_neg_cancel, WithBot.coe_zero, add_zero]
    · rintro a b d ⟨h, c, hc⟩ ⟨h', c', hc'⟩
      refine ⟨h.trans h', c + c', fun i hi => ?_⟩
      rw [hc' i (h ▸ hi), hc i hi, add_assoc, ← WithBot.coe_add]

abbrev Arrays := Quotient arraySetoid

/-- All entries on the window are present. -/
def Arrays.Full : Arrays → Prop :=
  Quotient.lift (fun a => ∀ i ∈ a.1, a.2 i ≠ ⊥) <| by
    rintro a b ⟨h, c, hc⟩
    refine propext ⟨fun H i hi => ?_, fun H i hi e => ?_⟩
    · rw [hc i (h ▸ hi)]
      exact WithBot.add_ne_bot.2 ⟨H i (h ▸ hi), WithBot.coe_ne_bot⟩
    · exact H i (h ▸ hi) (by rw [hc i hi, e, WithBot.bot_add])

/-- Entry arrays of the two classes, then the exit array. -/
abbrev Signature := (Bool → Arrays) × Arrays

def Signature.Complete (y : Signature) : Prop := (∀ J, (y.1 J).Full) ∧ y.2.Full

def signatureOf (V : WindowPair) (s : System) : Signature :=
  (fun J => Quotient.mk arraySetoid (V.first, s.arrival V.u J),
    Quotient.mk arraySetoid (V.second, s.exit V.w))

lemma signature_eq {V : WindowPair} {s t : System} : signatureOf V s = signatureOf V t ↔
    (∀ J : Bool, ∃ a : ℝ, ∀ i ∈ V.first, t.arrival V.u J i = s.arrival V.u J i + (a : WithBot ℝ)) ∧
      ∃ a : ℝ, ∀ i ∈ V.second, t.exit V.w i = s.exit V.w i + (a : WithBot ℝ) := by
  unfold signatureOf
  rw [Prod.mk.injEq, funext_iff]
  refine and_congr (forall_congr' fun J => ?_) ?_
  · exact Quotient.eq.trans ⟨And.right, fun h => ⟨rfl, h⟩⟩
  · exact Quotient.eq.trans ⟨And.right, fun h => ⟨rfl, h⟩⟩

lemma signature_complete {V : WindowPair} {s : System} : (signatureOf V s).Complete ↔
    (∀ J : Bool, ∀ i ∈ V.first, s.arrival V.u J i ≠ ⊥) ∧ ∀ i ∈ V.second, s.exit V.w i ≠ ⊥ :=
  Iff.rfl

/-- The window test. It holds the conditions of X06 on one system, so that the
equality of weights below is true at every point. -/
structure Works (V : WindowPair) (L : ℝ) (s : System) : Prop where
  good : s.Admissible
  room : V.u ≤ s.cut.1 ∧ V.w ≤ s.rest
  catches : V.Catches s L

/-- The same launches in the region between the windows. -/
def SameRegion (V : WindowPair) (s t : System) : Prop :=
  ∀ (a : ℝ) (i : ℤ) (e : Bool), -V.u ≤ a → a < V.w → (a,i) ∈ V.region →
    (Launch s.axis a (i,e) ↔ Launch t.axis a (i,e))

/-- X06 for the test and the signature. -/
theorem weights_eq {V : WindowPair} {L : ℝ} {s t : System} (hL : 0 < L) (hu : 0 < V.u)
    (hw : 0 < V.w) (hs : Works V L s) (ht : Works V L t) (hr : SameRegion V s t)
    (he : signatureOf V s = signatureOf V t) : s.capped L = t.capped L ∧ s.meeting = t.meeting := by
  obtain ⟨h1, h2⟩ := signature_eq.1 he
  obtain ⟨h3, h4⟩ := windowsSupply s t hs.good ht.good L V hL hu hs.room.1 ht.room.1 hw
    hs.room.2 ht.room.2 hs.catches ht.catches hr h1 h2
  exact ⟨h3.symm, h4.symm⟩

/-- The conclusion of X10 in these terms. -/
theorem agrees_signature {V : WindowPair} {L : ℝ} {s t : System} (h : Match.Agrees V L s t) :
    (signatureOf V s).Complete ∧ signatureOf V t = signatureOf V s := by
  refine ⟨signature_complete.2 ⟨fun J i hi => ?_, fun i hi => ?_⟩, (signature_eq.2 ⟨fun J => ?_, ?_⟩).symm⟩
  · obtain ⟨a, ha⟩ := h.entry J
    exact (ha i hi).1
  · obtain ⟨a, ha⟩ := h.exit
    exact (ha i hi).1
  · obtain ⟨a, ha⟩ := h.entry J
    exact ⟨a, fun i hi => (ha i hi).2⟩
  · obtain ⟨a, ha⟩ := h.exit
    exact ⟨a, fun i hi => (ha i hi).2⟩

end TetrominoDeposition.Exchange.Radii
