/-
Le Chen. One local reader for returns on every dyadic window. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalLocal.Inward
public import TetrominoDeposition.Ring.ConditionalBox.ReaderWindow
public import TetrominoDeposition.Ring.ConfinedLaw.Connections
public import TetrominoDeposition.Ring.ConfinedLaw.LocalLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Returns

open Graphical Confined Box Lift

/-- Observe all ordered pairs of grid points inside (s,t] using only
the marked increments in J over this window. -/
def reader (s t : Time) (x : ℤ) (J : Set ℤ) (v E : ℝ) : Set Data :=
  {D | tests s t fun a b =>
    clipData J a b D ∈ connections {x} J (v * ((b:ℝ) - a) - E) a b}

lemma reader_meas (s t : Time) (x : ℤ) (J : Set ℤ) (v E : ℝ) :
    MeasurableSet (reader s t x J v E) := by
  unfold reader tests
  exact test_forall fun k => test_forall fun i => test_forall fun j =>
    test_imp (test_const _) (test_imp (test_const _)
      (clipData_meas J (grid s t k i) (grid s t k j)
        (connections_meas {x} J _ (grid s t k i) (grid s t k j))))

variable {s t : Time} {x : ℤ} {J : Set ℤ} {v E : ℝ}

lemma read_iff {D : Data} {f : Time → Time → Prop} (hst : s ≤ t)
    (h : ∀ a b, s ≤ a → a ≤ b → b ≤ t →
      (clipData J a b D ∈ connections {x} J (v * ((b:ℝ) - a) - E) a b ↔ f a b)) :
    D ∈ reader s t x J v E ↔ tests s t f := by
  constructor
  · intro hd k i j hij hj
    exact (h _ _ le_self_add (grid_mono s t k hij) (grid_end hst hj)).mp (hd k i j hij hj)
  · intro hd k i j hij hj
    exact (h _ _ le_self_add (grid_mono s t k hij) (grid_end hst hj)).mpr (hd k i j hij hj)

lemma read_line (hst : s ≤ t) (x : ℤ) (J : Set ℤ) (v E : ℝ)
    (n : Counts) (m : Cell.Bits) (hn : regular n) :
    localData J s t id n m ∈ reader s t x J v E ↔
      tests s t (fun a b => joins {x} J (v * ((b:ℝ) - a) - E)
        (traceLine n m a (Ioc a b))) := by
  apply read_iff hst
  intro a b hs _ ht
  rw [clipData_local hs ht]
  exact connections_iff _ _ _ _ _ _ _ hn

lemma clip_rep {L : ℕ} [NeZero L] {p q : ℤ}
    (hinj : InjOn (fun z : ℤ => (z : ZMod L)) (Icc p q))
    {a b : Time} (hs : s ≤ a) (ht : b ≤ t) (n : Counts) (m : Cell.Bits) :
    clipData (Icc p q) a b (localData (Icc p q) s t (rep L) n m) =
      localData (Icc p q) a b (rep L) n m := by
  obtain ⟨σ,he⟩ := rep_permutation hinj
  rw [localData_relabel he,localData_relabel he,clipData_local hs ht]

lemma read_pair {L : ℕ} [NeZero L] {p q : ℤ} (hL : 3 ≤ L)
    (hinj : InjOn (fun z : ℤ => (z : ZMod L)) (Icc p q))
    {a b : Time} (hs : s ≤ a) (hab : a ≤ b) (ht : b ≤ t)
    (n : Counts) (m : Cell.Bits) (hn : regular n) (x : ℤ) (h : ℝ) :
    let J := Icc p q
    let w := (word L n m b).drop (word L n m a).length
    let ok := clipData J a b (localData J s t (rep L) n m) ∈ connections {x} J h a b
    (ok ↔ joins {x} J h (traceRing w)) ∧ (ok ↔ joins {x} J h (traceRing (doubled w))) := by
  have eq : (word L n m a).length = total (sites L n) a := by simp [word]
  dsimp only
  rw [clip_rep hinj hs ht,eq]
  exact transfer_event hab hL hinj (connections_iff {x} _ h a b) n m hn

end TetrominoDeposition.Ring.Returns
