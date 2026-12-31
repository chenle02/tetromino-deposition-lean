/-
Le Chen. The action on cropped records and its orbit. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Variables.Exchange

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables

open Cell (RecordZ Tag Copies)
open scoped Classical

/-- Which input copy supplies a given output colour and site? -/
def source (P : ℕ → Prop) (L : List ℕ) (b : Bool) : Bool :=
  L.foldr (fun l s => if P l then !s else s) b

lemma source_neg (P : ℕ → Prop) (L : List ℕ) :
    source P L false = !(source P L true) := by
  induction L with
  | nil => rfl
  | cons l L ih =>
    change (if P l then !(source P L false) else source P L false) =
      !(if P l then !(source P L true) else source P L true)
    rw [ih]
    split <;> rfl

variable (B : ℝ → ℝ) (D : ℝ) (I : Band) (L : List ℕ)

lemma selected (z : Copies) (b : Bool) (p : Tag) :
    side b (readBand I (assign B D L z)) p =
      side (source (covers B D I p) L b) (readBand I z) p := by
  induction L generalizing z with
  | nil => rfl
  | cons l L ih =>
    rw [assign_cons, ih, crop_exchange]
    rfl

def act (x : RecordZ × RecordZ) : RecordZ × RecordZ :=
  (fun p => side (source (covers B D I p) L true) x p,
   fun p => side (source (covers B D I p) L false) x p)

lemma act_meas : Measurable (act B D I L) :=
  (Measurable.of_eval fun p => (side_meas (source (covers B D I p) L true)).eval).prodMk
    (Measurable.of_eval fun p => (side_meas (source (covers B D I p) L false)).eval)

lemma act_eq (z : Copies) :
    act B D I L (readBand I z) = readBand I (assign B D L z) :=
  Prod.ext (funext fun p => (selected B D I L z true p).symm)
    (funext fun p => (selected B D I L z false p).symm)

/-- Saturation lets us test a deterministic list of representatives
while preserving pointwise invariance on arbitrary integer arrays. -/
def orbit (E : Set (RecordZ × RecordZ)) : Set (RecordZ × RecordZ) :=
  {x | ∃ L, act B D I L x ∈ E}

lemma orbit_meas {E : Set (RecordZ × RecordZ)} (h : MeasurableSet E) :
    MeasurableSet (orbit B D I E) := by
  unfold orbit
  rw [ofPred_exists]
  exact MeasurableSet.iUnion fun L => h.preimage (act_meas B D I L)

lemma orbit_read (E : Set (RecordZ × RecordZ)) (z : Copies) :
    readBand I z ∈ orbit B D I E ↔ ∃ L, readBand I (assign B D L z) ∈ E := by
  change (∃ L, act B D I L (readBand I z) ∈ E) ↔ _
  simp only [act_eq]

lemma orbit_exchange (E : Set (RecordZ × RecordZ)) (l : ℕ) (z : Copies) :
    readBand I (Cell.exchangeAt (cylinder B D l) z) ∈ orbit B D I E ↔
      readBand I z ∈ orbit B D I E := by
  rw [orbit_read, orbit_read]
  constructor
  · rintro ⟨R,h⟩
    exact ⟨l::R,h⟩
  · rintro ⟨R,h⟩
    exact ⟨l::R, by rw [assign_cons, Cell.exchange_twice]; exact h⟩

end TetrominoDeposition.Shells.Variables
