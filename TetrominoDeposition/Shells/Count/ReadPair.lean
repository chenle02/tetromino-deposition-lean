/-
Le Chen. Read pairs of near-maximizing paths with an additional path test. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.Count.ReadVisit
public import TetrominoDeposition.Shells.Count.ReadMax

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped ENNReal NNReal Topology

namespace TetrominoDeposition.Shells.Count

open Cell (AxisZ Tag)
open Diameter (Script readHistory readSet readSet_meas readHistory_iff readHistory_valid)
open Graphical (test_exists test_forall test_const test_imp)

variable {Y : Type*} {b : AxisZ × Y → Rewards} {N t a : ℝ}
  {A : Script → Set AxisZ} {P : AxisZ → History → Prop} {w : AxisZ × Y}

def pairSet (N t a : ℝ) (b : AxisZ × Y → Rewards) (A : Script → Set AxisZ) :
    Set (AxisZ × Y) :=
  {w | ∃ i : Bool → Script, w.1 ∈ earlySet N t (i false) (i true) ∧
    ∀ j, w ∈ closeScore N a b j (i j) ∧ w.1 ∈ A (i j)}

lemma pairSet_meas [MeasurableSpace Y] (hb : MeasurableRewards b)
    (N t a : ℝ) (hA : ∀ i, MeasurableSet (A i)) :
    MeasurableSet (pairSet N t a b A) :=
  test_exists fun i => ((earlySet_meas N t (i false) (i true)).preimage measurable_fst).inter
    (test_forall fun j => (closeScore_meas hb N a j (i j)).inter
      ((hA (i j)).preimage measurable_fst))

lemma close_valid {j : Bool} {i : Script} (h : w ∈ closeScore N a b j i) :
    w.1 ∈ readSet (before 0) (after N) i := h.1.1

lemma pairSet_iff (hx : RegularAxis w.1)
    (hA : ∀ i, w.1 ∈ readSet (before 0) (after N) i →
      (w.1 ∈ A i ↔ P w.1 (fullPath N i w.1))) :
    w ∈ pairSet N t a b A ↔ ∃ p : Bool → History, Early t (p false) (p true) ∧
      ∀ j, Contender (whole N w.1) (price (b w) j) a (p j) ∧ P w.1 (p j) := by
  constructor
  · rintro ⟨i,he,hi⟩
    have h (j) := close_valid (hi j).1
    exact ⟨fun j => fullPath N (i j) w.1,(earlySet_iff hx (h false) (h true)).mp he,
      fun j => ⟨closeScore_contender hx (hi j).1,(hA _ (h j)).mp (hi j).2⟩⟩
  · rintro ⟨p,he,hp⟩
    have h (j) := contender_script (b := b) hx (hp j).1
    choose i hi hi' using h
    refine ⟨i,(earlySet_iff hx (close_valid (hi false)) (close_valid (hi true))).mpr ?_,
      fun j => ⟨hi j,(hA _ (close_valid (hi j))).mpr ?_⟩⟩
    · rwa [hi',hi']
    · rw [hi']
      exact (hp j).2

end TetrominoDeposition.Shells.Count
