/-
Le Chen. Exact readers for individual crossings in a box. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.Transfers
public import TetrominoDeposition.Shells.Diameter.SeeWide

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ Tag)

open Diameter (Script Probe readHistory readSet readSet_meas readHistory_iff readHistory_valid
  read_site probe probe_read probe_isLayer probe_pair read_reward)
open Graphical (test_exists test_forall test_imp)

variable {X : AxisZ} {a b v d : ℝ} {J : Set ℤ} {p : History}

def scriptBand (a b : ℝ) (i : Script) := readHistory (before a) (after b) i

def crossingSet (v a b d : ℝ) (i : Script) : Set AxisZ :=
  {X | X ∈ readSet (before a) (after b) i ∧ (scriptBand a b i X).cost v ≤ d}

def boxSet (v a b d : ℝ) (J : Set ℤ) (i : Script) : Set AxisZ :=
  {X | X ∈ crossingSet v a b d i ∧ ∀ j : Probe,
    let c := probe (before a) (after b) j X
    c ∈ Icc (before a) (after b) → (scriptBand a b i X).site c ∈ J}

lemma crossingSet_meas (v a b d : ℝ) (i : Script) : MeasurableSet (crossingSet v a b d i) := by
  have hr := (measurable_of_countable (fun r : ℤ => (r:ℝ))).comp
    (read_reward (before a) (after b) i)
  have hm : Measurable (fun X => (scriptBand a b i X).cost v) :=
    (measurable_const (a := v * (b-a))).sub hr
  exact (readSet_meas _ _ _).inter (measurableSet_le hm measurable_const)

lemma boxSet_meas (v a b d : ℝ) (J : Set ℤ) (i : Script) :
    MeasurableSet (boxSet v a b d J i) := by
  refine (crossingSet_meas _ _ _ _ _).inter (test_forall fun j => ?_)
  have hc := probe_read (before a) (after b) j
  exact test_imp (hc.inside _ _) ((Set.to_countable J).measurableSet.preimage
    (read_site _ _ i hc))

lemma crossingSet_sound (hX : RegularAxis X) {i : Script} (hi : X ∈ crossingSet v a b d i) :
    Crossing v a b d X (scriptBand a b i X) :=
  ⟨readHistory_valid hX hi.1,hi.2⟩

lemma boxSet_sound (hX : RegularAxis X) {i : Script} (hi : X ∈ boxSet v a b d J i) :
    BoxCrossing v a b d J X (scriptBand a b i X) := by
  have hh := crossingSet_sound hX hi.1
  refine ⟨hh,fun c hc => ?_⟩
  obtain ⟨j,_,hl,hr,hs,_⟩ := probe_pair hX hh.1.1 hh.1.1
    (a := before a) (.inl rfl) hc.2.1 (after b)
  exact hs ▸ hi.2 j ⟨hl,hr.trans hc.2.2⟩

lemma boxCrossing_iff (hX : RegularAxis X) :
    BoxCrossing v a b d J X p ↔
      ∃ i, X ∈ boxSet v a b d J i ∧ scriptBand a b i X = p := by
  constructor
  · rintro ⟨⟨hp,hd⟩,hc⟩
    obtain ⟨i,hi,rfl⟩ := (readHistory_iff hX).mp hp
    exact ⟨i,⟨⟨hi,hd⟩,fun j hj => hc _
      ⟨probe_isLayer (.inl rfl) (.inr (.inl rfl)) j X,hj⟩⟩,rfl⟩
  · rintro ⟨i,hi,rfl⟩
    exact boxSet_sound hX hi

lemma box_crossing_reads (v a b d : ℝ) (J : Set ℤ) :
    ∃ B, Reads (fun X => ∃ p, BoxCrossing v a b d J X p) B := by
  refine ⟨{X | ∃ i, X ∈ boxSet v a b d J i},test_exists (boxSet_meas v a b d J),fun X hX => ?_⟩
  exact ⟨fun ⟨_,hi⟩ => ⟨_,boxSet_sound hX hi⟩,fun ⟨_,hp⟩ =>
    let ⟨i,hi,_⟩ := (boxCrossing_iff hX).mp hp
    ⟨i,hi⟩⟩

end TetrominoDeposition.Shells.Interior
