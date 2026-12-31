/-
Le Chen. T:sh-order, I10j, P:sh-bar-count V.3. Book, Chapters 16 and 20. All the payments
in a fixed script are independent of its launch times. Adapted from Shells.Interior, CertBox,
CertMany.
-/
module

public import TetrominoDeposition.Sh.UprightBandsProofPrices
public import TetrominoDeposition.Shells.Interior.CertMany

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior.BarBand

open Cell (AxisZ Tag)

open Diameter (Script Probe readHistory readSet readSet_meas readHistory_iff readHistory_valid
  read_site probe probe_read probe_isLayer probe_pair)
open Graphical (test_exists test_forall test_imp)

variable {X : AxisZ} {a b v d : ℝ} {J : Set ℤ} {p : History}

def scriptBand (a b : ℝ) (i : Script) := readHistory (before a) (after b) i

def crossingSet (v a b d : ℝ) (i : Script) : Set AxisZ :=
  {X | X ∈ readSet (before a) (after b) i ∧ (scriptBand a b i X).bandCost v ≤ d}

def boxSet (v a b d : ℝ) (J : Set ℤ) (i : Script) : Set AxisZ :=
  {X | X ∈ crossingSet v a b d i ∧ ∀ j : Probe,
    let c := probe (before a) (after b) j X
    c ∈ Icc (before a) (after b) → (scriptBand a b i X).site c ∈ J}

lemma crossingSet_meas (v a b d : ℝ) (i : Script) : MeasurableSet (crossingSet v a b d i) := by
  have hm : Measurable (fun X => (scriptBand a b i X).bandCost v) := by
    simp only [History.bandCost, Sh.Upright.cost, Sh.Upright.pay, Bar.historyReward,
      History.duration, scriptBand, readHistory, List.map_map, Function.comp_def,
      Diameter.readDecision, Bar.actionReward]
    exact measurable_const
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

open Graphical (test_const)

lemma many_crossing_reads (v a b d : ℝ) (J : Set ℤ) (k : ℕ) :
    ∃ A, Reads (ManyCrossings v a b d J k) A := by
  let S (X : AxisZ) (i : Fin k → Script) :=
    (∀ j, X ∈ boxSet v a b d J (i j)) ∧
    ∀ j l, j ≠ l → SiteTest (· ≠ ·) a (scriptBand a b (i j) X) (scriptBand a b (i l) X)
  have hm (i : Fin k → Script) : MeasurableSet {X | S X i} :=
    (test_forall fun j => boxSet_meas v a b d J (i j)).inter
      (test_forall fun j => test_forall fun l => test_imp (test_const (j ≠ l))
        (siteTest_meas measurable_id measurable_id (· ≠ ·) a b (i j) (i l)))
  refine ⟨{X | ∃ i, S X i},test_exists hm,fun X hX => ⟨?_,?_⟩⟩
  · rintro ⟨i,hb,hs⟩
    have hp (j : Fin k) := boxSet_sound hX (hb j)
    exact ⟨_,hp,fun j l hjl =>
      (siteTest_apart (hp j).1.1 (hp l).1.1).mp (hs j l hjl)⟩
  · rintro ⟨p,hp,ha⟩
    choose i hi he using fun j => (boxCrossing_iff hX).mp (hp j)
    refine ⟨i,hi,fun j l hjl => ?_⟩
    rw [he,he]
    exact (siteTest_apart (hp j).1.1 (hp l).1.1).mpr (ha hjl)

end TetrominoDeposition.Shells.Interior.BarBand
