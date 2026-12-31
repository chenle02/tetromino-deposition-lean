/- Le Chen. V.3. Read the two paths with all possible distances tested jointly. Book,
Chapters 16 and 20. Adapted from Shells.Interior for the square decision reward. -/
module

public import TetrominoDeposition.Sh.PanelBands.Box
public import TetrominoDeposition.Shells.Interior.CertSpace

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Sh.SquareClose
open Shells Shells.Interior
open Cell (AxisZ Tag)
open Shells.Diameter (panel slab)
open Shells.Variables (Scales)

def SpacedPair (v a b r d w : ℝ) (X Y : AxisZ) (p q : History) : Prop :=
  PanelBands.Crossing v a b d X p ∧ p.start ∈ siteWindow 0 r ∧
  PanelBands.Crossing v a b d Y q ∧ q.start ∈ siteWindow 0 r ∧ p.Close q none w

/-- On a single slab. The two-copy comparison retains the
joint distance restriction at every layer in either record. -/
def ComparePairs (μ : Measure AxisZ) (v : ℝ) : Prop :=
  ∀ a b : ℝ, a < b → ∀ r d w : ℝ, 0 ≤ r → 0 ≤ w →
    ∃ A B, Reads (fun X => ∃ p q, SpacedPair v a b r d w X X p q ∧ p.Apart q none) A ∧
      ReadsPair (fun X => ∃ p q, SpacedPair v a b r d w X.1 X.2 p q) B ∧
      μ A ≤ (μ.prod μ) B

open Diameter (Script readHistory_iff)
open Graphical (test_exists)

variable {v a b d r w : ℝ} {X Y : AxisZ} {p q : History}

def startSet (v a b r d : ℝ) (i : Script) : Set AxisZ :=
  {X | X ∈ PanelBands.crossingSet v a b d i ∧ (scriptBand a b i X).start ∈ siteWindow 0 r}

lemma startSet_meas (v a b r d : ℝ) (i : Script) : MeasurableSet (startSet v a b r d i) :=
  (PanelBands.crossingSet_meas v a b d i).inter (MeasurableSet.const (i.1 ∈ siteWindow 0 r))

lemma start_iff (hX : RegularAxis X) :
    PanelBands.Crossing v a b d X p ∧ p.start ∈ siteWindow 0 r ↔
      ∃ i, X ∈ startSet v a b r d i ∧ scriptBand a b i X = p := by
  constructor
  · rintro ⟨⟨hp,hd⟩,hs⟩
    obtain ⟨i,hi,rfl⟩ := (readHistory_iff hX).mp hp
    exact ⟨i,⟨⟨hi,hd⟩,hs⟩,rfl⟩
  · rintro ⟨i,hi,rfl⟩
    exact ⟨PanelBands.crossingSet_sound hX hi.1,hi.2⟩

def testStart (v a b r d w : ℝ) (i j : Script) (X Y : AxisZ) : Prop :=
  X ∈ startSet v a b r d i ∧ Y ∈ startSet v a b r d j ∧
    SiteTest (fun x y => |(x:ℝ) - y| ≤ w) a (scriptBand a b i X) (scriptBand a b j Y)

lemma testStart_meas {Ω : Type} [MeasurableSpace Ω] {f g : Ω → AxisZ}
    (hf : Measurable f) (hg : Measurable g) (v a b r d w : ℝ) (i j : Script) :
    MeasurableSet {z | testStart v a b r d w i j (f z) (g z)} :=
  ((startSet_meas v a b r d i).preimage hf).inter
    (((startSet_meas v a b r d j).preimage hg).inter
      (siteTest_meas hf hg (fun x y => |(x:ℝ) - y| ≤ w) a b i j))

lemma testStart_iff (hX : RegularAxis X) (hY : RegularAxis Y) :
    SpacedPair v a b r d w X Y p q ↔ ∃ i j, testStart v a b r d w i j X Y ∧
      scriptBand a b i X = p ∧ scriptBand a b j Y = q := by
  constructor
  · rintro ⟨hp,hs,hq,hr,hc⟩
    obtain ⟨i,hi,rfl⟩ := (start_iff hX).mp ⟨hp,hs⟩
    obtain ⟨j,hj,rfl⟩ := (start_iff hY).mp ⟨hq,hr⟩
    exact ⟨i,j,⟨hi,hj,(siteTest_iff hp.1 hq.1 _).mpr hc⟩,rfl,rfl⟩
  · rintro ⟨i,j,⟨hi,hj,hc⟩,rfl,rfl⟩
    have hp := PanelBands.crossingSet_sound hX hi.1
    have hq := PanelBands.crossingSet_sound hY hj.1
    exact ⟨hp,hi.2,hq,hj.2,(siteTest_iff hp.1 hq.1 _).mp hc⟩

lemma independent_reads (v a b r d w : ℝ) :
    ∃ B, ReadsPair (fun X => ∃ p q, SpacedPair v a b r d w X.1 X.2 p q) B := by
  refine ⟨{z | ∃ i j, testStart v a b r d w i j z.1 z.2},
    test_exists (fun i => test_exists (testStart_meas measurable_fst measurable_snd v a b r d w i)),
    fun z hX hY => ⟨?_,?_⟩⟩
  · rintro ⟨i,j,hij⟩
    exact ⟨_,_,(testStart_iff hX hY).mpr ⟨i,j,hij,rfl,rfl⟩⟩
  · rintro ⟨p,q,h⟩
    obtain ⟨i,j,hij,_,_⟩ := (testStart_iff hX hY).mp h
    exact ⟨i,j,hij⟩

lemma disjoint_reads (v a b r d w : ℝ) :
    ∃ A, Reads (fun X => ∃ p q, SpacedPair v a b r d w X X p q ∧ p.Apart q none) A := by
  refine ⟨{X | ∃ i j, testStart v a b r d w i j X X ∧
    SiteTest (· ≠ ·) a (scriptBand a b i X) (scriptBand a b j X)},
    test_exists (fun i => test_exists (fun j =>
      (testStart_meas measurable_id measurable_id v a b r d w i j).inter
        (siteTest_meas measurable_id measurable_id (· ≠ ·) a b i j))),fun X hX => ⟨?_,?_⟩⟩
  · rintro ⟨i,j,hij,ha⟩
    have h := (testStart_iff hX hX).mpr ⟨i,j,hij,rfl,rfl⟩
    exact ⟨_,_,h,(siteTest_apart h.1.1 h.2.2.1.1).mp ha⟩
  · rintro ⟨p,q,h,ha⟩
    obtain ⟨i,j,hij,rfl,rfl⟩ := (testStart_iff hX hX).mp h
    exact ⟨i,j,hij,(siteTest_apart h.1.1 h.2.2.1.1).mpr ha⟩

end TetrominoDeposition.Sh.SquareClose
