/-
Le Chen. T:sh-order, I10j, P:sh-bar-count V.3. Book, Chapters 16 and 20. Keep the joint
all-layer distance test in the independent records. Adapted from Shells, Crossings,
Interior.CertDef, CertSpace.
-/
module

public import TetrominoDeposition.Sh.UprightInteriorProofModel

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior.BarIn

open Cell (AxisZ Tag)
open Variables (Scales Shape)
open Diameter

def Spaced (v a b r d w : ℝ) (X Y : AxisZ) (p q : History) : Prop :=
  Crossing v a b d X p ∧ p.start ∈ siteWindow 0 r ∧
  Crossing v a b d Y q ∧ q.start ∈ siteWindow 0 r ∧ p.Close q none w

/-- S4 intermediate obligation. The two-copy comparison retains the
joint distance restriction at every layer in either record. -/
def SpacingTransfer (μ : Measure AxisZ) (v : ℝ) : Prop :=
  ∀ a b : ℝ, a < b → ∀ r d w : ℝ, 0 ≤ r → 0 ≤ w →
    ∃ A B, Reads (fun X => ∃ p q, Spaced v a b r d w X X p q ∧ p.Apart q none) A ∧
      ReadsPair (fun X => ∃ p q, Spaced v a b r d w X.1 X.2 p q) B ∧
      μ A ≤ (μ.prod μ) B

def pairCert (v a b r d w : ℝ) (n : ℕ) (J : Finset ℤ) : Set (Fin 2 → BandCert n J) :=
  {c | Cell.Separate c ∧ ∀ X Y, RegularAxis X → RegularAxis Y →
    GridExact a b n J X → GridExact a b n J Y →
    Cell.Accepts true (c 0) (grid a b n J X) → Cell.Accepts true (c 1) (grid a b n J Y) →
    ∃ p q, Spaced v a b r d w X Y p q}

open Graphical (test_exists)

variable {v a b d r w : ℝ} {X Y : AxisZ} {p q : History}

def spanSet (v a b r d : ℝ) (i : Script) : Set AxisZ :=
  {X | X ∈ BarBand.crossingSet v a b d i ∧ (scriptBand a b i X).start ∈ siteWindow 0 r}

lemma spanSet_meas (v a b r d : ℝ) (i : Script) : MeasurableSet (spanSet v a b r d i) :=
  (BarBand.crossingSet_meas v a b d i).inter (MeasurableSet.const (i.1 ∈ siteWindow 0 r))

lemma span_iff (hX : RegularAxis X) :
    Crossing v a b d X p ∧ p.start ∈ siteWindow 0 r ↔
      ∃ i, X ∈ spanSet v a b r d i ∧ scriptBand a b i X = p := by
  constructor
  · rintro ⟨⟨hp,hd⟩,hs⟩
    obtain ⟨i,hi,rfl⟩ := (readHistory_iff hX).mp hp
    exact ⟨i,⟨⟨hi,hd⟩,hs⟩,rfl⟩
  · rintro ⟨i,hi,rfl⟩
    exact ⟨BarBand.crossingSet_sound hX hi.1,hi.2⟩

def readsSpan (v a b r d w : ℝ) (i j : Script) (X Y : AxisZ) : Prop :=
  X ∈ spanSet v a b r d i ∧ Y ∈ spanSet v a b r d j ∧
    SiteTest (fun x y => |(x:ℝ) - y| ≤ w) a (scriptBand a b i X) (scriptBand a b j Y)

lemma readsSpan_meas {Ω : Type} [MeasurableSpace Ω] {f g : Ω → AxisZ}
    (hf : Measurable f) (hg : Measurable g) (v a b r d w : ℝ) (i j : Script) :
    MeasurableSet {z | readsSpan v a b r d w i j (f z) (g z)} :=
  ((spanSet_meas v a b r d i).preimage hf).inter
    (((spanSet_meas v a b r d j).preimage hg).inter
      (siteTest_meas hf hg (fun x y => |(x:ℝ) - y| ≤ w) a b i j))

lemma readsSpan_iff (hX : RegularAxis X) (hY : RegularAxis Y) :
    Spaced v a b r d w X Y p q ↔ ∃ i j, readsSpan v a b r d w i j X Y ∧
      scriptBand a b i X = p ∧ scriptBand a b j Y = q := by
  constructor
  · rintro ⟨hp,hs,hq,hr,hc⟩
    obtain ⟨i,hi,rfl⟩ := (span_iff hX).mp ⟨hp,hs⟩
    obtain ⟨j,hj,rfl⟩ := (span_iff hY).mp ⟨hq,hr⟩
    exact ⟨i,j,⟨hi,hj,(siteTest_iff hp.1 hq.1 _).mpr hc⟩,rfl,rfl⟩
  · rintro ⟨i,j,⟨hi,hj,hc⟩,rfl,rfl⟩
    have hp := BarBand.crossingSet_sound hX hi.1
    have hq := BarBand.crossingSet_sound hY hj.1
    exact ⟨hp,hi.2,hq,hj.2,(siteTest_iff hp.1 hq.1 _).mp hc⟩

lemma spaced_reads (v a b r d w : ℝ) :
    ∃ B, ReadsPair (fun X => ∃ p q, Spaced v a b r d w X.1 X.2 p q) B := by
  refine ⟨{z | ∃ i j, readsSpan v a b r d w i j z.1 z.2},
    test_exists (fun i => test_exists (readsSpan_meas measurable_fst measurable_snd v a b r d w i)),
    fun z hX hY => ⟨?_,?_⟩⟩
  · rintro ⟨i,j,hij⟩
    exact ⟨_,_,(readsSpan_iff hX hY).mpr ⟨i,j,hij,rfl,rfl⟩⟩
  · rintro ⟨p,q,h⟩
    obtain ⟨i,j,hij,_,_⟩ := (readsSpan_iff hX hY).mp h
    exact ⟨i,j,hij⟩

lemma apart_spaced_reads (v a b r d w : ℝ) :
    ∃ A, Reads (fun X => ∃ p q, Spaced v a b r d w X X p q ∧ p.Apart q none) A := by
  refine ⟨{X | ∃ i j, readsSpan v a b r d w i j X X ∧
    SiteTest (· ≠ ·) a (scriptBand a b i X) (scriptBand a b j X)},
    test_exists (fun i => test_exists (fun j =>
      (readsSpan_meas measurable_id measurable_id v a b r d w i j).inter
        (siteTest_meas measurable_id measurable_id (· ≠ ·) a b i j))),fun X hX => ⟨?_,?_⟩⟩
  · rintro ⟨i,j,hij,ha⟩
    have h := (readsSpan_iff hX hX).mpr ⟨i,j,hij,rfl,rfl⟩
    exact ⟨_,_,h,(siteTest_apart h.1.1 h.2.2.1.1).mp ha⟩
  · rintro ⟨p,q,h,ha⟩
    obtain ⟨i,j,hij,rfl,rfl⟩ := (readsSpan_iff hX hX).mp h
    exact ⟨i,j,hij,(siteTest_apart h.1.1 h.2.2.1.1).mpr ha⟩

end TetrominoDeposition.Shells.Interior.BarIn
