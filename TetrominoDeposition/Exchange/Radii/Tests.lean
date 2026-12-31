/-
Le Chen. The window test and the signature at a pair of clocks. Both are taken on the
measurable set of ready points, where the system of the copy is admissible; elsewhere the test
fails and there is no signature. So every test below is measurable at all points. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.Radii.Windows
public import TetrominoDeposition.Exchange.Radii.Coded
public import TetrominoDeposition.Exchange.Radii.Catch
public import TetrominoDeposition.Exchange.Radii.Output
import TetrominoDeposition.Exchange.OperationsMeas
import Mathlib.Topology.Order.DenselyOrdered

@[expose] public section
noncomputable section

open MeasureTheory Function Set
open scoped NNReal

namespace TetrominoDeposition.Exchange.Radii

open Shells Shells.Fresh
open Cell (AxisZ RecordZ Horizon)
open Graphical (Counts)

/-- The clocks of a good set, for the horizon A. -/
structure Fine (N : Clock → Counts) (B : Clock → Cell.Bits) (A : ℝ) (good : Set Clock) :
    Prop where
  counts : Measurable N
  bits : Measurable B
  meas : MeasurableSet good
  clean : ∀ X ∈ good, Graphical.good (N X)
  start : ∀ X ∈ good, ∀ i, ¬ Graphical.ring (N X) i 0
  stop : ∀ X ∈ good, ∀ i, ¬ Graphical.ring (N X) i A.toNNReal

variable {C : ℝ → ℤ → AxisZ → AxisZ} {A : ℝ} {N : Clock → Counts} {B : Clock → Cell.Bits}
  {l : Bool → Ordered.Offers} {G : Set Pairs} {swap : Horizon → Pairs → Pairs}
  {fill : Horizon → Pairs → Clock × Clock → Pairs} {good : Set Clock}

lemma fine_good {α : unitInterval} {μ : Measure Clock} {ζ : ℝ} (hM : MarkedClocks α μ N B)
    (hg : GoodSet μ N B ζ good) (n : ℕ) : Fine N B ((n:ℝ)^(1+ζ)) good where
  counts := hM.1.1
  bits := hM.2.1
  meas := hg.1
  clean := hg.2.2.1
  start := hg.2.2.2.2.1
  stop X hX i := by simpa using hg.2.2.2.2.2 X hX i n 0

/-- The good clocks whose backward half is read from their counts. -/
def keep (N : Clock → Counts) (B : Clock → Cell.Bits) (good : Set Clock) : Set Clock :=
  {X | X ∈ good ∧ X.1.2 = Cell.stored N B X}

lemma keep_meas (h : Fine N B A good) (hs : Measurable (Cell.stored N B)) :
    MeasurableSet (keep N B good) := by
  obtain ⟨D, hc, hD⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  have e : keep N B good = good ∩ {X | ∀ k, ∀ t ∈ D, X.1.2 k t = Cell.stored N B X k t} := by
    ext X
    refine and_congr_right fun hX => ⟨fun h k t _ => by rw [h], fun h1 => ?_⟩
    have h2 : Half X.1.2 := (regular_iff.mp X.2).2
    have h3 : Half (Cell.stored N B X) := ⟨N X, B X, (h.clean X hX).1, rfl⟩
    exact funext fun k => channel_dense hD (Match.half_channel h2 k) (Match.half_channel h3 k)
      (h1 k)
  rw [e]
  have m1 : Measurable fun X : Clock => X.1.2 := measurable_snd.comp measurable_subtypeVal
  have ev (k : Cell.Tag) (t : ℝ≥0) : Measurable fun x : RecordZ => x k t :=
    (measurable_pi_apply t).comp (measurable_pi_apply k)
  refine h.meas.inter ?_
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun k => MeasurableSet.biInter hc fun t _ =>
    measurableSet_eq_fun ((ev k t).comp m1) ((ev k t).comp hs)

lemma clockAt_meas (k : Bool) : Measurable fun z : Pairs => clockAt z k := by
  cases k
  · exact measurable_fst.comp measurable_snd
  · exact measurable_snd.comp measurable_snd

lemma cutAt_meas (k : Bool) : Measurable fun z : Pairs => cutAt z k := by
  cases k
  · exact measurable_fst.comp measurable_fst
  · exact measurable_snd.comp measurable_fst

/-- The points at which the system of the copy k is defined and admissible. -/
def Ready (N : Clock → Counts) (B : Clock → Cell.Bits) (A : ℝ) (good : Set Clock) (G : Set Pairs)
    (k : Bool) : Set Pairs :=
  G ∩ ({z | clockAt z k ∈ keep N B good} ∩ {z | 0 < (cutAt z k).1 ∧ (cutAt z k).1 < A})

lemma ready_meas (h : Fine N B A good) (hs : Measurable (Cell.stored N B)) (hG : MeasurableSet G)
    (k : Bool) : MeasurableSet (Ready N B A good G k) := by
  have hc : Measurable fun z : Pairs => (cutAt z k).1 := measurable_fst.comp (cutAt_meas k)
  exact hG.inter ((clockAt_meas k (keep_meas h hs)).inter
    ((measurableSet_lt measurable_const hc).inter (measurableSet_lt hc measurable_const)))

lemma ready_admissible (h : Fine N B A good) (hC : Translates C)
    (op : Operations C A G swap fill) {z : Pairs} {k : Bool} (hz : z ∈ Ready N B A good G k) :
    (systemAt C A N B l z k).Admissible :=
  system_admissible hC op hz.1 hz.2.1.2 hz.2.2.1 hz.2.2.2 (h.clean _ hz.2.1.1)
    (h.start _ hz.2.1.1) (h.stop _ hz.2.1.1)

/-- The systems over the ready points form a measurable family. -/
lemma ready_moving (h : Fine N B A good) (k : Bool) :
    Moving (fun z : Ready N B A good G k => systemAt C A N B l z.1 k) A (l k) where
  counts := h.counts.comp ((clockAt_meas k).comp measurable_subtypeVal)
  bits := h.bits.comp ((clockAt_meas k).comp measurable_subtypeVal)
  cut := (cutAt_meas k).comp measurable_subtypeVal
  hor _ := rfl
  list _ := rfl
  good z := h.clean _ z.2.2.1.1

lemma test_within {Ω : Type*} [MeasurableSpace Ω] {R : Set Ω} (hR : MeasurableSet R) {p : Ω → Prop}
    (hp : MeasurableSet {z : R | p z.1}) : MeasurableSet {z | z ∈ R ∧ p z} := by
  have e : {z | z ∈ R ∧ p z} = Subtype.val '' {z : R | p z.1} := by
    ext z
    exact ⟨fun h => ⟨⟨z, h.1⟩, h.2, rfl⟩, by rintro ⟨y, hy, rfl⟩; exact ⟨y.2, hy⟩⟩
  rw [e]
  exact (MeasurableEmbedding.subtypeVal hR).measurableSet_image.2 hp

/-- The window test at the copy k of a pair. -/
def Pass (C : ℝ → ℤ → AxisZ → AxisZ) (A : ℝ) (N : Clock → Counts) (B : Clock → Cell.Bits)
    (l : Bool → Ordered.Offers) (good : Set Clock) (G : Set Pairs) (V : WindowPair) (L : ℝ)
    (z : Pairs) (k : Bool) : Prop :=
  z ∈ Ready N B A good G k ∧ (V.u ≤ (cutAt z k).1 ∧ V.w ≤ A - (cutAt z k).1) ∧
    V.Catches (systemAt C A N B l z k) L

lemma pass_works (h : Fine N B A good) (hC : Translates C) (op : Operations C A G swap fill)
    {V : WindowPair} {L : ℝ} {z : Pairs} {k : Bool} (hz : Pass C A N B l good G V L z k) :
    clockAt z k ∈ good ∧ Works V L (systemAt C A N B l z k) :=
  ⟨hz.1.2.1.1, ready_admissible h hC op hz.1, hz.2.1, hz.2.2⟩

theorem pass_test (h : Fine N B A good) (hs : Measurable (Cell.stored N B)) (hC : Translates C)
    (hv : Measurable (view C A)) (hG : MeasurableSet G) {V : WindowPair} {K : Set ℤ}
    (hK : V.region = {q | q.2 ∈ K}) (hV : -V.u ≤ V.w) (L : ℝ) (k : Bool) :
    MeasurableSet {z | Pass C A N B l good G V L z k} := by
  have hm := ready_moving (C := C) (l := l) (G := G) h k
  have hc : Measurable fun z : Pairs => (cutAt z k).1 := measurable_fst.comp (cutAt_meas k)
  have h1 : MeasurableSet {z : Ready N B A good G k |
      V.u ≤ (cutAt z.1 k).1 ∧ V.w ≤ A - (cutAt z.1 k).1} :=
    measurable_subtypeVal ((measurableSet_le measurable_const hc).inter
      (measurableSet_le measurable_const (measurable_const.sub hc)))
  have h2 : MeasurableSet {z : Ready N B A good G k |
      V.Catches (systemAt C A N B l z.1 k) L} := by
    refine catches_test L hK hV ?_ (fun z => view_regular hC A z.1 (!k)) hm.cut measurable_const
      (fun _ => rfl) fun J => (hm.best_coded J).measurable
    have hw := hv.comp (measurable_subtypeVal (p := (· ∈ Ready N B A good G k)))
    cases k
    · exact measurable_fst.comp hw
    · exact measurable_snd.comp hw
  exact test_within (ready_meas h hs hG k) (h1.inter h2)

open scoped Classical in
/-- The signature at the copy k of a pair, absent off the ready points. -/
def Signed (C : ℝ → ℤ → AxisZ → AxisZ) (A : ℝ) (N : Clock → Counts) (B : Clock → Cell.Bits)
    (l : Bool → Ordered.Offers) (good : Set Clock) (G : Set Pairs) (V : WindowPair)
    (z : Pairs) (k : Bool) : Option Signature :=
  if z ∈ Ready N B A good G k then some (signatureOf V (systemAt C A N B l z k)) else none

/-- Present, with all entries. -/
def Whole (y : Option Signature) : Prop := ∃ s, y = some s ∧ s.Complete

lemma whole_iff {V : WindowPair} {z : Pairs} {k : Bool} : Whole (Signed C A N B l good G V z k) ↔
    z ∈ Ready N B A good G k ∧ (signatureOf V (systemAt C A N B l z k)).Complete := by
  unfold Signed Whole
  split_ifs with h
  · simp [h]
  · simp [h]

lemma signed_eq {V : WindowPair} {z z' : Pairs} {k k' : Bool}
    (hz : z ∈ Ready N B A good G k) :
    Signed C A N B l good G V z k = Signed C A N B l good G V z' k' ↔
      z' ∈ Ready N B A good G k' ∧
        signatureOf V (systemAt C A N B l z k) = signatureOf V (systemAt C A N B l z' k') := by
  unfold Signed
  rw [ite_eq_left hz]
  split_ifs with h
  · simp [h]
  · simp [h]

/-- A present signature equal to another one: a measurable condition on two moving points. -/
theorem signed_test (h : Fine N B A good) (hs : Measurable (Cell.stored N B))
    (hG : MeasurableSet G) (V : WindowPair) {Ω : Type*} [MeasurableSpace Ω] {f g : Ω → Pairs}
    (hf : Measurable f) (hg : Measurable g) (k k' : Bool) :
    MeasurableSet {ω | Whole (Signed C A N B l good G V (f ω) k) ∧
      Signed C A N B l good G V (f ω) k = Signed C A N B l good G V (g ω) k'} := by
  let R : Set Ω := f ⁻¹' Ready N B A good G k ∩ g ⁻¹' Ready N B A good G k'
  have hR : MeasurableSet R := (hf (ready_meas h hs hG k)).inter (hg (ready_meas h hs hG k'))
  have e : {ω | Whole (Signed C A N B l good G V (f ω) k) ∧
      Signed C A N B l good G V (f ω) k = Signed C A N B l good G V (g ω) k'} =
      {ω | ω ∈ R ∧ (signatureOf V (systemAt C A N B l (f ω) k)).Complete ∧
        signatureOf V (systemAt C A N B l (f ω) k) =
          signatureOf V (systemAt C A N B l (g ω) k')} := by
    ext ω
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨h3, h4⟩ := whole_iff.1 h1
      obtain ⟨h5, h6⟩ := (signed_eq h3).1 h2
      exact ⟨⟨h3, h5⟩, h4, h6⟩
    · rintro ⟨⟨h3, h5⟩, h4, h6⟩
      exact ⟨whole_iff.2 ⟨h3, h4⟩, (signed_eq h3).2 ⟨h5, h6⟩⟩
  have move {q : Ω → Pairs} (hq : Measurable q) (j : Bool)
      (hr : ∀ ω : R, q ω.1 ∈ Ready N B A good G j) :
      Moving (fun ω : R => systemAt C A N B l (q ω.1) j) A (l j) :=
    { counts := h.counts.comp ((clockAt_meas j).comp (hq.comp measurable_subtypeVal))
      bits := h.bits.comp ((clockAt_meas j).comp (hq.comp measurable_subtypeVal))
      cut := (cutAt_meas j).comp (hq.comp measurable_subtypeVal)
      hor := fun _ => rfl
      list := fun _ => rfl
      good := fun ω => h.clean _ (hr ω).2.1.1 }
  rw [e]
  have m1 := move hf k fun ω => ω.2.1
  have m2 := move hg k' fun ω => ω.2.2
  exact test_within hR ((complete_test m1 V).inter (signature_test m1 m2 V))

end TetrominoDeposition.Exchange.Radii
