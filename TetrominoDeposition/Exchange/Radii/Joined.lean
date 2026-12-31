/-
Le Chen. The windows and the arrays at one radius, in the form of `Patch.Operations`:
measurable sets, given at every point by the window tests and the signatures. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Exchange.Radii.Sign

@[expose] public section
noncomputable section

open MeasureTheory Function Set

namespace TetrominoDeposition.Exchange.Radii

open Shells Shells.Fresh
open Cell (AxisZ Horizon)
open Graphical (Counts)

variable {C : ℝ → ℤ → AxisZ → AxisZ} {A : ℝ} {N : Clock → Counts} {B : Clock → Cell.Bits}
  {l : Bool → Ordered.Offers} {G : Set Pairs} {swap : Horizon → Pairs → Pairs}
  {fill : Horizon → Pairs → Clock × Clock → Pairs} {good : Set Clock}
  {μ : Measure Clock} {b c : Horizon} {V : WindowPair} {L : ℝ}

/-- Equality of a present signature with another one, complete or not. -/
lemma equal_test (hF : Fine N B A good) (hs : Measurable (Cell.stored N B))
    (hG : MeasurableSet G) (V : WindowPair) {Ω : Type*} [MeasurableSpace Ω] {f g : Ω → Pairs}
    (hf : Measurable f) (hg : Measurable g) (k k' : Bool) :
    MeasurableSet {x | f x ∈ Ready N B A good G k ∧
      Signed C A N B l good G V (g x) k' = Signed C A N B l good G V (f x) k} := by
  let R : Set Ω := f ⁻¹' Ready N B A good G k ∩ g ⁻¹' Ready N B A good G k'
  have hR : MeasurableSet R := (hf (ready_meas hF hs hG k)).inter (hg (ready_meas hF hs hG k'))
  have e : {x | f x ∈ Ready N B A good G k ∧
      Signed C A N B l good G V (g x) k' = Signed C A N B l good G V (f x) k} =
      {x | x ∈ R ∧ signatureOf V (systemAt C A N B l (f x) k) =
        signatureOf V (systemAt C A N B l (g x) k')} := by
    ext x
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨h3, h4⟩ := (signed_eq h1).1 h2.symm
      exact ⟨⟨h1, h3⟩, h4⟩
    · rintro ⟨⟨h1, h3⟩, h4⟩
      exact ⟨h1, ((signed_eq h1).2 ⟨h3, h4⟩).symm⟩
  have move {q : Ω → Pairs} (hq : Measurable q) (j : Bool)
      (hr : ∀ x : R, q x.1 ∈ Ready N B A good G j) :
      Moving (fun x : R => systemAt C A N B l (q x.1) j) A (l j) :=
    { counts := hF.counts.comp ((clockAt_meas j).comp (hq.comp measurable_subtypeVal))
      bits := hF.bits.comp ((clockAt_meas j).comp (hq.comp measurable_subtypeVal))
      cut := (cutAt_meas j).comp (hq.comp measurable_subtypeVal)
      hor := fun _ => rfl
      list := fun _ => rfl
      good := fun x => hF.clean _ (hr x).2.1.1 }
  rw [e]
  exact test_within hR (signature_test (move hf k fun x => x.2.1) (move hg k' fun x => x.2.2) V)

theorem work_test [IsProbabilityMeasure μ] (hF : Fine N B A good)
    (hs : Measurable (Cell.stored N B)) (hC : Translates C) (hv : Measurable (view C A))
    (op : Operations C A G swap fill) {K : Set ℤ} (hK : V.region = {q | q.2 ∈ K})
    (hV : -V.u ≤ V.w) (k i : Bool) :
    MeasurableSet {z | Work C A N B l good G V L μ swap fill b c z k i} := by
  have ma := arrange_meas (c := c) op k i
  have m1 : Measurable fun q : Pairs × Clock × Clock => arrange swap c q.1 k i :=
    ma.comp measurable_fst
  have m2 : Measurable fun q : Pairs × Clock × Clock => arrange swap c (fill b q.1 q.2) k i :=
    ma.comp (op.fill_meas b)
  have hq := equal_test (C := C) (l := l) hF hs op.good V m1 m2 k k
  have e : {z | Work C A N B l good G V L μ swap fill b c z k i} =
      (fun z => arrange swap c z k i) ⁻¹' {y | Pass C A N B l good G V L y k} ∩
        {z | ∀ᵐ v ∂μ.prod μ, arrange swap c z k i ∈ Ready N B A good G k ∧
          Signed C A N B l good G V (arrange swap c (fill b z v) k i) k =
            Signed C A N B l good G V (arrange swap c z k i) k} := by
    ext z
    exact ⟨fun h => ⟨h.1, h.2.mono fun v hv => ⟨h.1.1, hv⟩⟩,
      fun h => ⟨h.1, h.2.mono fun v hv => hv.2⟩⟩
  rw [e]
  exact (ma (pass_test hF hs hC hv op.good hK hV L k)).inter
    (measurable_measure_prodMk_left (ν := μ.prod μ) hq.compl (measurableSet_singleton 0))

/-- The windows of the interior i: both exteriors work, with the same complete signature. -/
def windowsAt (C : ℝ → ℤ → AxisZ → AxisZ) (A : ℝ) (N : Clock → Counts) (B : Clock → Cell.Bits)
    (l : Bool → Ordered.Offers) (good : Set Clock) (G : Set Pairs) (V : WindowPair) (L : ℝ)
    (μ : Measure Clock) (swap : Horizon → Pairs → Pairs)
    (fill : Horizon → Pairs → Clock × Clock → Pairs) (b c : Horizon) (i : Bool) : Set Pairs :=
  let y := sign C A N B l good G V μ swap fill b c
  {z | (∀ k, Work C A N B l good G V L μ swap fill b c z k i) ∧ Whole (y z false i) ∧
    y z false i = y z true i}

/-- The arrays of two points agree in the two original assignments. -/
def arraysAt (C : ℝ → ℤ → AxisZ → AxisZ) (A : ℝ) (N : Clock → Counts) (B : Clock → Cell.Bits)
    (l : Bool → Ordered.Offers) (good : Set Clock) (G : Set Pairs) (V : WindowPair)
    (μ : Measure Clock) (swap : Horizon → Pairs → Pairs)
    (fill : Horizon → Pairs → Clock × Clock → Pairs) (b c : Horizon) : Set (Pairs × Pairs) :=
  let y := sign C A N B l good G V μ swap fill b c
  {p | ∀ i, Whole (y p.1 i i) ∧ y p.1 i i = y p.2 i i}

theorem windows_meas [IsProbabilityMeasure μ] (hF : Fine N B A good)
    (hs : Measurable (Cell.stored N B)) (hC : Translates C) (hv : Measurable (view C A))
    (op : Operations C A G swap fill) {K : Set ℤ} (hK : V.region = {q | q.2 ∈ K})
    (hV : -V.u ≤ V.w) (i : Bool) :
    MeasurableSet (windowsAt C A N B l good G V L μ swap fill b c i) := by
  have h1 : MeasurableSet {z | ∀ k, Work C A N B l good G V L μ swap fill b c z k i} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun k => work_test hF hs hC hv op hK hV k i
  exact h1.inter (sign_test hF hs op.good op measurable_id measurable_id false i true i)

theorem arrays_meas [IsProbabilityMeasure μ] (hF : Fine N B A good)
    (hs : Measurable (Cell.stored N B)) (op : Operations C A G swap fill) :
    MeasurableSet (arraysAt C A N B l good G V μ swap fill b c) := by
  unfold arraysAt
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun i =>
    sign_test hF hs op.good op measurable_fst measurable_snd i i i i

/-- The clause `permute`. -/
theorem windows_swap [IsProbabilityMeasure μ] (op : Operations C A G swap fill) (hb : b ≤ c)
    (z : Pairs) (i : Bool) : swap c z ∈ windowsAt C A N B l good G V L μ swap fill b c i ↔
      z ∈ windowsAt C A N B l good G V L μ swap fill b c (!i) := by
  simp only [windowsAt, mem_ofPred_eq, work_swap op hb, sign_swap op hb]

/-- The part on the arrays of the clause `outside`. -/
theorem arrays_outside {x y x' y' : Pairs} (h : ∀ v, fill b x v = fill b y v)
    (h' : ∀ v, fill b x' v = fill b y' v) :
    (x, x') ∈ arraysAt C A N B l good G V μ swap fill b c ↔
      (y, y') ∈ arraysAt C A N B l good G V μ swap fill b c := by
  simp only [arraysAt, mem_ofPred_eq, sign_outside h, sign_outside h']

end TetrominoDeposition.Exchange.Radii
