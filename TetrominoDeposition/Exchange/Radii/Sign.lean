/-
Le Chen. The signatures and the window tests of the four assignments at one radius. The
signature is the one read from the exterior of I_r. The window test asks in addition that
almost every filling keeps the signature, so that it is the signature of the point. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.Radii.Keeps
public import TetrominoDeposition.Exchange.Radii.Algebra

@[expose] public section
noncomputable section

open MeasureTheory Function Set

namespace TetrominoDeposition.Exchange.Radii

open Shells Shells.Fresh
open Cell (AxisZ RecordZ Horizon Tag)
open Graphical (Counts)

variable {C : ℝ → ℤ → AxisZ → AxisZ} {A : ℝ} {N : Clock → Counts} {B : Clock → Cell.Bits}
  {l : Bool → Ordered.Offers} {G : Set Pairs} {swap : Horizon → Pairs → Pairs}
  {fill : Horizon → Pairs → Clock × Clock → Pairs} {good : Set Clock}
  {α : unitInterval} {μ : Measure Clock} {τ : Measure Cut} {b c : Horizon} {V : WindowPair}

lemma arrange_swap (op : Operations C A G swap fill) (z : Pairs) (k i : Bool) :
    arrange swap c (swap c z) k i = arrange swap c z k (!i) := by
  cases k <;> cases i <;> simp [arrange, op.twice c z]

lemma arrange_meas (op : Operations C A G swap fill) (k i : Bool) :
    Measurable fun z => arrange swap c z k i := by
  unfold arrange
  split_ifs
  · exact measurable_id
  · exact op.swap_meas c

lemma arrange_cut (op : Operations C A G swap fill) (z : Pairs) (k i j : Bool) :
    cutAt (arrange swap c z k i) j = cutAt z j := by
  have h : (arrange swap c z k i).1 = z.1 := by
    unfold arrange
    split_ifs
    · rfl
    · exact (op.cuts c z ((z.2.1, z.2.2))).1
  simp only [cutAt, h]

/-- The signature of the assignment (k,i), read from the exterior of the hole b. -/
def sign (C : ℝ → ℤ → AxisZ → AxisZ) (A : ℝ) (N : Clock → Counts) (B : Clock → Cell.Bits)
    (l : Bool → Ordered.Offers) (good : Set Clock) (G : Set Pairs) (V : WindowPair)
    (μ : Measure Clock) (swap : Horizon → Pairs → Pairs)
    (fill : Horizon → Pairs → Clock × Clock → Pairs) (b c : Horizon) (z : Pairs) (k i : Bool) :
    Option Signature :=
  steady (μ.prod μ) fun v => Signed C A N B l good G V (arrange swap c (fill b z v) k i) k

/-- Almost every filling keeps the signature of the assignment (k,i). -/
def Held (C : ℝ → ℤ → AxisZ → AxisZ) (A : ℝ) (N : Clock → Counts) (B : Clock → Cell.Bits)
    (l : Bool → Ordered.Offers) (good : Set Clock) (G : Set Pairs) (V : WindowPair)
    (μ : Measure Clock) (swap : Horizon → Pairs → Pairs)
    (fill : Horizon → Pairs → Clock × Clock → Pairs) (b c : Horizon) (z : Pairs) (k i : Bool) :
    Prop :=
  ∀ᵐ v ∂μ.prod μ, Signed C A N B l good G V (arrange swap c (fill b z v) k i) k =
    Signed C A N B l good G V (arrange swap c z k i) k

lemma sign_held [IsProbabilityMeasure μ] {z : Pairs} {k i : Bool}
    (h : Held C A N B l good G V μ swap fill b c z k i) :
    sign C A N B l good G V μ swap fill b c z k i =
      Signed C A N B l good G V (arrange swap c z k i) k := steady_const h

/-- The signature depends on a point only through its fillings. -/
lemma sign_outside {z z' : Pairs} (h : ∀ v, fill b z v = fill b z' v) (k i : Bool) :
    sign C A N B l good G V μ swap fill b c z k i =
      sign C A N B l good G V μ swap fill b c z' k i := by
  unfold sign
  simp only [h]

lemma steady_flip [IsProbabilityMeasure μ] {Y : Type*} (f : Clock × Clock → Option Y) :
    steady (μ.prod μ) (fun v => f v.swap) = steady (μ.prod μ) f := by
  have key (g : Clock × Clock → Option Y) (s : Y) (h : ∀ᵐ v ∂μ.prod μ, g v = some s) :
      ∀ᵐ v ∂μ.prod μ, g v.swap = some s :=
    (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae h
  refine Option.ext fun s => ?_
  rw [steady_some, steady_some]
  exact ⟨fun h => by simpa only [Prod.swap_swap] using key _ s h, key f s⟩

lemma fill_swap (op : Operations C A G swap fill) (hb : b ≤ c) (z : Pairs) (v : Clock × Clock) :
    fill b (swap c z) v = swap c (fill b z v.swap) := by
  rw [← op.commute b c hb z v.swap, Prod.swap_swap]

/-- The exchange permutes the signatures. -/
theorem sign_swap [IsProbabilityMeasure μ] (op : Operations C A G swap fill) (hb : b ≤ c)
    (z : Pairs) (k i : Bool) :
    sign C A N B l good G V μ swap fill b c (swap c z) k i =
      sign C A N B l good G V μ swap fill b c z k (!i) := by
  unfold sign
  rw [← steady_flip fun v => Signed C A N B l good G V (arrange swap c (fill b z v) k (!i)) k]
  simp only [fill_swap op hb, arrange_swap op]

theorem held_swap [IsProbabilityMeasure μ] (op : Operations C A G swap fill) (hb : b ≤ c)
    (z : Pairs) (k i : Bool) :
    Held C A N B l good G V μ swap fill b c (swap c z) k i ↔
      Held C A N B l good G V μ swap fill b c z k (!i) := by
  unfold Held
  simp only [fill_swap op hb, arrange_swap op]
  have hp := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving
  exact ⟨fun h => by simpa only [Prod.swap_swap] using hp.ae h, fun h => hp.ae h⟩

/-- Completeness and equality of two signatures: a measurable condition on two points. -/
theorem sign_test [IsProbabilityMeasure μ] (hF : Fine N B A good)
    (hs : Measurable (Cell.stored N B)) (hG : MeasurableSet G) (op : Operations C A G swap fill)
    {Ω : Type*} [MeasurableSpace Ω] {f g : Ω → Pairs} (hf : Measurable f) (hg : Measurable g)
    (k i k' i' : Bool) :
    MeasurableSet {x | Whole (sign C A N B l good G V μ swap fill b c (f x) k i) ∧
      sign C A N B l good G V μ swap fill b c (f x) k i =
        sign C A N B l good G V μ swap fill b c (g x) k' i'} := by
  have move {q : Ω → Pairs} (hq : Measurable q) (j e : Bool)
      {p : Ω × (Clock × Clock) × Clock × Clock → Clock × Clock} (hp : Measurable p) :
      Measurable fun x : Ω × (Clock × Clock) × Clock × Clock =>
        arrange swap c (fill b (q x.1) (p x)) j e :=
    (arrange_meas op j e).comp ((op.fill_meas b).comp ((hq.comp measurable_fst).prodMk hp))
  have p1 : Measurable fun x : Ω × (Clock × Clock) × Clock × Clock => x.2.1 :=
    measurable_snd.fst
  have p2 : Measurable fun x : Ω × (Clock × Clock) × Clock × Clock => x.2.2 :=
    measurable_snd.snd
  exact steady_test
    (signed_test hF hs hG V (move hf k i p1) (move hf k i p2) k k)
    (signed_test hF hs hG V (move hf k i p1) (move hg k' i' p2) k k')

/-- The window test of the assignment (k,i). -/
def Work (C : ℝ → ℤ → AxisZ → AxisZ) (A : ℝ) (N : Clock → Counts) (B : Clock → Cell.Bits)
    (l : Bool → Ordered.Offers) (good : Set Clock) (G : Set Pairs) (V : WindowPair) (L : ℝ)
    (μ : Measure Clock) (swap : Horizon → Pairs → Pairs)
    (fill : Horizon → Pairs → Clock × Clock → Pairs) (b c : Horizon) (z : Pairs) (k i : Bool) :
    Prop :=
  Pass C A N B l good G V L (arrange swap c z k i) k ∧
    Held C A N B l good G V μ swap fill b c z k i

theorem work_swap [IsProbabilityMeasure μ] {L : ℝ} (op : Operations C A G swap fill)
    (hb : b ≤ c) (z : Pairs) (k i : Bool) :
    Work C A N B l good G V L μ swap fill b c (swap c z) k i ↔
      Work C A N B l good G V L μ swap fill b c z k (!i) := by
  unfold Work
  rw [held_swap op hb, arrange_swap op]

/-- The new clause costs nothing: it holds almost everywhere where the windows have room. -/
theorem held_ae [IsProbabilityMeasure μ] [IsProbabilityMeasure τ] (R : Reads α μ N B)
    (hF : Fine N B A good) (hg : ∀ᵐ X ∂μ, X ∈ good) (hC : Translates C)
    (hm : Measurable fun w : ℝ × ℤ × AxisZ => C w.1 w.2.1 w.2.2)
    (op : Operations C A G swap fill) (law : OperationLaws C A G swap fill μ τ) (hbc : b ≤ c)
    (hu : V.u = V.w) (h0 : 0 ≤ V.w) (hb : ∀ j, b j ≤ V.w.toNNReal) :
    ∀ᵐ z ∂Ordered.jointLaw τ μ, ∀ k i, V.u ≤ (cutAt z k).1 → V.w ≤ A - (cutAt z k).1 →
      Held C A N B l good G V μ swap fill b c z k i := by
  have h := signed_keeps (l := l) R hF hg hC hm op law hu h0 hb
  have hp := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving
  filter_upwards [h, (law.swap_law c).quasiMeasurePreserving.ae h] with z h1 h2 k i r1 r2
  by_cases e : k = i
  · unfold Held
    simp only [arrange, ite_eq_left e]
    filter_upwards [h1] with v hv using hv k r1 r2
  · unfold Held
    simp only [arrange, ite_eq_right e]
    have hc : cutAt (swap c z) k = cutAt z k := by
      have := arrange_cut (c := c) op z k i k
      simpa only [arrange, ite_eq_right e] using this
    filter_upwards [hp.ae h2] with v hv
    have := hv k (by rwa [hc]) (by rwa [hc])
    rwa [fill_swap op hbc, Prod.swap_swap] at this

end TetrominoDeposition.Exchange.Radii
