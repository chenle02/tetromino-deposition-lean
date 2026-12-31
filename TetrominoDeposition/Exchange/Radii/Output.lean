/-
Le Chen. The change of the clocks at random cuts: the pair is changed in the coordinates
about its cuts, and the result is kept only where it is exact. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.Radii.Density
public import TetrominoDeposition.Exchange.Radii.Translate
import Mathlib.Topology.Order.DenselyOrdered

@[expose] public section
noncomputable section

open MeasureTheory Function Set Filter
open scoped ENNReal NNReal Topology

namespace TetrominoDeposition.Exchange.Radii

open Shells Shells.Fresh
open Cell (AxisZ RecordZ Horizon)

/-- Two channels that agree on a dense set of times are equal. -/
lemma channel_dense {D : Set ℝ≥0} (hD : Dense D) {f g : ℝ≥0 → ℤ} (hf : Channel f)
    (hg : Channel g) (h : ∀ t ∈ D, f t = g t) : f = g := by
  funext t
  obtain ⟨u, hu, hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 ((hf.right t).and (hg.right t))
  obtain ⟨q, hq, h1, h2⟩ := hD.exists_between hu
  have := hs ⟨h1, h2⟩
  rw [← this.1, ← this.2, h q hq]

/-- Equality of regular clocks is measurable. -/
theorem same_meas : MeasurableSet {p : Clock × Clock | p.1 = p.2} := by
  obtain ⟨D, hc, hD⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  have e : {p : Clock × Clock | p.1 = p.2} = {p | ∀ k, ∀ t ∈ D,
      p.1.1.1 k t = p.2.1.1 k t ∧ p.1.1.2 k t = p.2.1.2 k t} := by
    ext ⟨X, Y⟩
    constructor
    · intro h k t _
      have h' : X = Y := h
      exact ⟨by rw [h'], by rw [h']⟩
    · intro h
      obtain ⟨h1, h2⟩ := regular_iff.mp X.2
      obtain ⟨k1, k2⟩ := regular_iff.mp Y.2
      exact Subtype.ext (Prod.ext
        (funext fun k => channel_dense hD (Match.half_channel h1 k) (Match.half_channel k1 k)
          fun t ht => (h k t ht).1)
        (funext fun k => channel_dense hD (Match.half_channel h2 k) (Match.half_channel k2 k)
          fun t ht => (h k t ht).2))
  rw [e]
  have m1 : Measurable fun p : Clock × Clock => p.1.1 := measurable_subtypeVal.comp measurable_fst
  have m2 : Measurable fun p : Clock × Clock => p.2.1 := measurable_subtypeVal.comp measurable_snd
  have ev (k : Cell.Tag) (t : ℝ≥0) : Measurable fun x : RecordZ => x k t :=
    (measurable_pi_apply t).comp (measurable_pi_apply k)
  simp only [ofPred_forall]
  refine MeasurableSet.iInter fun k => MeasurableSet.biInter hc fun t _ => ?_
  exact (measurableSet_eq_fun ((ev k t).comp m1.fst) ((ev k t).comp m2.fst)).inter
    (measurableSet_eq_fun ((ev k t).comp m1.snd) ((ev k t).comp m2.snd))

variable {C : ℝ → ℤ → AxisZ → AxisZ} {A : ℝ} {G : Set Pairs} {swap : Horizon → Pairs → Pairs}
  {fill : Horizon → Pairs → Clock × Clock → Pairs} {b : Horizon} {R : Type}
  [MeasurableSpace R] {c : Clock × Clock → R → Clock × Clock}

/-- The changed clocks in coordinates about the cuts. -/
def target (hC : Translates C) (A : ℝ) (c : Clock × Clock → R → Clock × Clock)
    (z : Pairs × R) : Clock × Clock := c (lens hC A z.1.1 z.1.2) z.2

/-- The filling of the hole b with the changed clocks. -/
def trial (hC : Translates C) (A : ℝ) (fill : Horizon → Pairs → Clock × Clock → Pairs)
    (b : Horizon) (c : Clock × Clock → R → Clock × Clock) (z : Pairs × R) : Pairs :=
  fill b z.1 (target hC A c z)

/-- The filling is kept where its view is the changed pair. -/
def Kept (hC : Translates C) (A : ℝ) (fill : Horizon → Pairs → Clock × Clock → Pairs)
    (b : Horizon) (c : Clock × Clock → R → Clock × Clock) : Set (Pairs × R) :=
  {z | lens hC A (trial hC A fill b c z).1 (trial hC A fill b c z).2 = target hC A c z}

open Classical in
/-- The output of the change. -/
def output (hC : Translates C) (A : ℝ) (fill : Horizon → Pairs → Clock × Clock → Pairs)
    (b : Horizon) (c : Clock × Clock → R → Clock × Clock) (z : Pairs × R) : Pairs :=
  if z ∈ Kept hC A fill b c then trial hC A fill b c z else z.1

section
variable (hC : Translates C) (hm : Measurable (fun w : ℝ × ℤ × AxisZ => C w.1 w.2.1 w.2.2))
include hm

lemma lens_meas : Measurable (uncurry (lens hC A)) := by
  have h := shift_meas hC hm
  exact (h.comp ((measurable_fst.fst.fst.sub_const A).prodMk
      (measurable_fst.fst.snd.prodMk measurable_snd.fst))).prodMk
    (h.comp ((measurable_fst.snd.fst.sub_const A).prodMk
      (measurable_fst.snd.snd.prodMk measurable_snd.snd)))

lemma back_meas : Measurable (uncurry (back hC A)) := by
  have h := shift_meas hC hm
  exact (h.comp ((measurable_fst.fst.fst.sub_const A).neg.prodMk
      (measurable_fst.fst.snd.neg.prodMk measurable_snd.fst))).prodMk
    (h.comp ((measurable_fst.snd.fst.sub_const A).neg.prodMk
      (measurable_fst.snd.snd.neg.prodMk measurable_snd.snd)))

lemma target_meas (hc : Measurable (uncurry c)) : Measurable (target hC A c) :=
  hc.comp (((lens_meas hC hm).comp measurable_fst).prodMk measurable_snd)

lemma trial_meas (op : Operations C A G swap fill) (hc : Measurable (uncurry c)) :
    Measurable (trial hC A fill b c) :=
  (op.fill_meas b).comp (measurable_fst.prodMk (target_meas hC hm hc))

lemma kept_meas (op : Operations C A G swap fill) (hc : Measurable (uncurry c)) :
    MeasurableSet (Kept hC A fill b c) := by
  have h1 := (lens_meas (A := A) hC hm).comp (trial_meas (b := b) hC hm op hc)
  have h2 := target_meas (A := A) hC hm hc
  have e : Kept hC A fill b c =
      (fun z => ((uncurry (lens hC A) (trial hC A fill b c z)).1, (target hC A c z).1)) ⁻¹'
        {p : Clock × Clock | p.1 = p.2} ∩
      (fun z => ((uncurry (lens hC A) (trial hC A fill b c z)).2, (target hC A c z).2)) ⁻¹'
        {p : Clock × Clock | p.1 = p.2} := by
    ext z
    exact Prod.ext_iff
  rw [e]
  exact ((h1.fst.prodMk h2.fst) same_meas).inter ((h1.snd.prodMk h2.snd) same_meas)

/-- The clause `output` of `Ordered.Patch.Operations`. -/
theorem output_meas (op : Operations C A G swap fill) (hc : Measurable (uncurry c)) :
    Measurable (output hC A fill b c) := by
  classical
  exact Measurable.ite (kept_meas hC hm op hc) (trial_meas hC hm op hc) measurable_fst
end

omit [MeasurableSpace R] in
/-- At every point the output is the input, or the change read back at the cuts. -/
lemma output_or (hC : Translates C) (op : Operations C A G swap fill) (z : Pairs × R) :
    output hC A fill b c z = z.1 ∨
      output hC A fill b c z = moved (lens hC A) (back hC A) c z := by
  by_cases hk : z ∈ Kept hC A fill b c
  · by_cases hg : z.1 ∈ G
    · right
      rw [output, ite_eq_left hk]
      have hy := (op.fill_good b z.1 (target hC A c z) hg).1
      have h1 : (trial hC A fill b c z).1 = z.1.1 := (op.cuts b z.1 _).2
      have h2 := back_lens hC (A := A) (op.quiet _ hy)
      have h3 : lens hC A (trial hC A fill b c z).1 (trial hC A fill b c z).2 =
        target hC A c z := hk
      exact Prod.ext h1 ((h2.symm.trans (congrArg _ h3)).trans
        (congrArg (fun o => back hC A o (target hC A c z)) h1))
    · left
      rw [output, ite_eq_left hk]
      exact (op.off b z.1 hg).2 _
  · left
    rw [output, ite_eq_right hk]

/-- The density of the output, for any law of the cuts. -/
theorem output_law {C' : ℝ → ℤ → AxisZ → AxisZ} (hC : Translates C) (hC' : Translates C')
    (hm : Measurable (fun w : ℝ × ℤ × AxisZ => C w.1 w.2.1 w.2.2))
    (op : Operations C A G swap fill) (hc : Measurable (uncurry c))
    (μ : Measure Clock) [IsProbabilityMeasure μ] (τ : Measure Cut)
    (ρ : Measure R) [IsProbabilityMeasure ρ]
    (hs : ∀ a d, MeasurePreserving (C' a d) (μ.map Subtype.val) (μ.map Subtype.val))
    {K : ℝ≥0∞} (h : ((μ.prod μ).prod ρ).map (uncurry c) ≤ K • μ.prod μ) :
    ((Ordered.jointLaw τ μ).prod ρ).map (output hC A fill b c) ≤
      (K+1) • Ordered.jointLaw τ μ :=
  kept_law (output_meas hC hm op hc) (lens_meas hC hm) (back_meas hC hm) hc
    (fun _ => (shift_law hC hC' hm _ _ (hs _ _)).prod (shift_law hC hC' hm _ _ (hs _ _)))
    (fun _ => (shift_law hC hC' hm _ _ (hs _ _)).prod (shift_law hC hC' hm _ _ (hs _ _)))
    h (output_or hC op)

end TetrominoDeposition.Exchange.Radii
