/-
Le Chen. Almost every filling of the hole I_r keeps the signature, where the windows have
room: the filled clocks are good, neither pair has a launch at the time +hr, and the launches
off the hole are the same. So the signature read from the exterior is almost everywhere the
signature of the point. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.Radii.Steady
public import TetrominoDeposition.Exchange.Radii.Exterior
public import TetrominoDeposition.Exchange.Radii.Outside
public import TetrominoDeposition.Exchange.Radii.Setup
import TetrominoDeposition.Exchange.OperationsLaws
import TetrominoDeposition.Shells.AxisShift.Quiet
import TetrominoDeposition.Cell.HalfSwapLaw

@[expose] public section
noncomputable section

open MeasureTheory Function Set
open scoped NNReal

namespace TetrominoDeposition.Exchange.Radii

open Shells Shells.Fresh
open Shells.Variables (side)
open Cell (AxisZ RecordZ Horizon Tag)
open Graphical (Counts)

variable {C : ℝ → ℤ → AxisZ → AxisZ} {A : ℝ} {N : Clock → Counts} {B : Clock → Cell.Bits}
  {l : Bool → Ordered.Offers} {G : Set Pairs} {swap : Horizon → Pairs → Pairs}
  {fill : Horizon → Pairs → Clock × Clock → Pairs} {good : Set Clock}
  {α : unitInterval} {μ : Measure Clock} {τ : Measure Cut}

/-- No clock has a launch at a time given in advance. -/
lemma quiet_clock [IsProbabilityMeasure μ] (R : Reads α μ N B) (t : ℝ) :
    ∀ᵐ X ∂μ, ∀ k, ¬ Launch X.1 t k := by
  have hq := AxisShift.quiet_pair R.clocks
  have ms : Measurable (Cell.stored N B) := Cell.stored_meas R.clocks
  obtain ⟨μ', -, h, q⟩ := Ops.chosen (ms.prodMap ms) ((hq 0).mono fun _ h => h.1)
    fun t => (hq t).mono fun _ h => h.2
  have e : μ' = μ := law_unique (h.trans ((Measure.map_prod_map _ _ ms ms).symm.trans R.law.symm))
  rw [← e]
  exact q t

/-- Nor has a pair about its cuts. -/
lemma quiet_lens [IsProbabilityMeasure μ] [IsProbabilityMeasure τ] (R : Reads α μ N B)
    (hC : Translates C) (hm : Measurable fun w : ℝ × ℤ × AxisZ => C w.1 w.2.1 w.2.2) (t : ℝ) :
    ∀ᵐ z ∂Ordered.jointLaw τ μ, ∀ k j, ¬ Launch (side k (lens hC A z.1 z.2)).1 t j := by
  have hs : MeasurableSet {z : Pairs | (∀ j, ¬ Launch (lens hC A z.1 z.2).1.1 t j) ∧
      ∀ j, ¬ Launch (lens hC A z.1 z.2).2.1 t j} :=
    ((lens_meas hC hm (A := A)).fst (Ops.quiet_meas t)).inter
      ((lens_meas hC hm (A := A)).snd (Ops.quiet_meas t))
  have h : ∀ᵐ z ∂Ordered.jointLaw τ μ, (∀ j, ¬ Launch (lens hC A z.1 z.2).1.1 t j) ∧
      ∀ j, ¬ Launch (lens hC A z.1 z.2).2.1 t j := by
    refine (Measure.ae_prod_iff_ae_ae hs).2 (ae_of_all _ fun o => ?_)
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (quiet_clock R (t + (o.1.1-A))),
      Measure.quasiMeasurePreserving_snd.ae (quiet_clock R (t + (o.2.1-A)))] with X h1 h2
    exact ⟨fun j h => h1 _ (((hC _ _ _ X.1.2).2 t j.1 j.2).1 h).2,
      fun j h => h2 _ (((hC _ _ _ X.2.2).2 t j.1 j.2).1 h).2⟩
  filter_upwards [h] with z hz k
  cases k
  · exact hz.2
  · exact hz.1

lemma keep_ae [IsProbabilityMeasure μ] [IsProbabilityMeasure τ] (R : Reads α μ N B)
    (hg : ∀ᵐ X ∂μ, X ∈ good) :
    ∀ᵐ z ∂Ordered.jointLaw τ μ, ∀ k, clockAt z k ∈ keep N B good := by
  have h : ∀ᵐ X ∂μ, X ∈ keep N B good := by
    filter_upwards [hg, R.half] with X h1 h2 using ⟨h1, h2⟩
  have h2 : ∀ᵐ X ∂μ.prod μ, X.1 ∈ keep N B good ∧ X.2 ∈ keep N B good :=
    (Measure.quasiMeasurePreserving_fst.ae h).and (Measure.quasiMeasurePreserving_snd.ae h)
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae h2] with z hz k
  cases k
  · exact hz.1
  · exact hz.2

/-- What the comparison uses of one point. -/
structure Calm (hC : Translates C) (A : ℝ) (N : Clock → Counts) (B : Clock → Cell.Bits)
    (good : Set Clock) (G : Set Pairs) (a : ℝ) (z : Pairs) : Prop where
  clean : z ∈ G
  keep : ∀ k, clockAt z k ∈ keep N B good
  quiet : ∀ k j, ¬ Launch (side k (lens hC A z.1 z.2)).1 a j

/-- Two calm points with the same cuts and the same launches off the hole. -/
theorem signed_same (hF : Fine N B A good) (hC : Translates C) (op : Operations C A G swap fill)
    {V : WindowPair} {b : Horizon} (hu : V.u = V.w) (h0 : 0 ≤ V.w) (hb : ∀ j, b j ≤ V.w.toNNReal)
    {z z' : Pairs} (hz : Calm hC A N B good G V.w z) (hz' : Calm hC A N B good G V.w z')
    (e : z'.1 = z.1) (hs : SameOutside b (view C A z') (view C A z)) {k : Bool}
    (r1 : V.u ≤ (cutAt z k).1) (r2 : V.w ≤ A - (cutAt z k).1) :
    Signed C A N B l good G V z' k = Signed C A N B l good G V z k := by
  have hc : cutAt z' k = cutAt z k := by simp only [cutAt, e]
  unfold Signed
  by_cases h : 0 < (cutAt z k).1 ∧ (cutAt z k).1 < A
  · have h1 : z ∈ Ready N B A good G k := ⟨hz.clean, hz.keep k, h⟩
    have h2 : z' ∈ Ready N B A good G k := ⟨hz'.clean, hz'.keep k, by simpa only [mem_ofPred_eq, hc]⟩
    rw [ite_eq_left h1, ite_eq_left h2]
    refine congrArg some (signature_exterior (ready_admissible hF hC op h1)
      (ready_admissible hF hC op h2) hc rfl rfl (hu ▸ h0) r1 ?_ r2 fun x j hx => ?_)
    · change -(cutAt z k).1 ≤ V.w
      linarith [h.1]
    · have ax (y : Pairs) : (systemAt C A N B l y k).axis = (side (!k) (lens hC A y.1 y.2)).1 := by
        cases k <;> rfl
      rw [ax, ax]
      by_cases hx' : x = V.w
      · rw [hx']
        exact ⟨fun h => absurd h (hz'.quiet _ _), fun h => absurd h (hz.quiet _ _)⟩
      · refine same_iff.1 hs (!k) x j ((hb j).trans_lt ?_)
        have h3 : V.w < |x| := by
          rcases hx with hx | hx
          · rw [hu] at hx
            exact lt_abs.2 (.inr (by linarith))
          · exact lt_abs.2 (.inl (lt_of_le_of_ne hx (Ne.symm hx')))
        exact (Real.toNNReal_lt_toNNReal_iff (h0.trans_lt h3)).2 h3
  · have h' : ¬ (0 < (cutAt z' k).1 ∧ (cutAt z' k).1 < A) := by rwa [hc]
    rw [ite_eq_right fun h1 => h' h1.2.2, ite_eq_right fun h1 => h h1.2.2]

/-- Almost every filling keeps the signature of each copy whose windows have room. -/
theorem signed_keeps [IsProbabilityMeasure μ] [IsProbabilityMeasure τ] (R : Reads α μ N B)
    (hF : Fine N B A good) (hg : ∀ᵐ X ∂μ, X ∈ good) (hC : Translates C)
    (hm : Measurable fun w : ℝ × ℤ × AxisZ => C w.1 w.2.1 w.2.2)
    (op : Operations C A G swap fill) (law : OperationLaws C A G swap fill μ τ)
    {V : WindowPair} {b : Horizon} (hu : V.u = V.w) (h0 : 0 ≤ V.w)
    (hb : ∀ j, b j ≤ V.w.toNNReal) :
    ∀ᵐ z ∂Ordered.jointLaw τ μ, ∀ᵐ v ∂μ.prod μ, ∀ k, V.u ≤ (cutAt z k).1 →
      V.w ≤ A - (cutAt z k).1 →
        Signed C A N B l good G V (fill b z v) k = Signed C A N B l good G V z k := by
  have h : ∀ᵐ z ∂Ordered.jointLaw τ μ, Calm hC A N B good G V.w z := by
    filter_upwards [law.full, keep_ae R hg, quiet_lens R hC hm V.w] with z h1 h2 h3
      using ⟨h1, h2, h3⟩
  filter_upwards [h, Measure.ae_ae_of_ae_prod ((law.fill_law b).quasiMeasurePreserving.ae h)]
    with z hz hv
  filter_upwards [hv] with v hv k r1 r2
  have hs : SameOutside b (view C A (fill b z v)) (view C A z) := by
    rcases (op.outside b (fill b z v) z).1 (fun w => op.overwrite b z v w) with e | e
    · rw [e]; rfl
    · exact e.2.2.2
  exact signed_same hF hC op hu h0 hb hz hv (op.cuts b z v).2 hs r1 r2

end TetrominoDeposition.Exchange.Radii
