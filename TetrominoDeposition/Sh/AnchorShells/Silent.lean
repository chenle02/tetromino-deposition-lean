/-
Le Chen. Square IV.2. Joint clock tests. Test the full-measure support on the sample space,
and use measurable jump readers for the moving cut and for the countably many translated band
boundaries. No measurability of RegularAxis is required. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.AnchorShells.View
public import TetrominoDeposition.Exchange.OperationsTests
public import TetrominoDeposition.Shells.Variables.Slab

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Classical ENNReal

namespace TetrominoDeposition.Sh.AnchorShell

open Graphical Shells Exchange
open Shells.Variables (Band Clear left right)
open Cell (AxisZ)

variable {Ω Λ : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ]
  {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → Counts}

/-- Quiet at every translated band endpoint and at the cut itself. -/
def silent (X : AxisZ) (s : ℝ) : Prop :=
  (∀ k, ¬ Ops.Fires X s k) ∧
    ∀ I : Band, (∀ k, ¬ Ops.Fires X (left I+s) k) ∧ (∀ k, ¬ Ops.Fires X (right I+s) k)

lemma silent_meas {X : Λ → AxisZ} {s : Λ → ℝ} (hX : Measurable X) (hs : Measurable s) :
    MeasurableSet {w | silent (X w) (s w)} :=
  (test_forall fun k => (Ops.fires_meas hX hs k).compl).inter (test_forall fun I : Band =>
    (test_forall fun k => (Ops.fires_meas hX ((measurable_const (a := left I)).add hs) k).compl).inter
      (test_forall fun k => (Ops.fires_meas hX ((measurable_const (a := right I)).add hs) k).compl))

lemma silent_ae (h : Clocks P N) (s : ℝ) :
    ∀ᵐ w ∂P.prod P, silent (extend N w) s := by
  have aq (t : ℝ) : ∀ᵐ w ∂P.prod P, ∀ k, ¬ Ops.Fires (extend N w) t k := by
    filter_upwards [extend_regular h, extend_quiet h t] with w hw he
    exact fun k hf => he k ((Ops.fires_iff hw t k).mp hf)
  exact (aq s).and (ae_all_iff.mpr fun I : Band => (aq (left I+s)).and (aq (right I+s)))

lemma scan_clear {X : AxisZ} {s : ℝ} (hX : RegularAxis X) (hs : silent X s) (y : ℤ) :
    SeenFrom s y (scan s y X) X ∧ ∀ I, Clear I (scan s y X) := by
  have hv := seen hX (fun k hl => hs.1 k ((Ops.fires_iff hX _ _).mpr hl)) y
  refine ⟨hv,fun I k => ?_⟩
  obtain ⟨i,e⟩ := k
  exact ⟨fun hl => (hs.2 I).1 _ ((Ops.fires_iff hX _ _).mpr ((hv _ i e).mpr hl)),
    fun hl => (hs.2 I).2 _ ((Ops.fires_iff hX _ _).mpr ((hv _ i e).mpr hl))⟩

/-- Remove one null set for every location of the cut. -/
theorem clock_support (h : Clocks P N) :
    ∃ E : Set (Ω × Ω), MeasurableSet E ∧ (∀ᵐ w ∂P.prod P, w ∈ E) ∧
      ∀ w ∈ E, good (N w.1) ∧ RegularAxis (extend N w) := by
  have hg : ∀ᵐ w ∂P.prod P, good (N w.1) :=
    Measure.quasiMeasurePreserving_fst.ae (depth_and_good h).2
  obtain ⟨D,hD,hd,hz⟩ := exists_measurable_superset_of_null (ae_iff.mp (hg.and (extend_regular h)))
  exact ⟨Dᶜ,hd.compl,by simpa [ae_iff] using hz,fun _ hw => Classical.byContradiction fun he => hw (hD he)⟩

end TetrominoDeposition.Sh.AnchorShell
