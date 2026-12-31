/-
Le Chen. Hold the split arcs fixed and split all remaining clocks. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.SplitRest.Full
public import TetrominoDeposition.Ring.SplitRest.Original
public import TetrominoDeposition.Ring.SplitRest.Reversed
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace TetrominoDeposition.Ring
open Graphical Lift ArcGain TwoChances ExteriorModel

namespace SplitRest

universe u
variable {L : ℕ} [NeZero L] {Ω : Type u} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {α : unitInterval}
  {N : Ω → Counts} {K : Ω → Cell.Bits}

/-- Integrate in copy one, with the arc schedule of copy two fixed.
All section identities are needed only almost everywhere. -/
lemma section_le (hm : MarkedClocks α P N K) (hL : 6 ≤ L) (r : Time)
    (f g : Surface (2*L)) (y : Ω) (hy : regular (N y))
    (hreg : ∀ᵐ x ∂P, regular (mergeCounts L (N x) (N y))) :
    let Y := fun x => top f g (paired (launches L r (N x) (K x)) r
      (N y) (bitsOf true) (rowsFor (2*L) true (K y)))
    let Z := fun x => top f g (word (2*L) (mergeCounts L (N x) (N y))
      (mergeBits L (K x) (K y)) r)
    (∫ x, Y x ∂P) ≤ ∫ x, Z x ∂P := by
  intro Y Z
  let D := singles L (N y) (K y) r
  let F := fun e x => top f g (pairedWord (arcs L)ᶜ r D (N x) (bitsOf e)
    (rowsFor (2*L) e (K x)))
  have ha : Y =ᵐ[P] F false := by
    filter_upwards [regular_ae hm.1, hreg] with x hx hxy
    simp only [Y, F, D, original hx hy hxy, with_singles hx hy hxy]
  have hb : F true =ᵐ[P] Z := by
    filter_upwards [regular_ae hm.1, hreg] with x hx hxy
    simp only [F, D, Z, with_singles hx hy hxy, read_true]
  have hp : permitted L (Cell.cellLaw α) D none := Or.inl ⟨by omega, rfl⟩
  rw [integral_congr_ae ha, ← integral_congr_ae hb]
  exact (splitMean L (Cell.cellLaw α) r (arcs L)ᶜ D (standing hy _ r) hp f g
    (channelProb false) (channelProb true) (by simp [channelProb])
    Ω P N (fun _ => bitsOf false) (rowsFor (2*L) false ∘ K) (endpoint_inputs _ false hm)
    Ω P N (fun _ => bitsOf true) (rowsFor (2*L) true ∘ K) (endpoint_inputs _ true hm)).2.2.2.2

end SplitRest

open SplitRest

/-- 4L. Neither a joint measurable time evaluation nor a law on
background schedules is assumed. -/
theorem splitRest.{u} : SplitRest.{u} := by
  intro α _ Ω _ P _ N K hm L _ hL r D pw f g
  let n := fun q : Ω × Ω => mergeCounts L (N q.1) (N q.2)
  let k := fun q : Ω × Ω => mergeBits L (K q.1) (K q.2)
  have hm' : MarkedClocks α (P.prod P) n k := merged_clocks hm L
  have hr : ∀ᵐ q ∂P.prod P, regular (n q) := regular_ae hm'.1
  let Y := fun q => top f g (pw q)
  let Z := fun q => top f g (word (2*L) (n q) (k q) r)
  have iy : Integrable Y (P.prod P) := by
    refine (score_integrable hm' hL f g r false).congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (regular_ae hm.1),
      Measure.quasiMeasurePreserving_snd.ae (regular_ae hm.1), hr] with q h₁ h₂ hq
    change regular (mergeCounts L (N q.1) (N q.2)) at hq
    simp only [Y, pw, D, n, k, original h₁ h₂ hq]
  have iz : Integrable Z (P.prod P) := by
    simpa only [Z, read_true] using score_integrable hm' hL f g r true
  refine ⟨iy, ?_, ?_⟩
  · simpa only [read_true] using score_integrable hm hL f g r true
  refine le_trans (b := ∫ q, Z q ∂P.prod P) ?_ (full_eq hm' hm hL r f g).le
  rw [integral_prod_symm Y iy, integral_prod_symm Z iz]
  have sw : MeasurePreserving Prod.swap (P.prod P) (P.prod P) := Measure.measurePreserving_swap
  refine integral_mono_ae iy.integral_prod_right iz.integral_prod_right ?_
  filter_upwards [regular_ae hm.1, Measure.ae_ae_of_ae_prod (sw.quasiMeasurePreserving.ae hr)]
    with y hy hy'
  exact section_le hm hL r f g y hy hy'

end TetrominoDeposition.Ring
