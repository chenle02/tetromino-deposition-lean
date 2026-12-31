/-
Le Chen. Bound a fixed pattern and sum over all possible observed patterns. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.Selected.FreshCorrelation
public import TetrominoDeposition.Shells.Selected.PatchMeasure
public import TetrominoDeposition.Shells.Selected.PatchLimit

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Selected

open Cell (AxisZ)
open Variables (Scales)
open Diameter (slab)

open Cell (AxisZ Tag RecordZ ClockField storeField stored clocksOf insertAt)
open Graphical (Time Counts)
variable {n : ℕ} {D : Fin n → Finset ℤ} {a t L u : ℝ} {z : Tag}
  {X Y : AxisZ} {x y f : RecordZ} {Z : ClockField} {E B : Set AxisZ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {β : Ω → Cell.Bits} {α : unitInterval}

open scoped ENNReal
variable {m : ℕ} {site : Fin m → ℤ} {r : Fin m → ℝ} {right : Bool}
  {T v : ℝ} {A : Set AxisZ}

lemma fresh_product (h : MarkedClocks α P N β) (ha : 0 ≤ a) (hL : 0 ≤ L)
    (hb : MeasurableSet B) (hd : Decreases a L D B)
    (hE : MeasurableSet E) (he : PositiveHalf E) (hr : Rises E) :
    let Q := P.map (stored N β)
    let μ := Q.prod Q
    (μ.prod Q) (Changed (swapBand a L D) B E) ≤ μ B * μ E := by
  apply changed_bound (Cell.stored_meas h) (swapBand_law h a L D) (swapBand_twice a L D) hb hE
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (Measure.ae_ae_of_ae_prod (safe_pair_ae h)),
    Measure.quasiMeasurePreserving_snd.ae (good_half_ae h)] with w hs hf
  exact fresh_section h hf ha hL hs hb hd hE he hr

lemma draw_sum (h : MarkedClocks α P N β) (ha : 0 ≤ a) (hT : a+t ≤ T)
    (hL : 0 ≤ L) (ht : (n:ℝ)*L = t)
    {C : (Fin n → Finset ℤ) → Set AxisZ}
    (hc : ∀ i, Reads (Draw T a L site r right i) (C i)) (hA : MeasurableSet A) :
    let Q := P.map (stored N β)
    let μ := Q.prod Q
    ∑' i, μ (A ∩ C i) ≤ μ A := by
  have hg : MeasurePreserving (stored N β) P (P.map (stored N β)) := ⟨Cell.stored_meas h,rfl⟩
  refine patch_tsum (hg.prod hg) A hA (fun i => A ∩ C i) (fun i => hA.inter (hc i).1)
    (fun _ => inter_subset_left) ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (good_half_ae h),
    Measure.quasiMeasurePreserving_snd.ae (good_half_ae h)] with w hx hy i j hi hj
  obtain ⟨p,hp,hd⟩ := ((hc i).2 _ (hx.axis hy)).mp hi.2
  obtain ⟨q,hq,he⟩ := ((hc j).2 _ (hx.axis hy)).mp hj.2
  exact trace_unique (chosen_slab hp) (chosen_slab hq) (chosen_sites hp hq)
    (fun j => (trace_inside hL ht j).trans (inner_band ha hT)) hd he

end TetrominoDeposition.Shells.Selected
