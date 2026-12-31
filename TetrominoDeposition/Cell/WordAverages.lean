/-
Le Chen. The expected gain from increasing the separation by one. Book, Chapters 13 and 14.
As credited in Chapter 13, the idea of competing sources came from the Hexagon preprint on planar
first-passage percolation contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.MeanHinge
public import TetrominoDeposition.Cell.GrowBoxes
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

open scoped Topology

variable {n : Counts} {Y : Pair} {h : Profile ℝ} {p : Race}
  {i j y d : ℤ} {u a b r : ℝ} {t : Time} {B : Bits} {J : List Key}
  {Λ Γ : Finset ℤ} {w W : List Letter}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}
def fullBox (t : Time) (q : ℕ) (n : Counts) (B : Bits) :=
  raw (-q : ℤ) (2*q+2) n B t

def baseBox (t : Time) (q : ℕ) (n : Counts) (B : Bits) :=
  keepOrdinary (supplied (-q : ℤ) (2*q+2) n B t)

lemma baseBox_meas (h : MarkedClocks α P N M) (t : Time) (q : ℕ) (F : List Letter → ℝ) :
    AEMeasurable (fun ω => F (baseBox t q (N ω) (M ω))) P := by
  let d : ℤ := -q
  let L : ℕ := 2*q+2
  let keep := fun w : List Letter => w.filter fun z => decide (z.1 < d+L-1)
  have m := (supplied_law h d L (runPair 1 0 0) t (fun w => F (keep w))).aemeasurable_snd
  simp only [baseBox,supplied,ordinary_sublist]
  exact m

lemma price_avg (h : MarkedClocks α P N M) (t : Time) (y : ℤ) (u b : ℝ)
    (V : ℕ → Counts → Bits → List Letter)
    (hm : ∀ q, AEMeasurable (fun ω => priced y u b (V q (N ω) (M ω))) P)
    (hr : ∀ q n, regular n → ∀ B, ∃ a c, readsOn a c n B t (V q n B))
    (he : ∀ n, good n → ∀ B, ∀ᶠ q in atTop, priced y u b (V q n B) = fullPrice y u b t n B) :
    let F := fun q ω => priced y u b (V q (N ω) (M ω))
    (∀ q, Integrable (F q) P) ∧
      Tendsto (fun q => ∫ ω, F q ω ∂P) atTop
        (𝓝 (∫ ω, fullPrice y u b t (N ω) (M ω) ∂P)) := by
  let F := fun q ω => priced y u b (V q (N ω) (M ω))
  have hi := full_int h t y u b
  have hb q : ∀ᵐ ω ∂P, ‖F q ω‖ ≤ fullPrice y u b t (N ω) (M ω) := by
    filter_upwards [search_event h.1] with ω hw
    obtain ⟨a,c,g⟩ := hr q _ hw.1.1 (M ω)
    rw [Real.norm_of_nonneg (price_nonneg _ _ _ _ : 0 ≤ F q ω)]
    exact g.price_le hw.1 y u b
  refine ⟨fun q => hi.mono' (hm q).aestronglyMeasurable (hb q),?_⟩
  apply tendsto_integral_of_dominated_convergence _ (fun q => (hm q).aestronglyMeasurable) hi hb
  filter_upwards [search_event h.1] with ω hw
  exact tendsto_const_nhds.congr' ((he _ hw.1 (M ω)).mono fun _ e => e.symm)

end Competition

end TetrominoDeposition.Cell
