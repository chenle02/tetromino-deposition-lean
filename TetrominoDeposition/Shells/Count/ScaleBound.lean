/-
Le Chen. Multiplicity and attainment on the original product space. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Count.ScaleEffect

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped ENNReal NNReal Topology

namespace TetrominoDeposition.Shells.Count

open Cell (AxisZ Tag)
universe u

variable {v N r B W C ξ K : ℝ} {p D : ℕ} {G G' : Centre → Set AxisZ}
  {I : Type} [Fintype I] {z : I → Centre} {i : I}

variable {Ω Y : Type u} [MeasurableSpace Ω] [MeasurableSpace Y]
  {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → AxisZ} {μ : Measure AxisZ}
  {ν : Measure Y} [IsProbabilityMeasure ν] {a : AxisZ × Y → Rewards}
  {E E' F : Centre → Set (AxisZ × Y)}

lemma scale_after_bound (ho : Insertion.Original P f μ)
    (hC : 10 ≤ C) (hr : 0 < r) (hw : 2 ≤ W) (hp : Packed N r W D z)
    (hf : ScaleAfter N r B W C a F) :
    ∀ᵐ w ∂μ.prod ν, (∑ j, (F (z j)).indicator (fun _ => (1:ℝ≥0∞)) w) ≤ packCount C D := by
  have hm : Measurable (fun w => ∑ j, (F (z j)).indicator (fun _ => (1:ℝ≥0∞)) w) :=
    Finset.measurable_fun_sum _ fun j _ => measurable_const.indicator (hf _).1
  have h := ho.pres.prod (MeasurePreserving.id ν)
  rw [← h.map_eq]
  refine (ae_map_iff h.measurable.aemeasurable
    (measurableSet_le hm measurable_const)).mpr ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ho.regular] with w hx
  exact after_sum hC hr hw hp (f w.1) (a (f w.1,w.2))
    (w := (f w.1,w.2)) (F := F) (fun j => ((hf (z j)).2 _ hx).mp)

omit [IsProbabilityMeasure P] [IsProbabilityMeasure ν] in
lemma scale_attained {T : Set (AxisZ × Y)} (ho : Insertion.Original P f μ)
    (ht : ∀ w, RegularAxis w.1 → (w ∈ T ↔ Reached N w.1 (a w)))
    (h : ∀ᵐ w ∂P.prod ν, Reached N (f w.1) (a (f w.1,w.2))) :
    ∀ᵐ w ∂P.prod ν, (f w.1,w.2) ∈ T := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ho.regular,h] with w hx hw
  exact (ht _ hx).mpr hw

end TetrominoDeposition.Shells.Count
