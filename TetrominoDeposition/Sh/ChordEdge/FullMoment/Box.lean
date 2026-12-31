/-
Le Chen. P:sh-chord B5. The positive excess in a translated interval of integer outputs. Book,
Chapter 20.
-/
module

public import TetrominoDeposition.Sh.ChordEdge.FullMoment.Cuts
public import TetrominoDeposition.Cell.Edge.MomentProb

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.ChordEdge.FullMoment

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark}
  {r T v M C L c q b ε η d δ A H u a s : ℝ} {n k m : ℕ} {t : Time}

open TwoOutputs

/-- A measurable score excess on the entire marked catalogue. -/
def cap (t : Time) (L : ℝ) (n : ℕ) (c : ℤ) (R : Catalogue) :=
  Edge.boxF 1 L n fun y => Trial.flat t (y+c) R

lemma cap_meas (t : Time) (L : ℝ) (n : ℕ) (c : ℤ) : Measurable (cap t L n c) :=
  (Edge.boxF_meas 1 L n).comp (Measurable.of_eval fun _ => Trial.flat_meas _ _)

lemma cap_pos (t : Time) (L : ℝ) (n : ℕ) (c : ℤ) (R : Catalogue) :
    0 ≤ cap t L n c R := Edge.boxF_nonneg _ _ _ _

lemma cap_le {i : ℤ} (hi : i ∈ Finset.Icc (-(n:ℤ)) n) (R : Catalogue) :
    Trial.flat t i R - L ≤ cap t L n 0 R := by
  have he := Edge.le_boxF (s := 1) (v := L) (g := fun y => Trial.flat t (y+0) R)
    (Edge.abs_le_of_mem_box hi)
  simpa only [cap,add_zero,NNReal.coe_one,one_mul] using he

lemma cap_high {R : Catalogue} {i : ℤ} (ha : 0 < a) (h : a ≤ cap t L n i R) :
    ∃ y : ℤ, |(y:ℝ)-i| ≤ n ∧ a ≤ Trial.flat t y R - L := by
  obtain ⟨x,hx,he⟩ := Finset.exists_mem_eq_sup' (Edge.box_nonempty' n)
    (fun z => max (Trial.flat t (z+i) R - (↑(1:Time):ℝ)*L) 0)
  refine ⟨x+i,by simpa using Edge.abs_le_of_mem_box hx,?_⟩
  rw [cap,Edge.boxF,he] at h
  simp only [NNReal.coe_one,one_mul] at h
  exact (le_max_iff.mp h).resolve_right (not_le_of_gt ha)

lemma cap_shift (hc : Inputs μ P N B) (t : Time) (L : ℝ) (n : ℕ) (c : ℤ) :
    IdentDistrib (cap t L n c ∘ recordOf N B) (cap t L n 0 ∘ recordOf N B) P P := by
  have h := (catalogue_input_shift hc c).comp (cap_meas t L n 0)
  refine (IdentDistrib.of_ae_eq h.aemeasurable_fst ?_).symm.trans h
  filter_upwards [search_event hc.1] with ω hw
  simp only [comp_apply,recordOf,cap,Trial.flat,add_zero,scores_shift hw.1 hw.2,
    scores_eq hw.1 hw.2,shift]

lemma cap_past (hc : Inputs μ P N B) (t : Time) (L : ℝ) (n : ℕ) (c : ℤ) :
    IdentDistrib (cap t L n c ∘ atCut t ∘ recordOf N B) (cap t L n c ∘ recordOf N B) P P := by
  refine IdentDistrib.of_ae_eq ((cap_meas t L n c).comp
    ((atCut_meas t).comp (record_meas hc))).aemeasurable ?_
  filter_upwards [search_event hc.1] with ω hw
  simp only [comp_apply,recordOf,cap,Trial.flat_past hw.1 hw.2]
  simp only [Trial.flat,scores_eq hw.1 hw.2,scores]

lemma cap_X (hc : Inputs μ P N B) (v r : ℝ) :
    IdentDistrib (cap (chordTime μ r) (r*v) ⌊r⌋₊ 0 ∘ recordOf N B) (X μ N B v r) P P := by
  refine IdentDistrib.of_ae_eq ((cap_meas _ _ _ _).comp (record_meas hc)).aemeasurable ?_
  filter_upwards [search_event hc.1] with ω hw
  simp only [comp_apply,recordOf,cap,Trial.flat,scores_eq hw.1 hw.2,scores,
    Edge.boxF,NNReal.coe_one,one_mul,add_zero]
  apply le_antisymm
  · exact Finset.sup'_le _ _ fun _ hy => Boxes.le_X hy ω
  · have : Nonempty (Boxes.sites r) := ⟨⟨0,Boxes.zero_site r⟩⟩
    exact ciSup_le fun y => Finset.le_sup' (fun z =>
      max (chordScore μ N B r 0 z ω - r*v) 0) y.property

lemma cap_cover (t : Time) (L : ℝ) (m n : ℕ) (R : Catalogue) :
    cap t L m 0 R ≤ (Finset.range (Edge.nbox m n)).sup' (Edge.nbox_ne m n)
      fun j => cap t L n (Edge.ctr m n j) R := by
  simpa only [cap,add_zero] using Edge.boxF_cover 1 L m n (fun y => Trial.flat t y R)

end TetrominoDeposition.Sh.ChordEdge.FullMoment
