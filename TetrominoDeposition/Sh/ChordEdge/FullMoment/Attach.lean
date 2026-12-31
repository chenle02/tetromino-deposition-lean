/-
Le Chen. P:sh-chord B5. Connecting any high site to the same deterministic output. Book,
Chapter 20.
-/
module

public import TetrominoDeposition.Sh.ChordEdge.FullMoment.Box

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

/-- A high score in the old record and a connection in the fresh record
at the same site. The union is countable. -/
def linked (t t' : Time) (D L : ℝ) : Set (Catalogue × Catalogue) :=
  {p | ∃ y : ℤ, D ≤ Trial.flat t y p.1 ∧ p.2 ∈ Trial.offer t' y L}

lemma linked_meas (t t' : Time) (D L : ℝ) : MeasurableSet (linked t t' D L) := by
  simp only [linked,ofPred_exists]
  exact MeasurableSet.iUnion fun y =>
    (measurableSet_le measurable_const ((Trial.flat_meas t y).comp measurable_fst)).inter
      ((Trial.offer_meas t' y L).preimage measurable_snd)

lemma prob_offer (hc : Inputs μ P N B) {y : ℤ}
    (hj : AtLeast P (1-1/2) fun ω => ∃ q : ℤ, passage (N ω) (B ω) 0 t y 0 = ↑q ∧ L ≤ q) :
    1/2 ≤ P.real {ω | recordOf N B ω ∈ Trial.offer t y L} := by
  obtain ⟨E,_,hE,h⟩ := hj
  rw [show (1:ℝ)-1/2 = 1/2 by norm_num] at hE
  refine hE.trans (prob_mono ?_)
  filter_upwards [search_event hc.1] with ω hw hω
  exact (Trial.offer_iff hw.1).mpr (h ω hω)

/-- D. Appending a short independent window detects a high old score by a single terminal score.
The estimate is for one translated box. -/
theorem attach (hc : Inputs μ P N B) (t t' : Time) {i : ℤ} (ha : 0 < a)
    (hj : ∀ y : ℤ, |(y:ℝ)-i| ≤ n → AtLeast P (1-1/2) fun ω =>
      ∃ q : ℤ, passage (N ω) (B ω) 0 t' y 0 = ↑q ∧ L ≤ q) :
    P.real {ω | a ≤ cap t H n i (recordOf N B ω)} ≤
      2 * P.real {ω | a+H+L ≤ scoreFromZero N B .output 0 0 (t+t') ω} := by
  let f := atCut t ∘ recordOf N B
  let S := linked t t' (a+H) L
  let E := {ω | a ≤ cap t H n i (f ω)}
  have hm : Measurable f := (atCut_meas t).comp (record_meas hc)
  have he : MeasurableSet E := measurableSet_le measurable_const ((cap_meas _ _ _ _).comp hm)
  have hs : MeasurableSet S := linked_meas _ _ _ _
  have hh := hs.preimage (hm.prodMap (record_meas hc))
  have lo : P.real E ≤ 2*(P.prod P).real (Prod.map f (recordOf N B) ⁻¹' S) := by
    apply half_prod he hh
    intro ω hω
    obtain ⟨y,hy,hx⟩ := cap_high ha (show a ≤ cap t H n i (f ω) from hω)
    refine (prob_offer hc (hj y hy)).trans (measureReal_mono ?_ (measure_ne_top _ _))
    exact fun _ h => ⟨y,le_sub_iff_add_le.mp hx,h⟩
  refine (tail_eq (cap_past hc t H n i) a).symm.trans_le ?_
  refine lo.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  have heq := (Trial.law hc t).measure_mem_eq hs
  change P _ = (P.prod P) (Prod.map f (recordOf N B) ⁻¹' S) at heq
  rw [measureReal_def,← heq]
  apply prob_mono
  filter_upwards [search_event hc.1] with ω hw hω
  obtain ⟨y,hy,hq⟩ := hω
  change a+H ≤ Trial.flat t y (atCut t (N ω,B ω)) at hy
  obtain ⟨q,hq',hl⟩ := Trial.offer_resume (a := t) (b := B ω) hw.1 hq
  exact (add_le_add hy hl).trans (Trial.old_join hw.1 hw.2 hq')

end TetrominoDeposition.Sh.ChordEdge.FullMoment
