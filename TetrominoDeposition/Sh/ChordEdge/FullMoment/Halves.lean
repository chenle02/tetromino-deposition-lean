/-
Le Chen. P:sh-chord B5. Two independent box excesses and two independent winner deficits.
Book, Chapter 20.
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

/-- Upper estimate for length 2r, on the event controlling all cut sites. -/
def topSum (μ : Measure Mark) (v r : ℝ) (R : Catalogue) :=
  let t := chordTime μ r
  cap t (r*v) ⌊6*r⌋₊ 0 (atCut t R) + cap t (r*v) ⌊2*r⌋₊ 0 (resumeAt t R)

lemma top_pos (μ : Measure Mark) (v r : ℝ) (R : Catalogue) : 0 ≤ topSum μ v r R :=
  add_nonneg (cap_pos _ _ _ _ _) (cap_pos _ _ _ _ _)

lemma top_law (hc : Inputs μ P N B) (v r : ℝ) :
    let t := chordTime μ r
    IdentDistrib (topSum μ v r ∘ recordOf N B)
      (fun p : Ω × Ω => cap t (r*v) ⌊6*r⌋₊ 0 (recordOf N B p.1) +
        cap t (r*v) ⌊2*r⌋₊ 0 (recordOf N B p.2)) P (P.prod P) := by
  let t := chordTime μ r
  exact selected_sum hc t (F := fun _ => cap t (r*v) ⌊6*r⌋₊ 0)
    (G := cap t (r*v) ⌊2*r⌋₊ 0) (i := fun _ => 0)
    (fun _ => cap_meas _ _ _ _) (cap_meas _ _ _ _) measurable_const
    (fun _ => cap_past hc _ _ _ _)

def short (t : Time) (L : ℝ) (i : ℤ) (R : Catalogue) := max (L - Trial.flat t i R) 0

lemma short_meas (t : Time) (L : ℝ) (i : ℤ) : Measurable (short t L i) :=
  (measurable_const.sub (Trial.flat_meas t i)).max measurable_const

lemma short_law (hc : Inputs μ P N B) (v r : ℝ) :
    IdentDistrib (short (chordTime μ r) (r*v) 0 ∘ recordOf N B) (Y μ N B v r) P P := by
  refine IdentDistrib.of_ae_eq ((short_meas _ _ _).comp (record_meas hc)).aemeasurable ?_
  filter_upwards [search_event hc.1] with ω hw
  simp only [comp_apply,recordOf,short,Trial.flat,scores_eq hw.1 hw.2]
  rfl

lemma short_old (hc : Inputs μ P N B) (t : Time) (L : ℝ) (i : ℤ) :
    IdentDistrib (short t L i ∘ atCut t ∘ recordOf N B) (short t L 0 ∘ recordOf N B) P P := by
  have h := (same_score hc .output 0 t i).comp
    ((measurable_const.sub measurable_id).max measurable_const :
      Measurable (fun x : ℝ => max (L-x) 0))
  refine (IdentDistrib.of_ae_eq h.aemeasurable_fst ?_).symm.trans
    (h.trans (IdentDistrib.of_ae_eq h.aemeasurable_snd ?_))
  · filter_upwards [search_event hc.1] with ω hw
    simp only [comp_apply,recordOf,short,Trial.flat_past hw.1 hw.2]
    rfl
  · filter_upwards [search_event hc.1] with ω hw
    simp only [comp_apply,recordOf,short,Trial.flat,scores_eq hw.1 hw.2]
    rfl

/-- Follow the later flat winner backwards to read the old shortfall. -/
def lowSum (μ : Measure Mark) (v r : ℝ) (R : Catalogue) :=
  let t := chordTime μ r
  let H := resumeAt t R
  short t (r*v) (Trial.start t H) (atCut t R) + short t (r*v) 0 H

lemma low_law (hc : Inputs μ P N B) (v r : ℝ) :
    let t := chordTime μ r
    IdentDistrib (lowSum μ v r ∘ recordOf N B)
      (fun p : Ω × Ω => short t (r*v) 0 (recordOf N B p.1) +
        short t (r*v) 0 (recordOf N B p.2)) P (P.prod P) := by
  let t := chordTime μ r
  have hi : Measurable (Trial.start t) := ((observe_meas .output 0 t 0).comp scores_meas).snd
  exact selected_sum hc t (short_meas t (r*v)) (short_meas t (r*v) 0) hi
    (short_old hc t (r*v))

lemma low_le (hμ : 0 < chordClock μ) (hc : Inputs μ P N B) (hr : 0 ≤ r) (v : ℝ) :
    Y μ N B v (r+r) ≤ᵐ[P] lowSum μ v r ∘ recordOf N B := by
  filter_upwards [search_event hc.1] with ω hw
  let t := chordTime μ r
  have he := Trial.old_winner (b := B ω) hw.1 hw.2 t t
  simp only [Y,chordScore,scoreFromZero,TwoOutputs.age_time hμ hr hr,comp_apply,
    recordOf,lowSum,short]
  refine max_le ?_ (add_nonneg (le_max_right _ _) (le_max_right _ _))
  exact le_trans (by dsimp only [t] at he; linarith only [he])
    (add_le_add (le_max_left _ _) (le_max_left _ _))

end TetrominoDeposition.Sh.ChordEdge.FullMoment
