/-
Le Chen. P:sh-chord B2. Transfer the film estimate and take the exact passage value. Adapted
from Cell/Edge/Joining. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.ChordEdge.Joining.Stop
public import TetrominoDeposition.Sh.ChordEdge.Joining.Totals

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.ChordEdge.Joining

open Graphical Cell

open Link.MarkReplace
open Filter
open Edge (lev lev_coe nnJ nnJ_ge nn_lev)
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark}
  {ρ : Measure Film} [IsProbabilityMeasure ρ] {g : Ω → Film}
  {r T v M C δ ε η d a H l₀ : ℝ} {J i I : ℕ} {t : Time}

lemma transport (hc : Inputs μ ρ frames labels) (hg : MeasurePreserving g P ρ)
    (htape : ∀ᵐ ω ∂P, tape (g ω) = (N ω,B ω)) (hη : 0 < η)
    {Bad : Set Film} (hb : ρ Bad ≤ ENNReal.ofReal η) (x : ℤ) (w : ℝ) (t : Time)
    (hp : ∀ f, readyFilm f → f ∉ Bad → ∃ q : ℤ,
      (q:WithBot ℤ) ≤ passage (frames f) f.val.2 0 t x 0 ∧ w ≤ q) :
    AtLeast P (1-η) fun ω =>
      ∃ q : ℤ, passage (N ω) (B ω) 0 t x 0 = ↑q ∧ w ≤ q := by
  refine AtLeast.of_outer (S:=g ⁻¹' Bad) ?_ ?_
  · rw [sub_sub_cancel]
    have hle : P (g ⁻¹' Bad) ≤ ρ Bad := by
      refine (measure_mono (Set.preimage_mono (subset_toMeasurable ρ Bad))).trans ?_
      rw [hg.measure_preimage (measurableSet_toMeasurable _ _).nullMeasurableSet,
        measure_toMeasurable]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hle.trans hb)).trans_eq
      (ENNReal.toReal_ofReal hη.le)
  filter_upwards [Boxes.on_model hc hg htape] with ω hω
  intro hn
  obtain ⟨q,hq,hu⟩ := hp (g ω) hω.1 hn
  obtain ⟨q',he,_⟩ := optimal_weight hω.1.1 zero_le
    (ne_bot_of_gt ((WithBot.bot_lt_coe q).trans_le hq))
  rw [he,WithBot.coe_le_coe] at hq
  rw [← hω.2.1,← hω.2.2]
  exact ⟨q',he,hu.trans (Int.cast_le.mpr hq)⟩

omit [IsProbabilityMeasure ρ] in
lemma settle (hμ : 0 < chordClock μ) {F : Time → Kit}
    (hf : ∀ l : Time, Rules μ l (F l)) (hJ : 0 < J)
    {x q : ℤ} {A S : ℝ}
    (hstop : left t I * (v+H) ≤ A*M)
    (hb : ((plan ρ F t J x (chordClock μ*v) d).tot I:ℝ)*(chordClock μ*v)
      - S*M + ((-⌊H*left t I⌋:ℤ):ℝ) ≤ q) :
    (t:ℝ)*v - (S+A)*M ≤ q := by
  let pl := plan ρ F t J x (chordClock μ*v) d
  have he := congrArg (fun s : Time => (s:ℝ))
    (timing (ρ:=ρ) (t:=t) (x:=x) (v:=chordClock μ*v) (d:=d) hμ hf hJ I)
  change ((chordTime μ (left t I) + pl.tot I:Time):ℝ) = (chordTime μ t:ℝ) at he
  rw [NNReal.coe_add,Boxes.duration hμ (left_nonneg _ _),
    Boxes.duration hμ (NNReal.coe_nonneg _)] at he
  field_simp at he
  have he' : (pl.tot I:ℝ)*(chordClock μ*v) = ((t:ℝ)-left t I)*v := by
    have hu : (pl.tot I:ℝ)*chordClock μ = (t:ℝ)-left t I := by linarith
    rw [← mul_assoc,hu]
  change (pl.tot I:ℝ)*(chordClock μ*v) - S*M + ((-⌊H*left t I⌋:ℤ):ℝ) ≤ q at hb
  rw [Int.cast_neg,he'] at hb
  linarith [Int.floor_le (H*left t I)]

end TetrominoDeposition.Sh.ChordEdge.Joining
