/-
Le Chen. T:sh-order, I4a, following SQ1 Q4e. Spatial stationarity of the bond
differences. Book, Chapter 20. Adapted from Sh/Scales/PairBonds.lean for the upright bar (move
reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightScales.PairMean
public import TetrominoDeposition.Sh.UprightScales.PairProfile

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.UprightScales.Compare

open Graphical
open Cell (initialWindow)

universe u

open TetrominoDeposition.Sh.UprightScales.Path Ages.Diagram

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {T t r s : Time} {v B w C c z σ D h a b : ℝ}
open Speed Ages

variable {g : ℝ → ℝ} {L A f : Time → ℝ} {ν : Measure (Profile ℝ)} {cap : ℝ}

def delta (N : Ω → Counts) (t : Time) (i : ℤ) (p : Profile ℝ × Ω) :=
  |U N t (i+1) p - U N t i p|

def readDelta (t : Time) (X : Profile ℝ × AnchorField) :=
  |(observed t 1 X - flat t 1 X.2) - (observed t 0 X - flat t 0 X.2)|

lemma read_shift {n : Counts} (hn : good n) (p : Profile ℝ) (i : ℤ) (t : Time) :
    readDelta t (repin (shift i p), shift i (anchorField (3/4) n)) =
      |(run (3/4) n full 0 p t (i+1) - score (3/4) n full (i+1) (initialWindow t) .output 0) -
        (run (3/4) n full 0 p t i - score (3/4) n full i (initialWindow t) .output 0)| := by
  unfold readDelta
  rw [observed_eq hn,observed_eq hn,zero_add,add_comm 1]
  simp only [flat,shift,anchorField,zero_add,add_comm 1 i]
  congr 1
  ring

lemma delta_law (I : AnchorLayer.{u}) (V : Model.{u} g L ν) (H : Clocks P N)
    (t : Time) (i : ℤ) :
    IdentDistrib (delta N t i) (delta N t 0) (ν.prod P) (ν.prod P) := by
  have := V.attains.1
  have hm : Measurable (readDelta t) := by
    unfold readDelta
    exact continuous_abs.measurable.comp (((observed_m _ _).sub
      ((flat_m _ _).comp measurable_snd)).sub
        ((observed_m _ _).sub ((flat_m _ _).comp measurable_snd)))
  have he (j : ℤ) : IdentDistrib (delta N t j) (readDelta t ∘ Prod.map id (field N))
      (ν.prod P) (ν.prod P) := by
    have hp := V.attains.2.2.1 j
    have hi := (fields I H).2.1 j
    have hid : AEMeasurable (id : Profile ℝ → Profile ℝ) ν := measurable_id.aemeasurable
    have h : IdentDistrib (Prod.map (fun p => repin (shift j p))
        (fun ω => shift j (field N ω))) (Prod.map id (field N)) (ν.prod P) (ν.prod P) := by
      refine ⟨hp.aemeasurable.prodMap hi.aemeasurable_fst,hid.prodMap hi.aemeasurable_snd,?_⟩
      rw [← Measure.map_prod_map_of_aemeasurable _ _ hp.aemeasurable hi.aemeasurable_fst,
        ← Measure.map_prod_map_of_aemeasurable _ _ hid hi.aemeasurable_snd,hp.map_eq,
        hi.map_eq,Measure.map_id]
    have hl := h.comp hm
    refine (IdentDistrib.of_ae_eq hl.aemeasurable_fst ?_).symm.trans hl
    have hg : ∀ᵐ p ∂ν.prod P, good (N p.2) :=
      Measure.quasiMeasurePreserving_snd.ae (fields I H).1
    filter_upwards [hg] with p hn using read_shift hn p.1 j t
  exact (he i).trans (he 0).symm

lemma delta_eq (I : AnchorLayer.{u}) [IsProbabilityMeasure ν] (H : Clocks P N) (t : Time) :
    ∀ᵐ p ∂ν.prod P, delta N t 0 p =
      |grad (run (3/4) (N p.2) full 0 p.1 t) 0 - Upright.Equilibrium.bond N t 0 0 p.2| := by
  have hg : ∀ᵐ p ∂ν.prod P, good (N p.2) :=
    Measure.quasiMeasurePreserving_snd.ae (fields I H).1
  filter_upwards [hg] with p hn
  simp only [delta,U,Y,flatAt,Upright.field,Upright.Equilibrium.bond,grad,xi,zero_mul,flat_score_eq_run hn,
    Pi.zero_def]
  congr 1
  ring

lemma delta_int (I : Inputs.{u}) (V : Model.{u} g L ν) (H : Clocks P N) (t : Time) (i : ℤ) :
    Integrable (delta N t i) (ν.prod P) :=
  ((data I V H t (i+1)).2.2.2.2.1.sub (data I V H t i).2.2.2.2.1).abs

end TetrominoDeposition.Sh.UprightScales.Compare
