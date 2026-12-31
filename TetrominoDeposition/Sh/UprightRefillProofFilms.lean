/-
Le Chen. T:sh-order, I13 R2. L:sh-i13. Realize the two-sided clocks on films before
moving the time origin. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightRefillTarget
public import TetrominoDeposition.Sh.Anchor.Base
public import TetrominoDeposition.Cell.Bits
public import TetrominoDeposition.Cell.FilmModel
public import TetrominoDeposition.Mix.ZeroTails.Box
public import TetrominoDeposition.Graphical.Depth
public import TetrominoDeposition.Exchange.OptionsFilmSwap
public import TetrominoDeposition.Exchange.CutsCarry
public import TetrominoDeposition.Ring.Join.Coins

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function ProbabilityTheory
open scoped NNReal ENNReal Classical Topology

namespace TetrominoDeposition.Sh.Upright.Refill.Films

open Graphical Shells Anchor Exchange Cuts CuttingPlanarity
open Shells.Variables (Scales radius)
universe u v
open Cell (AxisZ Copies RecordZ)
open Cell.Chord (Film frames flags)
open Exchange.Moments (Rel)
open Shells.Variables (Readers sampled)
variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {μ : Measure Film} [IsProbabilityMeasure μ]

abbrev Pair := Film × Film

def read : Pair → AxisZ := Prod.map half half

def law (μ : Measure Film) := (μ.map half).prod (μ.map half)

lemma read_law (hm : MarkedClocks 1 μ frames flags) :
    MeasurePreserving read (μ.prod μ) (law μ) := Exchange.sample_law hm

lemma film_regular (hm : MarkedClocks 1 μ frames flags) :
    ∀ᵐ f ∂μ, good (frames f) ∧ flags f = full := by
  filter_upwards [(depth_and_good hm.1).2,(Cell.endpoints hm).2 rfl] with f hf he
  exact ⟨hf,funext he⟩

/-- Only the past half is prescribed. In particular the axis has no extra ring at zero. -/
def Sees (s : ℝ) (z : ℤ) (n : Counts) (X : AxisZ) : Prop :=
  ∀ (t : ℝ), t ≤ 0 → ∀ i e, Launch X (t+s) (i,e) ↔ Launch (Anchor.axis n) t (i+z,e)

lemma read_past {p : Pair} (hf : flags p.2 = full) {t : ℝ} (ht : t ≤ 0) (i : ℤ) (e : Bool) :
    Launch (read p) t (i,e) ↔ Launch (Anchor.axis (frames p.2)) t (i,e) := by
  simp only [Launch,ite_eq_right (not_lt.mpr ht),read,Prod.map_snd,half,Cell.stored,
    comp_apply,Cell.clocksOf,hf,Anchor.axis]

lemma change (hm : MarkedClocks 1 μ frames flags) (s : ℝ) (z : ℤ) :
    ∃ f : Pair → Pair, MeasurePreserving f (μ.prod μ) (μ.prod μ) ∧
      ∀ᵐ p ∂μ.prod μ, Rel s z (read p) (read (f p)) := by
  obtain ⟨f,hf,he⟩ := film_shift hm (-s) z
  refine ⟨f,hf,?_⟩
  filter_upwards [he] with p hp t i e
  have h := hp.2 (t+s) i e
  rw [add_neg_cancel_right] at h
  exact h

lemma realize (hc : Clocks P N) (hm : MarkedClocks 1 μ frames flags) (s : ℝ) (z : ℤ) :
    ∃ f : Ω × Ω → Pair, MeasurePreserving f (P.prod P) (μ.prod μ) ∧
      ∀ᵐ x ∂P.prod P, good (N x.2) ∧ Sees s z (N x.2) (read (f x)) := by
  obtain ⟨u,hu,he⟩ := Cell.Chord.onto_model (Mix.ZeroTails.all_sticky hc) hm
  obtain ⟨f,hf,ht⟩ := change hm s z
  refine ⟨_,hf.comp (hu.prod hu),?_⟩
  filter_upwards [(hu.prod hu).quasiMeasurePreserving.ae ht,
    Measure.quasiMeasurePreserving_snd.ae he,
    Measure.quasiMeasurePreserving_snd.ae (depth_and_good hc).2,
    (hu.prod hu).quasiMeasurePreserving.ae
      (Measure.quasiMeasurePreserving_snd.ae (film_regular hm))] with x hx ho hg hr
  have h : frames (u x.2) = N x.2 := congrArg Prod.fst ho
  refine ⟨hg,fun t ht i e => (hx t i e).trans ?_⟩
  rw [← h]
  exact read_past (p := Prod.map u u x) hr.2 ht _ _

end TetrominoDeposition.Sh.Upright.Refill.Films
