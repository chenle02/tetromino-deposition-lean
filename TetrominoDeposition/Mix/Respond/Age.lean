/-
Le Chen. L:mix-curvature: one age of one diagram, as an abstract record.
A profile X is raised to the greatest offer X i + q over a random set of starts i with rewards
q. The proof uses the clocks only through this record, so its constants cannot depend on the
fraction. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.ResponseTarget
public import TetrominoDeposition.Endgame.CurvatureLower

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Mix.Respond

open Graphical (Profile)
open Endgame (deltaWalk)
open Endgame.Curvature (squareInc)

def offer (X : Profile ℝ) (p : ℤ × ℝ) : ℝ := X p.1 + p.2

/-- The set of starts with their rewards, the greatest offer, the greatest offer from the starts
within r of zero, the mean reward and the unit b of height. The unit of space is b². -/
structure Age (Ω : Type*) where
  offers : Ω → Set (ℤ × ℝ)
  top : Ω → Profile ℝ → ℝ
  near : ℕ → Ω → Profile ℝ → ℝ
  mean : ℝ
  b : ℝ

namespace Age

variable {Ω : Type*} (D : Age Ω)

def Good (ω : Ω) : Prop :=
  (∀ X, IsGreatest (offer X '' D.offers ω) (D.top ω X)) ∧
  ∀ (r : ℕ) X, IsGreatest (offer X '' {p ∈ D.offers ω | |p.1| ≤ (r:ℤ)}) (D.near r ω X)

def gain (w : Ω × Profile ℝ) : ℝ := D.top w.1 w.2 - D.mean - w.2 0

def tilt (p : ℝ) (w : Ω × Profile ℝ) : ℝ := D.top w.1 (fun i => w.2 i + p * (i:ℝ)) - D.mean

/-- Some greatest offer comes from a start farther than r. -/
def far (r : ℕ) : Set (Ω × Profile ℝ) :=
  {w | ∃ p ∈ D.offers w.1, offer w.2 p = D.top w.1 w.2 ∧ ¬ |p.1| ≤ (r:ℤ)}

variable [MeasurableSpace Ω]

def slopeMean (P : Measure Ω) (ν : Gaussian.Law) (p : ℝ) : ℝ := ∫ w, D.tilt p w ∂P.prod ν

def response (P : Measure Ω) (ν : Gaussian.Law) : ℝ := deriv (deriv (D.slopeMean P ν)) 0

def gainCov (P : Measure Ω) (ν : Gaussian.Law) (r : ℕ) : ℝ :=
  covariance D.gain (squareInc r) (P.prod ν)

end Age

variable {Ω : Type*} [MeasurableSpace Ω]

/-- N is at least the distance of every start, and has all exponential moments. -/
structure Covers (P : Measure Ω) (D : Age Ω) (N : Ω → ℕ) : Prop where
  meas : Measurable N
  exp : ∀ z : ℝ, Integrable (fun w => Real.exp (z * N w)) P
  covers : ∀ᵐ w ∂P, D.Good w ∧ 0 < N w ∧ ∀ p ∈ D.offers w, |p.1| ≤ (N w : ℤ)

/-- All that is used of the clocks. -/
structure Age.Fit (D : Age Ω) (P : Measure Ω) : Prop where
  top_meas : Measurable fun w : Ω × Profile ℝ => D.top w.1 w.2
  near_meas : ∀ r, Measurable fun w : Ω × Profile ℝ => D.near r w.1 w.2
  reach : ∃ N : Ω → ℕ, Covers P D N

variable {P : Measure Ω} {D : Age Ω}

lemma Age.Fit.good (h : D.Fit P) : ∀ᵐ ω ∂P, D.Good ω := by
  obtain ⟨N, hN⟩ := h.reach
  exact hN.covers.mono fun _ h => h.1

lemma Age.Fit.good_pair (h : D.Fit P) (ν : Gaussian.Law) : ∀ᵐ w ∂P.prod ν, D.Good w.1 :=
  Measure.quasiMeasurePreserving_fst.ae h.good

lemma Age.Fit.gain_meas (h : D.Fit P) : Measurable D.gain :=
  (h.top_meas.sub measurable_const).sub measurable_snd.eval

lemma Age.Fit.moved_meas (h : D.Fit P) {f : Profile ℝ → Profile ℝ} (hf : Measurable f) :
    Measurable fun w : Ω × Profile ℝ => D.top w.1 (f w.2) :=
  h.top_meas.comp (measurable_fst.prodMk (hf.comp measurable_snd))

omit [MeasurableSpace Ω] in
lemma near_le {ω : Ω} (h : D.Good ω) (r : ℕ) (X : Profile ℝ) : D.near r ω X ≤ D.top ω X := by
  obtain ⟨p, ⟨hp, -⟩, he⟩ := (h.2 r X).1
  exact he ▸ (h.1 X).2 (mem_image_of_mem _ hp)

omit [MeasurableSpace Ω] in
lemma near_eq {w : Ω × Profile ℝ} (h : D.Good w.1) {r : ℕ} (hn : w ∉ D.far r) :
    D.near r w.1 w.2 = D.top w.1 w.2 := by
  refine (near_le h r _).antisymm ?_
  obtain ⟨p, hp, he⟩ := (h.1 w.2).1
  have hr : |p.1| ≤ (r:ℤ) := Classical.byContradiction fun hr => hn ⟨p, hp, he, hr⟩
  exact he ▸ (h.2 r w.2).2 (mem_image_of_mem _ ⟨hp, hr⟩)

end TetrominoDeposition.Mix.Respond
