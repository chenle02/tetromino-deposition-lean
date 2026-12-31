/-
Le Chen. P:sh-chord B2. The tilted winner is selected measurably at every translated output.
Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.ChordEdge.Joining.Offers
public import TetrominoDeposition.Sh.ChordEdge.Near.Selector

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.ChordEdge.Joining

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark} [IsProbabilityMeasure μ]
  {r T v M D C L c p σ ρ b ε η d δ A H u a : ℝ} {k : ℕ} {t : Time}

open Near

def win (μ : Measure Mark) (N : Ω → Counts) (B : Ω → Marks) (r u : ℝ) :=
  readChoice (tilted (chordTime μ r) u) (chordTime μ r) 0 N B

def move (μ : Measure Mark) (N : Ω → Counts) (B : Ω → Marks) (r u : ℝ) (ω : Ω) :=
  ((win μ N B r u ω).1 : ℝ)

def loss (μ : Measure Mark) (N : Ω → Counts) (B : Ω → Marks) (v r u : ℝ) (ω : Ω) :=
  max (r*v - (win μ N B r u ω).2) 0

omit [IsProbabilityMeasure P] [IsProbabilityMeasure μ] [MeasurableSpace Ω] in
lemma win_spec {ω : Ω} (hn : good (N ω)) (hd : exactDepth (N ω))
    (B : Ω → Marks) (μ : Measure Mark) (r u : ℝ) :
    let z := win μ N B r u ω
    passage (N ω) (B ω) 0 (chordTime μ r) z.1 0 = ↑z.2 ∧
      (z.2 : ℝ) + u * move μ N B r u ω = chordScore μ N B r u 0 ω := by
  obtain ⟨hq,he⟩ := tilted_spec hn hd (B ω) (chordTime μ r) u 0
  rw [zero_add] at hq
  exact ⟨hq,he⟩

omit [IsProbabilityMeasure μ] in
lemma distrib (h : Inputs μ P N B) (r u : ℝ) (y : ℤ) :
    let t := chordTime μ r
    IdentDistrib (readChoice (tilted t u) t y N B) (win μ N B r u) P P := by
  let t := chordTime μ r
  exact ((catalogue_input_shift h y).trans (catalogue_input_shift h 0).symm).comp
    ((measurable_tilted t u).comp (atCut_meas t))

omit [IsProbabilityMeasure μ] in
lemma choice (h : Inputs μ P N B) {drift : ℝ → Prop}
    (hi : Integrable (move μ N B r u) P)
    (hj : Integrable (fun ω => (move μ N B r u ω)^2) P)
    (hl : Integrable (loss μ N B v r u) P)
    (ha : drift (∫ ω, move μ N B r u ω ∂P))
    (hb : (∫ ω, (move μ N B r u ω)^2 ∂P) ≤ C*r^2)
    (hc : (∫ ω, loss μ N B v r u ω ∂P) ≤ C*M) :
    Choice μ P N B v M r C drift := by
  let t := chordTime μ r
  refine ⟨tilted t u, measurable_tilted t u,?_⟩
  intro y
  have hz := distrib h r u y
  have hx := hz.comp (measurable_of_countable (fun z : ℤ × ℤ => (z.1:ℝ)))
  have hx' := hz.comp (measurable_of_countable (fun z : ℤ × ℤ => (z.1:ℝ)^2))
  have hy := hz.comp (measurable_of_countable (fun z : ℤ × ℤ => max (r*v - z.2) 0))
  refine ⟨?_,hx.integrable_iff.mpr hi,hx'.integrable_iff.mpr hj,hy.integrable_iff.mpr hl,
    ?_,hx'.integral_eq.trans_le hb,hy.integral_eq.trans_le hc⟩
  · filter_upwards [search_event h.1] with ω hw
    exact (tilted_spec hw.1 hw.2 (B ω) t u y).1
  · exact (congrArg drift hx.integral_eq).mpr ha

end TetrominoDeposition.Sh.ChordEdge.Joining
