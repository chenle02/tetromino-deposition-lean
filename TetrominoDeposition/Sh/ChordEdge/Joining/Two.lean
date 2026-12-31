/-
Le Chen. P:sh-chord B2. The two drift inequalities at a common scale. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.ChordEdge.Joining.Rule
public import TetrominoDeposition.Sh.ChordEdge.Joining.Slow
public import TetrominoDeposition.Sh.ChordEdge.Joining.Quick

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

lemma reach_small (hd : 0 < d) : ∀ᶠ r : ℝ in atTop, 4*Real.sqrt r ≤ d/16*r := by
  filter_upwards [eventually_ge_atTop ((64/d)^2)] with r hr
  have hs := Real.le_sqrt_of_sq_le hr
  have hh := mul_le_mul_of_nonneg_right ((div_le_iff₀ hd).mp hs) (Real.sqrt_nonneg r)
  have hsq := Real.sq_sqrt ((sq_nonneg _).trans hr)
  have hs' : d * (Real.sqrt r)^2 = d*r := by rw [hsq]
  linarith

lemma slower (hr : 0 < r) (he : 4*Real.sqrt r ≤ d/16*r)
    (hδ : 0 < δ) (hη : 0 < η) (hd : d = δ*η/32)
    (h₁ : ε ≤ δ/8) (h₂ : ε ≤ η/2) {x : ℝ}
    (hx : (-1 + (-1+δ/4-ε+1)*(η-ε))*r - 4*Real.sqrt r ≤ -1*x) :
    x ≤ (1-d)*r := by
  have hh : 2*d ≤ (-1+δ/4-ε+1)*(η-ε) := by
    rw [hd,show 2*(δ*η/32) = δ/8 * (η/2) by ring]
    exact mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
  have hp : 0 < d := by rw [hd]; positivity
  linarith [mul_le_mul_of_nonneg_right hh hr.le,mul_pos hp hr]

lemma faster (hr : 0 < r) (he : 4*Real.sqrt r ≤ d/16*r) (hd : 0 < d) {x : ℝ}
    (hx : (-1 + (1-d/16-d/64+1)*(1-d/64-d/64))*r - 4*Real.sqrt r ≤ 1*x) :
    (1-d/4)*r ≤ x := by
  have hh : 1 - d/4 + d/16 ≤ -1 + (1-d/16-d/64+1)*(1-d/64-d/64) := by nlinarith
  linarith [mul_le_mul_of_nonneg_right hh hr.le]

/-- The slack in the two drift inequalities absorbs the square-root losses
from the two ends of the reach. The same d and C work at every horizon. -/
theorem two (hμ : 0 < chordClock μ) (h : Inputs μ P N B) (hC : 0 < C)
    (hf : Sizes μ P N B (chordSpeed μ P N B 0))
    (hl : ListBounds μ P N B (chordSpeed μ P N B 0) D C)
    (ht : TiltTest μ P N B (chordSpeed μ P N B))
    (hb : FastBoxes μ P N B (chordSpeed μ P N B 0))
    (hs : IsChordSlope (chordSpeed μ P N B) p) (hp : p < 1) :
    ∃ d : ℝ, 0 < d ∧ d < 1 ∧ TwoChoices μ P N B (chordSpeed μ P N B 0) d := by
  obtain ⟨δ,H,η,hδ,hδ',hH,hη,hη',hslow⟩ := slow h hl ht hs hp hC
  let d := δ*η/32
  have hd : 0 < d := by unfold d; positivity
  have hd' : d < 1 := by unfold d; nlinarith
  have h₁ : d/64 ≤ δ/8 := by unfold d; nlinarith
  have h₂ : d/64 ≤ η/2 := by unfold d; nlinarith
  have hε : 0 < d/64 := by positivity
  obtain ⟨J,hJ,hfast⟩ := quick hb hd hd' hε
  refine ⟨d,hd,hd',max (price H (d/64)) (price J (d/64)),?_,?_⟩
  · exact lt_of_lt_of_le (by norm_num : (0:ℝ) < 10)
      ((price_ge hH hε).trans (le_max_left _ _))
  filter_upwards [hslow,hfast,reach_small hd,eventually_ge_atTop 1] with r h₃ h₄ he hr
  intro T hT
  have hr0 := zero_lt_one.trans_le hr
  constructor
  · exact rule hμ h hf hr hT hε (.inl rfl) hH (by linarith) (le_max_left _ _) (h₃ T hT)
      fun _ => slower hr0 he hδ hη rfl h₁ h₂
  · exact rule hμ h hf hr hT hε (.inr rfl) hJ (by linarith) (le_max_right _ _) (h₄ T hT)
      fun _ => faster hr0 he hd

end TetrominoDeposition.Sh.ChordEdge.Joining
