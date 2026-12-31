/- Le Chen. P:sh-chord, B3. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.ChordEdge.Near.SmallSet
public import TetrominoDeposition.Cell.DirectionWinners

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TetrominoDeposition.Sh.ChordEdge.Near
open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure Mark} [IsProbabilityMeasure μ] {N : Ω → Counts} {B : Ω → Marks}

omit [IsProbabilityMeasure μ] in
/-- On a failed connection, the flat maximum loses at most the tilt times
the left reach when used as a competitor. -/
lemma fallback (h : Inputs μ P N B) (v r M : ℝ) (hu : 0 ≤ M/r) :
    ∀ᵐ ω ∂P, r*v + M - chordScore μ N B r (M/r) 0 ω ≤
      Y μ N B v r ω + M + (M/r) * chordLeft (N ω) (B ω) (chordTime μ r) 0 := by
  filter_upwards [(Cell.search_event h.1).mono fun _ hω => hω.1] with ω hn
  let t := chordTime μ r
  obtain ⟨x,q,hq,eq⟩ := Cell.Direction.flat_winner hn (B ω) t 0
  have comp := Cell.Direction.ht_offer hn hq (M/r)
  rw [Cell.Direction.ht_origin] at comp eq
  have hupp : r*v - (q:ℝ) ≤ Y μ N B v r ω := by
    rw [eq]
    exact le_max_left _ _
  have hx : x ∈ chordReach (N ω) (B ω) t 0 :=
    ne_bot_of_gt ((WithBot.bot_lt_coe _).trans_le (Cell.best_weight hn bot_le hq))
  rw [(chordReachLaw.{0}.1 _ hn _ 0).1 t] at hx
  have hlo : -(chordLeft (N ω) (B ω) t 0 : ℝ) ≤ (x : ℝ) := by
    have hh := hx.1
    rw [zero_sub] at hh
    exact_mod_cast hh
  change r*v + M - Cell.lineScore _ _ 0 (Cell.initialWindow t) .output _ ≤
    _ + M + (M/r) * chordLeft _ _ t 0
  linarith only [hupp,comp,mul_le_mul_of_nonneg_left hlo hu]

/-- The error on the failure set is paid once for the positive part
of the offer, once for flat shortfall, once for the two tilt terms. -/
lemma failure_cost (hμ : 0 < chordClock μ) (hc : Inputs μ P N B)
    {v r d M m : ℝ} {A : Ω → ℝ} {E : Set Ω} (hr : 1 ≤ r)
    (hd : 0 < d) (hd1 : d ≤ 1) (hm : 0 < m) (hle : m ≤ M)
    (hE : MeasurableSet E) (hp : P.real E ≤ d^2)
    (hA : MemLp (fun ω => max (A ω) 0) 80 P) (ha : eLpNorm (fun ω => max (A ω) 0) 80 P ≤ 1)
    (hY : MemLp (Y μ N B v r) 80 P) (hy : pairNorm μ P N B v r ≤ M) :
    ∃ Z : Ω → ℝ, Integrable Z P ∧ (∫ ω, Z ω ∂P) ≤ 6*d*M ∧
      (∀ ω ∉ E, Z ω = 0) ∧
      ∀ᵐ ω ∂P, ω ∈ E → r*v + M - chordScore μ N B r (M/r) 0 ω + m*A ω ≤ Z ω := by
  have hM := hm.trans_le hle
  have hu : 0 ≤ M/r := div_nonneg hM.le (by linarith)
  let R := fun ω => (chordLeft (N ω) (B ω) (chordTime μ r) 0 : ℝ)
  let U := E.indicator (fun ω => max (A ω) 0)
  let V := E.indicator (Y μ N B v r)
  let W := E.indicator (1 : Ω → ℝ)
  let D := E.indicator R
  have hU : (∫ ω, U ω ∂P) ≤ d * 1 :=
    small_high hd zero_lt_one hE hp hA
      ((ENNReal.toReal_mono ENNReal.one_ne_top ha).trans (by simp))
  have hV : (∫ ω, V ω ∂P) ≤ d * M :=
    small_high hd hM hE hp hY ((le_max_right _ _).trans hy)
  have hW : (∫ ω, W ω ∂P) ≤ d := by
    unfold W
    rw [integral_indicator_one hE]
    exact hp.trans (by nlinarith)
  obtain ⟨hi,hD⟩ := left_error hμ hc hr hd hE hp
  have iU : Integrable (fun ω => m * U ω) P :=
    ((hA.integrable (by norm_num)).indicator hE).const_mul _
  have iV : Integrable V P := (hY.integrable (by norm_num)).indicator hE
  have iW : Integrable (fun ω => M * W ω) P :=
    ((integrable_const (1:ℝ)).indicator hE).const_mul _
  have iD : Integrable (fun ω => (M/r) * D ω) P := (hi.indicator hE).const_mul _
  refine ⟨fun ω => m * U ω + V ω + M * W ω + (M/r) * D ω,
    ((iU.fun_add iV).fun_add iW).add iD, ?_, ?_, ?_⟩
  · rw [integral_add ((iU.fun_add iV).fun_add iW) iD, integral_add (iU.fun_add iV) iW,
      integral_add iU iV, integral_const_mul, integral_const_mul, integral_const_mul]
    have he : M/r * (d*(3*r)) = 3*d*M := by
      have : 0 < r := by linarith
      field_simp
    change (∫ ω, D ω ∂P) ≤ _ at hD
    linarith only [mul_le_mul_of_nonneg_left hU hm.le, hV, mul_le_mul_of_nonneg_left hW hM.le,
      mul_le_mul_of_nonneg_left hD hu, mul_le_mul_of_nonneg_left hle hd.le, he]
  · intro ω hω
    simp [U,V,W,D,hω]
  · filter_upwards [fallback hc v r M hu] with ω hh
    intro hω
    simp only [U,V,W,D,R, indicator_of_mem hω, Pi.one_apply]
    linarith only [hh,mul_le_mul_of_nonneg_left (le_max_left (A ω) 0) hm.le]

end TetrominoDeposition.Sh.ChordEdge.Near
