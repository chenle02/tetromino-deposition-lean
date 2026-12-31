/-
Le Chen. P:sh-chord B1. Two-sided excess displacement in one unit box. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.ChordEdge.Boxes.Field
public import TetrominoDeposition.Sh.ChordEdge.Boxes.ReachScale

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.ChordEdge.Boxes

open Graphical Cell

open Link.MarkReplace
open Edge (row rev maxSum listOf signedBall listConst)

variable {μ : Measure Mark} {Q : Measure Film} [IsProbabilityMeasure Q]
  {f : Film} {r T v M D C L c p σ ρ b ε η : ℝ} {k : ℕ} {t : Time} {x y z q : ℤ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {N : Ω → Counts} {B : Ω → Marks} {g : Ω → Film}

variable [IsProbabilityMeasure P] [IsProbabilityMeasure μ]

/-- The excess on either side is measured in units of r. -/
def overshoot (r : ℝ) (i _q : ℤ) := max (|(i:ℝ)| / r - 1) 0

def dev (N : Ω → Counts) (B : Ω → Marks) (t : Time) (r u : ℝ)
    (R : Counts → Marks → Time → ℤ → ℕ) (y : ℤ) : Set Ω :=
  {ω | u * r ≤ |(R (N ω) (B ω) t y : ℝ) - r|}

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure P] [MeasurableSpace Ω] in
lemma outside {ω : Ω} (h : good (N ω)) (hr : 0 < r) {u : ℝ} (hu : 0 < u)
    (hq : passage (N ω) (B ω) 0 t x y = ↑q)
    (hx : u < overshoot r (x-y) q) :
    ω ∈ dev N B t r u chordRight y ∪ dev N B t r u chordLeft y := by
  have he := (chordReachLaw.{0}.1 _ h (B ω) y).1 t
  have hb : x ∈ chordReach (N ω) (B ω) t y := by
    change passage (N ω) (B ω) 0 t x y ≠ ⊥
    rw [hq]
    exact WithBot.coe_ne_bot
  rw [he,mem_Icc] at hb
  have hl : -(x-y) ≤ (chordLeft (N ω) (B ω) t y : ℤ) := by omega
  have hm : x-y ≤ (chordRight (N ω) (B ω) t y : ℤ) := by omega
  have h1 := (lt_div_iff₀ hr).mp (lt_sub_iff_add_lt.mp
    ((lt_max_iff.mp hx).resolve_right (not_lt_of_ge hu.le)))
  rcases le_total 0 ((x-y:ℤ):ℝ) with h2|h2
  · left
    rw [abs_of_nonneg h2] at h1
    have : ((x-y:ℤ):ℝ) ≤ (chordRight (N ω) (B ω) t y : ℝ) := by exact_mod_cast hm
    exact le_trans (by linarith) (le_abs_self ((chordRight (N ω) (B ω) t y : ℝ)-r))
  · right
    rw [abs_of_nonpos h2] at h1
    have : -((x-y:ℤ):ℝ) ≤ (chordLeft (N ω) (B ω) t y : ℝ) := by exact_mod_cast hl
    exact le_trans (by linarith) (le_abs_self ((chordLeft (N ω) (B ω) t y : ℝ)-r))

lemma overshoot_tail (hμ : 0 < chordClock μ) (h : Inputs μ P N B)
    (hc : Inputs μ Q frames labels) (hg : MeasurePreserving g P Q)
    (he : ∀ᵐ ω ∂P, tape (g ω) = (N ω,B ω)) (hr : 1 ≤ r) {u : ℝ} (hu : 0 < u) :
    P {ω | u < field g (chordTime μ r) ⌊r⌋₊ 0 (overshoot r) 0 ω} ≤
      ENNReal.ofReal ((reachSize r / u) ^ (2*40)) := by
  let t := chordTime μ r
  let S := Finset.Icc (0:ℤ) (⌊r⌋₊:ℤ)
  let U (y : ℤ) := dev N B t r u chordRight y ∪ dev N B t r u chordLeft y
  refine le_trans (b := P (⋃ y ∈ S, U y)) ?_ ?_
  · apply measure_mono_ae
    filter_upwards [field_spec hc hg he t ⌊r⌋₊ 0 (overshoot r) 0,search_event h.1]
      with ω hw hω
    intro hu'
    change u < field g t ⌊r⌋₊ 0 (overshoot r) 0 ω at hu'
    rcases hw.1 with eq | ⟨y,hy,x,q,hq,eq⟩
    · exact (hu.not_ge (hu'.le.trans eq.le)).elim
    · rw [eq] at hu'
      simp only [Set.mem_iUnion]
      refine ⟨y,?_,outside hω.1 (zero_lt_one.trans_le hr) hu hq hu'⟩
      simpa [S] using hy
  · rw [← ENNReal.ofReal_toReal (measure_ne_top P (⋃ y ∈ S, U y))]
    apply ENNReal.ofReal_le_ofReal
    let A := Real.exp 1 * Real.exp (-(u * Real.sqrt r / 16))
    have hb (y : ℤ) : P.real (U y) ≤ 4 * A := by
      refine (measureReal_union_le _ _).trans ?_
      have hr' := one_side hμ h hr hu y (R:=chordRight) (by simp)
      have hl' := one_side hμ h hr hu y (R:=chordLeft) (by simp)
      exact (add_le_add hr' hl').trans_eq (by unfold A; ring)
    have hs : (S.card : ℝ) ≤ 2 * r := by
      simp [S, Int.card_Icc]
      linarith [Nat.floor_le (zero_le_one.trans hr)]
    refine (measureReal_biUnion_finset_le S U).trans ((Finset.sum_le_sum
      (fun y _ => hb y)).trans ?_)
    rw [Finset.sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hs (show 0 ≤ 4 * A by unfold A; positivity)).trans ?_
    exact (le_of_eq (by ring : 2*r*(4*A) = 8*r*A)).trans (reach_poly hr hu)

end TetrominoDeposition.Sh.ChordEdge.Boxes
