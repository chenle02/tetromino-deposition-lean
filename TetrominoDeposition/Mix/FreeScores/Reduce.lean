/-
Le Chen. L:mix-count-meetings: E:mix-64 for one diagram and one age, from
the path penalty in a band of three times the duration and from joins with probability at
least 1/2. The fixed-fraction search is used with the scale A and the rate multiplied by d.
Then the width is A² and the unit of the score is A / d. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.MeetingsTarget
public import TetrominoDeposition.Shells.Free.Combine
import TetrominoDeposition.Ages.SlabScore
import TetrominoDeposition.Shells.LineInput.Closure
import TetrominoDeposition.Shells.AxisShift.Closure
import TetrominoDeposition.Shells.ClockLaw.Closure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Mix.FreeScores

open Ages (Diagram)
open Cell (AxisZ)
open Shells Shells.Free
open Shells.Variables (Scales)

universe v

/-- The constant scale A. Its width is A². -/
def flat (A : ℝ) : Scales := ⟨fun _ => A,1,0,0,1⟩

lemma flat_width (A s : ℝ) : (flat A).W s = A ^ 2 := rfl

variable {S : Type v} [MeasurableSpace S] (X : Diagram S)

/-- The speed at slope zero in launches per physical time. -/
abbrev speed₀ : ℝ := Cell.velocity X.law X.N (Cell.marks ∘ X.B) 0

/-- The penalty in the band [a, a + t] for the paths from the site x, in units of the scale T. -/
def Penalty (a t T : ℝ) (x : ℤ) (Y : AxisZ) (Z : ℝ) : Prop :=
  0 ≤ Z ∧ ∀ w, Diameter.panel a t Y w → w.start = x →
    |(w.displacement:ℝ)| / (2 * T ^ 2) - Z ≤ X.d * w.cost (speed₀ X) / T

variable {X}

/-- A path between the bins, continued to the first sites of its bins, pays the penalty. -/
lemma weight_le {a t A T C τ Z : ℝ} {z i j : ℤ} {Y : AxisZ} {p : History} (hA : 0 < A)
    (hT : A ≤ T) (hT' : T ≤ 2 * A) (hW : T ^ 2 ≤ 3 * A ^ 2) (hτ : 0 < τ) (hc : Cutting Y)
    (hf : Bridges (flat A) (speed₀ X) (C / X.d) a t z i j Y)
    (hz : Penalty X (a-t) (3*t) T (anchor (flat A) t z i) Y Z)
    (hp : Candidate (flat A) a t z i j Y p) :
    weight (flat A) (speed₀ X) (τ/2*X.d) t p ≤
      ENNReal.ofReal (prefactor τ C i j * Real.exp (τ*Z)) := by
  obtain ⟨w,hw,hi,hj,he⟩ := extend_candidate hc hf hp
  have hd := X.d_pos
  have hT₀ := hA.trans_le hT
  have hdist : |(i:ℝ)-j| / 6 ≤ |(w.displacement:ℝ)| / (2*T^2) := by
    rw [History.displacement,hj,hi,le_div_iff₀ (by positivity)]
    refine le_trans ?_ (anchor_distance (flat A) t z i j)
    rw [flat_width]
    linarith only [mul_le_mul_of_nonneg_left hW (abs_nonneg ((i:ℝ)-j))]
  have hcost : X.d * w.cost (speed₀ X) ≤ 2*C*A - X.d * p.centered (speed₀ X) := by
    have h := mul_le_mul_of_nonneg_left he hd.le
    have e : X.d * (2*(C/X.d)*(flat A).B t - p.centered (speed₀ X)) =
        2*C*A - X.d * p.centered (speed₀ X) := by
      change X.d * (2*(C/X.d)*A - _) = _
      field_simp
    rwa [e] at h
  have hv := triple_bound (abs_nonneg _) hz.1 hA hT hT'
    ((sub_le_sub_right hdist Z).trans (hz.2 w hw hi)) hcost
  unfold weight prefactor
  rw [← Real.exp_add,← Real.exp_add]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  change τ/2*X.d*(p.centered (speed₀ X)/A) ≤ _
  have e : τ/2*X.d*(p.centered (speed₀ X)/A) = τ/2*(X.d*p.centered (speed₀ X)/A) := by ring
  rw [e]
  linarith only [mul_le_mul_of_nonneg_left hv (half_pos hτ).le]

/-- The film is regular and finitely searchable for almost every pair of samples. -/
lemma film_regular (X : Diagram S) :
    ∀ᵐ ω ∂X.law.prod X.law, RegularAxis (film X ω) ∧ FiniteSearch (film X ω) :=
  lineInput.{v}.2.2 X.α X.pos S X.law X.N X.B X.clocks

lemma film_preserving (X : Diagram S) :
    MeasurePreserving (film X) (X.law.prod X.law) (filmLaw X) :=
  ⟨(Cell.stored_meas X.clocks).prodMap (Cell.stored_meas X.clocks),rfl⟩

lemma speed_nonneg (X : Diagram S) : 0 ≤ speed₀ X :=
  zero_le_one.trans (Cell.speed_bounds (Cell.cell_inputs X.clocks) .output 0).1

/-- E:mix-64 for one diagram, the scale A and the physical duration t. T is the scale at three
times the duration, K bounds the exponential moment of the penalty and C the cost of a join. -/
theorem free_scores (X : Diagram S) {t A T C K τ : ℝ} (ht : 0 < t) (hA : 0 < A) (hT : A ≤ T)
    (hT' : T ≤ 2 * A) (hW : T ^ 2 ≤ 3 * A ^ 2) (hτ : 0 < τ)
    (hpen : ∀ (a : ℝ) (x : ℤ), ∃ Z : AxisZ → ℝ, Measurable Z ∧
      Integrable (fun Y => Real.exp (τ*Z Y)) (filmLaw X) ∧
      (∫ Y, Real.exp (τ*Z Y) ∂filmLaw X) ≤ K ∧
      ∀ᵐ ω ∂X.law.prod X.law, Penalty X a (3*t) T x (film X ω) (Z (film X ω)))
    (hjoin : ∀ (a : ℝ) (z i j : ℤ), ∃ F : Set AxisZ,
      Reads (Bridges (flat A) (speed₀ X) (C / X.d) a t z i j) F ∧ 1/2 ≤ (filmLaw X).real F)
    (a : ℝ) (z i j : ℤ) : ∃ Z : AxisZ → ℝ, Measurable Z ∧
      (Diameter.Region.mk a (a + t) univ).Local Z ∧ (∀ Y, 0 ≤ Z Y) ∧
      (∀ᵐ ω ∂X.law.prod X.law, IsGreatest
        (insert 0 ((fun p : History => Real.exp (τ/2 * (X.d * p.centered (speed₀ X) / A))) ''
          {p | FreeSegment a t A z i j (film X ω) p})) (Z (film X ω))) ∧
      Integrable Z (filmLaw X) ∧
      ∫ Y, Z Y ∂filmLaw X ≤ 2 * Real.exp (τ*C) * K * Real.exp (-(τ/12 * |(i:ℝ) - j|)) := by
  have hf := film_preserving X
  have hg : ∀ᵐ ω ∂X.law.prod X.law, RegularAxis (film X ω) :=
    (film_regular X).mono fun _ h => h.1
  have hc : ∀ Y, RegularAxis Y → Cutting Y := fun Y hY => (lineInput.{v}.2.1 Y hY).1
  have hv := speed_nonneg X
  have hr : 0 < τ/2*X.d := mul_pos (half_pos hτ) X.d_pos
  have hclock : Diameter.ClockLaw (filmLaw X) :=
    clockLawSupply axisShift.{v} X.α S X.law X.N X.B X.clocks
  obtain ⟨F,hF,hhalf⟩ := hjoin a z i j
  obtain ⟨V,hm,hl,he,ha⟩ := tails (S := flat A) hf hg hc hclock hv hr ht hA a z i j
  refine ⟨fun Y => (V Y).toReal,hm.ennreal_toReal,
    fun Y Y' hy hy' hh => congrArg ENNReal.toReal (hl Y Y' hy hy' hh),
    fun _ => ENNReal.toReal_nonneg,?_,?_⟩
  · filter_upwards [film_regular X] with ω hω
    obtain ⟨w,hw,heq,hbest⟩ := value_exact (S := flat A) (a := a) (z := z) (i := i) (j := j)
      hω.1 (hc _ hω.1) hω.2 hv hr ht hA
    rw [he _ hω.1,heq,ENNReal.toReal_ofReal hw]
    have e : (fun p : History => Real.exp (τ/2 * (X.d * p.centered (speed₀ X) / A))) =
        fun p : History => Real.exp (τ/2*X.d * (p.centered (speed₀ X) / (flat A).B t)) := by
      funext p
      change _ = Real.exp (τ/2*X.d * (p.centered (speed₀ X) / A))
      congr 1
      ring
    rw [e]
    exact hbest
  obtain ⟨Z,hmZ,hi,hk,hZ⟩ := hpen (a-t) (anchor (flat A) t z i)
  let P := prefactor τ C i j
  have hP : 0 < P := mul_pos (Real.exp_pos _) (Real.exp_pos _)
  let U (Y : AxisZ) := P * Real.exp (τ*Z Y)
  have hU : Measurable U := measurable_const.mul (measurable_const.mul hmZ).exp
  have hdom : ∀ᵐ ω ∂X.law.prod X.law, film X ω ∈ F →
      V (film X ω) ≤ ENNReal.ofReal (U (film X ω)) := by
    filter_upwards [hg,hZ] with ω hx hz hmem
    rw [he _ hx]
    by_contra! hbad
    obtain ⟨p,hp,hgt⟩ := candidate_approx hx (hc _ hx) hv hr ht hA hbad
    exact hgt.not_ge (weight_le hA hT hT' hW hτ (hc _ hx) ((hF.2 _ hx).mp hmem) hz hp)
  obtain ⟨hI,hE⟩ := associated_integral hf hm (hi.const_mul P) hU
    (fun Y => mul_pos hP (Real.exp_pos _)) hF.1 hhalf
    (ha F hF.1 (bridge_increasing hc hF)) hdom
  refine ⟨hI,hE.trans ?_⟩
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hk hP.le)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  unfold P prefactor
  rw [neg_mul]
  ring

end TetrominoDeposition.Mix.FreeScores
