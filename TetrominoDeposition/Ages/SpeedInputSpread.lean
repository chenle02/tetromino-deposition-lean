/-
Le Chen. The spatial difference of the score at a long age is bounded by the fluctuation at a
shorter age and the comparison of the two ages. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.SpeedInputTarget
public import TetrominoDeposition.Ages.ScoreLaw
public import TetrominoDeposition.Ages.PinnedInputDef
public import TetrominoDeposition.Cell.SpatialLogTarget
public import TetrominoDeposition.Speed.GainRate
public import TetrominoDeposition.Speed.GradientIntegrable
public import TetrominoDeposition.Speed.GradientSubadd
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function

namespace TetrominoDeposition.Ages.SpeedInputProof

open Graphical Cell Cell.Competition

universe v

variable {Ω : Type v} [MeasurableSpace Ω] (X : Diagram Ω)

/-- Mean absolute difference of the sticky scores at the sites 0 and n. -/
def spread (s u : ℝ) (n : ℕ) : ℝ := ∫ ω, |X.score 0 s u n ω - X.score 0 s u 0 ω| ∂X.law

lemma score_int (a p u : ℝ) (y : ℤ) : Integrable (X.score a p u y) X.law :=
  X.score_integrable Speed.lineInput.{v} a p u y

lemma d_pos' : 0 < X.d := Real.sqrt_pos.2 X.pos

lemma score_eq (s u : ℝ) (y : ℤ) (ω : Ω) : X.score 0 s u y ω =
    X.d * scoreFromZero X.N (marks ∘ X.B) .output (u / X.d) y (X.physical s) ω - X.drift * s := by
  simp only [Diagram.score, Speed.slab_zero_eq]
  rfl

lemma spread_scale (s u : ℝ) (n : ℕ) :
    spread X s u n = X.d * siteSpread X.law X.N X.B (X.physical s) (u / X.d) n := by
  simp only [spread, siteSpread, diffScore, score_eq]
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  dsimp only
  rw [← abs_of_pos (d_pos' X), ← abs_mul, abs_of_pos (d_pos' X), abs_sub_comm]
  congr 1
  ring

lemma fluct_scale (s u : ℝ) :
    X.fluct s u = X.d * scoreMAD X.law X.N X.B (X.physical s) (u / X.d) := by
  have hd := d_pos' X
  let Z : Ω → ℝ := scoreFromZero X.N (marks ∘ X.B) .output (u / X.d) 0 (X.physical s)
  have e : ∀ ω, X.score 0 s u 0 ω = X.d * Z ω - X.drift * s := score_eq X s u 0
  have hi : Integrable Z X.law := by
    refine (((score_int X 0 s u 0).add (integrable_const (X.drift * s))).const_mul X.d⁻¹).congr
      (Filter.Eventually.of_forall fun ω => ?_)
    simp only [Pi.add_apply, e]
    field_simp
    ring
  have hm : X.mean s u = X.d * (∫ ω, Z ω ∂X.law) - X.drift * s := by
    simp only [Diagram.mean, e]
    rw [integral_sub (hi.const_mul _) (integrable_const _), integral_const_mul, integral_const,
      probReal_univ, one_smul]
  have ha : ∀ ω, |X.score 0 s u 0 ω - X.mean s u| = X.d * |Z ω - ∫ z, Z z ∂X.law| := fun ω => by
    rw [e, hm, ← abs_of_pos hd, ← abs_mul, abs_of_pos hd]
    congr 1
    ring
  simp only [Diagram.fluct, ha]
  rw [integral_const_mul]
  rfl

/-- The comparison of two ages with a common end has the same law at every bond. -/
lemma age_shift (u t T : ℝ) (i : ℤ) :
    ∫ ω, |X.gradient 0 t u i ω - X.gradient (t-T) T u i ω| ∂X.law = X.ageDistance u t T := by
  let G := fun (S : ScoreField) =>
    |X.d * bond S (X.slab 0 t) (u/X.d) 0 - X.d * bond S (X.slab (t-T) T) (u/X.d) 0|
  have hG : Measurable G := continuous_abs.measurable.comp
    ((measurable_const.mul (bond_meas _ _ _)).sub (measurable_const.mul (bond_meas _ _ _)))
  have hs := (Speed.lineInput.{v}.2.2.2.1.2.2 (cellLaw X.α) Ω X.law X.N (marks ∘ X.B)
    (cell_inputs X.clocks)).1 i
  have he := (hs.comp hG).integral_eq
  have hb : ∀ (S : ScoreField) (w : Window) (q : ℝ),
      bond (shift i S) w q 0 = bond S w q i := fun S w q => by
    simp only [bond, shift, zero_add, add_comm (1:ℤ) i]
  simp only [G, comp_apply, hb] at he
  exact he

lemma spread_short (a T u : ℝ) (n : ℕ) :
    Integrable (fun ω => |X.score a T u n ω - X.score a T u 0 ω|) X.law ∧
      ∫ ω, |X.score a T u n ω - X.score a T u 0 ω| ∂X.law ≤ 2 * X.fluct T u := by
  have hi := fun y => score_int X a T u y
  have hc : ∀ y, Integrable (fun ω => |X.score a T u y ω - X.mean T u|) X.law := fun y =>
    ((hi y).sub (integrable_const _)).abs
  have hl : ∀ y, ∫ ω, |X.score a T u y ω - X.mean T u| ∂X.law = X.fluct T u := fun y =>
    ((X.score_law Speed.lineInput.{v} a T u y).comp
      (u := fun z : ℝ => |z - X.mean T u|)
      (continuous_abs.measurable.comp (measurable_id.sub measurable_const))).integral_eq
  refine ⟨((hi n).sub (hi 0)).abs, ?_⟩
  calc ∫ ω, |X.score a T u n ω - X.score a T u 0 ω| ∂X.law
      ≤ ∫ ω, (|X.score a T u n ω - X.mean T u| + |X.score a T u 0 ω - X.mean T u|) ∂X.law := by
        refine integral_mono ((hi n).sub (hi 0)).abs ((hc n).add (hc 0)) fun ω => ?_
        have := abs_sub (X.score a T u n ω - X.mean T u) (X.score a T u 0 ω - X.mean T u)
        simpa only [sub_sub_sub_cancel_right] using this
    _ = 2 * X.fluct T u := by rw [integral_add (hc n) (hc 0), hl, hl]; ring

lemma score_sum (a p u : ℝ) (n : ℕ) (ω : Ω) : X.score a p u n ω - X.score a p u 0 ω =
    ∑ i ∈ Finset.range n, (X.gradient a p u (i:ℤ) ω - u) := by
  have := Finset.sum_range_sub (fun i : ℕ => X.score a p u (i:ℤ) ω) n
  rw [Nat.cast_zero] at this
  rw [← this]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← X.score_diff a p u i ω]
  push_cast
  rfl

/-- The sum over n bonds of the comparison of the ages s and T. -/
lemma spread_le (s T u : ℝ) (n : ℕ) :
    spread X s u n ≤ 2 * X.fluct T u + n * X.ageDistance u s T := by
  obtain ⟨h1, h2⟩ := spread_short X (s-T) T u n
  have hg : ∀ i : ℕ, Integrable
      (fun ω => |X.gradient 0 s u (i:ℤ) ω - X.gradient (s-T) T u (i:ℤ) ω|) X.law := fun i =>
    ((Speed.gradient_integrable X 0 s u i).sub (Speed.gradient_integrable X (s-T) T u i)).abs
  have hsum := integrable_finsetSum (Finset.range n) fun i _ => hg i
  calc spread X s u n
      ≤ ∫ ω, (|X.score (s-T) T u n ω - X.score (s-T) T u 0 ω| +
          ∑ i ∈ Finset.range n, |X.gradient 0 s u (i:ℤ) ω - X.gradient (s-T) T u (i:ℤ) ω|)
            ∂X.law := by
        refine integral_mono ((score_int X 0 s u n).sub (score_int X 0 s u 0)).abs
          (h1.add hsum) fun ω => ?_
        dsimp only
        have e : X.score 0 s u n ω - X.score 0 s u 0 ω =
            (X.score (s-T) T u n ω - X.score (s-T) T u 0 ω) +
              ∑ i ∈ Finset.range n, (X.gradient 0 s u (i:ℤ) ω - X.gradient (s-T) T u (i:ℤ) ω) := by
          rw [score_sum, score_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by ring
        rw [e]
        exact (abs_add_le _ _).trans (by gcongr; exact Finset.abs_sum_le_sum_abs _ _)
    _ = (∫ ω, |X.score (s-T) T u n ω - X.score (s-T) T u 0 ω| ∂X.law) +
          n * X.ageDistance u s T := by
        rw [integral_add h1 hsum, integral_finsetSum _ fun i _ => hg i]
        simp only [age_shift, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ _ := by gcongr

end TetrominoDeposition.Ages.SpeedInputProof
