/-
Le Chen. I6. Adapted from Sh/Lower/IdentityDiff. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightLower.VarianceColumn
public import TetrominoDeposition.Sh.UprightLower.IdentitySum
public import TetrominoDeposition.Sh.UprightGrowth.MoveHinge
public import TetrominoDeposition.Sh.AnchorProof

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Sh.Upright.Ties

open Graphical Cell

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

lemma score_law (hN : Clocks P N) (t : Time) (i : ℤ) :
    IdentDistrib (field N t 0 i) (field N t 0 0) P P := by
  have m : Measurable fun X : AnchorField => (X 0 (initialWindow t)).2 .output 0 := by fun_prop
  have k := ((Anchor.anchorLaws (3/4) Growth.rate_mem Ω P N hN).1 i).comp m
  change IdentDistrib (field N t 0 (0+i)) (field N t 0 0) P P at k
  rwa [zero_add] at k

lemma score_memLp (hN : Clocks P N) (t : Time) (i : ℤ) :
    MemLp (field N t 0 i) 2 P := by
  obtain ⟨_,_,h⟩ := Anchor.anchorMoments.{u}.1 2 (span (initialWindow t))
  have hk := ((h (3/4) Growth.rate_mem Ω P N hN (initialWindow t) le_rfl).1 i .output 0).1
  rw [ENNReal.coe_ofNat] at hk
  exact hk

lemma diff_data (hN : Clocks P N) (t : Time) (n : ℕ) :
    let X := diff N t n
    MemLp X 2 P ∧ (∫ ω, X ω ∂P) = 0 ∧ (∀ᵐ ω ∂P, ∃ a : ℤ, X ω = (a : ℝ) / 4) := by
  refine ⟨(score_memLp hN t 0).sub (score_memLp hN t n),
    (Growth.tilted_mean anchorLayer hN t 0 n).2, ?_⟩
  filter_upwards [(depth_and_good hN).2] with ω hω
  let H := fun i => flow raise (N ω) (fun _ => (1,true)) 0 0 t i
  refine ⟨(H 0 : ℤ) - H n, ?_⟩
  simp only [diff, field, Int.cast_sub, Int.cast_natCast, H, column_eq hω]
  ring

/-- Subtract the common mean at both sites before taking absolute values. -/
lemma abs_integral_le (hN : Clocks P N) (t : Time) (n : ℕ) :
    (∫ ω, |diff N t n ω| ∂P) ≤ 2 * Growth.mad P N t 0 := by
  let m := Growth.mean P N t 0
  let X := fun (i : ℤ) ω => |field N t 0 i ω - m|
  have hi (i : ℤ) : Integrable (X i) P :=
    (((score_memLp hN t i).integrable one_le_two).sub (integrable_const m)).abs
  have he : (∫ ω, X n ω ∂P) = ∫ ω, X 0 ω ∂P :=
    ((score_law hN t n).comp (show Measurable (fun z : ℝ => |z-m|) by fun_prop)).integral_eq
  have hp : ∀ ω, |diff N t n ω| ≤ X 0 ω + X n ω := by
    intro ω
    have h := abs_sub_le (field N t 0 0 ω) m (field N t 0 n ω)
    rw [abs_sub_comm m] at h
    exact h
  refine (integral_mono ((diff_data hN t n).1.integrable one_le_two).abs
    ((hi 0).add (hi n)) hp).trans_eq ?_
  change (∫ ω, X 0 ω + X n ω ∂P) = 2 * ∫ ω, X 0 ω ∂P
  rw [integral_add (hi 0) (hi n), he, two_mul]

lemma gain_nonneg (hN : Clocks P N) (t : Time) (n : ℕ) (a : ℤ) :
    0 ≤ gain P N t n a :=
  sub_nonneg.mpr (Growth.hinge_mono anchorLayer hN t 0 ((a:ℝ)/4) (Nat.le_succ n))

lemma price_sum (hN : Clocks P N) (t : Time) (n : ℕ) :
    HasSum (fun a => gain P N t n a / 4) (half P N t (n+1) - half P N t n) := by
  have h (j : ℕ) : HasSum (fun a : ℤ => (hinge P N t j a - max (-(a:ℝ)/4) 0) / 4)
      (half P N t j) := by
    obtain ⟨hx,he,hz⟩ := diff_data hN t j
    exact quarter_sum hx he hz
  refine ((h (n+1)).sub (h n)).congr_fun fun a => ?_
  simp only [gain, ← sub_div, sub_sub_sub_cancel_right]

theorem identity : Identity.{u} := by
  intro Ω _ P _ N hN t _ n _
  obtain ⟨hx,he,hz⟩ := diff_data hN t n
  exact ⟨hx,he,hz,gain_nonneg hN t n,price_sum hN t n⟩

end TetrominoDeposition.Sh.Upright.Ties
