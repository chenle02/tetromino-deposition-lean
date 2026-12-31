/-
Le Chen. D. Square hinge expansion adapted from Cell/MeanRemainder and
Cell/ExpectedPowers.
-/
module

public import TetrominoDeposition.Sh.Spatial.Step
public import TetrominoDeposition.Sh.AnchorLowerTarget
public import TetrominoDeposition.Cell.FlatIncrementsMoments
public import TetrominoDeposition.Ages.TailMomentPower

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.AnchorMoment

open Graphical
open Cell (initialWindow)
open Speed

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

open Cell.Competition Cell.FlatIncrements

lemma fixed_diff (h : AnchorMoments.{u}) (hc : Clocks P N) (t : Time) (n : ℕ)
    (k : ℕ) : MemLp (anchorDiff N t n) k P := by
  obtain ⟨_,_,H⟩ := h.1 k (Sh.span (Cell.initialWindow t))
  have M := (H 1 ⟨zero_lt_one,le_rfl⟩ Ω P N hc _ le_rfl).1
  have hi := (M 0 .output 0).1.sub (M n .output 0).1
  rw [ENNReal.coe_natCast] at hi
  exact hi

lemma one_moments (hm : ScoreMaxima) (ha : AnchorMoments.{u}) (hs : AnchorNearZero.{u}) :
    ∃ K : ℕ → ℝ, ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → ∀ t : Time, ∀ k : ℕ,
      (∫ ω, |anchorDiff N t 1 ω| ^ k ∂P) ≤ K k := by
  obtain ⟨a,_,C,c,_,ha0,_,_,hc,H,_⟩ := hs
  refine ⟨Ages.Diagram.tailFactor c C,?_⟩
  intro Ω _ P _ N hn t k
  have h := (H Ω P N hn).2 t 0
  have ht (z : ℝ) (hz : 1 ≤ z) : P.real {ω | z * 1 < |anchorDiff N t 1 ω|} ≤
      C * Real.exp (-c * z) := by
    rw [neg_mul]
    refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)) (h z (by simpa using ha0.le) hz)
    filter_upwards [(depth_and_good hn).2] with ω hω
    simp only [anchorBond,grad,flat_score hm hω,AnchorTest.free,anchorDiff,
      anchorScore,mul_one,Nat.cast_one,zero_add]
    rw [abs_sub_comm]
    exact id
  have me := (fixed_diff ha hn t 1 2).aemeasurable
  have he := Ages.Diagram.tail_power (continuous_abs.measurable.comp_aemeasurable me)
    (.of_forall fun _ => abs_nonneg _) hc zero_lt_one ht k
  simpa only [Function.comp_def,one_pow,mul_one] using he.2

lemma remainder_average {t : Time} {y : ℕ} (a : ℤ)
    (hi : Integrable (anchorDiff N t y) P) (he : (∫ ω, anchorDiff N t y ω ∂P) = 0) :
    let X := anchorDiff N t y
    let R := fun ω => remainderAt a (X ω)
    Integrable R P ∧ (∫ ω, R ω ∂P) = anchorHinge P N t y a - max (-(a:ℝ)) 0 := by
  let X := anchorDiff N t y
  have hj : Integrable (fun ω => max (X ω - a) 0) P :=
    (hi.sub (integrable_const (a:ℝ))).pos_part
  have hc : Integrable (fun _ : Ω => max (-(a:ℝ)) 0) P := integrable_const _
  have hd : Integrable (fun ω => if a < 0 then X ω else 0) P := by
    by_cases ha : a < 0
    · simp only [ite_eq_left ha]; exact hi
    · simp only [ite_eq_right ha]
      exact integrable_const _
  have hz : (∫ ω, (if a < 0 then X ω else 0) ∂P) = 0 := by
    by_cases ha : a < 0
    · simp only [ite_eq_left ha]; exact he
    · simp [ha]
  refine ⟨(hj.sub hc).sub hd,?_⟩
  simp only [remainderAt]
  have hp : Integrable (fun ω => max (X ω - a) 0 - max (-(a:ℝ)) 0) P := hj.sub hc
  rw [integral_sub hp hd,integral_sub hj hc,hz,sub_zero,integral_const,
    probReal_univ,one_smul]
  rfl

lemma expansion_mean {t : Time} {y k : ℕ}
    (hi₀ : Integrable (anchorDiff N t y) P) (he₀ : (∫ ω, anchorDiff N t y ω ∂P) = 0)
    (hint : ∀ᵐ ω ∂P, ∃ a : ℤ, anchorDiff N t y ω = (a:ℝ))
    (hl : Integrable (fun ω => anchorDiff N t y ω ^ k) P)
    (hk : Even k) (h2 : 2 ≤ k) :
    HasSum (fun a : ℤ => curvature k a * (anchorHinge P N t y a - max (-(a:ℝ)) 0))
      (∫ ω, anchorDiff N t y ω ^ k ∂P) := by
  let X := anchorDiff N t y
  let F := fun a ω => curvature k a * remainderAt a (X ω)
  let f := fun ω => X ω^k+X ω
  have hi (a : ℤ) : Integrable (F a) P := (remainder_average a hi₀ he₀).1.const_mul _
  have hs : ∀ᵐ ω ∂P, HasSum (fun a => F a ω) (f ω) := by
    filter_upwards [hint] with ω hw
    obtain ⟨x,hx⟩ := hw
    change X ω = _ at hx
    simp only [F,f,hx]
    exact lattice_power hk h2 x
  have hf : Integrable f P := hl.add hi₀
  have hg : Integrable (fun ω => ∑' a, F a ω) P :=
    hf.congr (hs.mono fun _ hω => hω.tsum_eq.symm)
  have hw := hasSum_integral_of_dominated_convergence F
    (fun a => (hi a).aestronglyMeasurable)
    (fun a => Eventually.of_forall fun ω => le_of_eq (Real.norm_of_nonneg
      (mul_nonneg (curvature_nonneg hk a) (remainder_nonneg a (X ω)))))
    (hs.mono fun _ hω => hω.summable) hg hs
  have he : (∫ ω, f ω ∂P) = ∫ ω, anchorDiff N t y ω ^ k ∂P := by
    unfold f
    rw [integral_add hl hi₀,he₀,add_zero]
  rw [he] at hw
  refine hw.congr_fun fun a => ?_
  simp only [F,X,integral_const_mul,(remainder_average a hi₀ he₀).2]

end TetrominoDeposition.Sh.AnchorMoment
