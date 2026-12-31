/-
Le Chen. The smaller fluctuation power on the sticky clock. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.PowerSavingTarget
public import TetrominoDeposition.Cell.MeanTailClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace PowerSaving

variable {Ω : Type*} [MeasurableSpace Ω]

lemma root {P : Measure Ω} {F : Ω → ℝ} {B : ℝ} (hm : AEStronglyMeasurable F P) (hB : 0 ≤ B)
    (hi : Integrable (fun ω => (F ω)^4) P) (hb : (∫ ω, (F ω)^4 ∂P) ≤ B^4) :
    MemLp F 4 P ∧ (eLpNorm F 4 P).toReal ≤ B := by
  have he : ∀ ω, ‖F ω‖^(ENNReal.toReal 4) = (F ω)^4 := fun ω => by
    rw [show ENNReal.toReal 4 = ((4:ℕ):ℝ) by norm_num,Real.rpow_natCast,Real.norm_eq_abs]
    exact Even.pow_abs (by decide) _
  have hp : MemLp F 4 P := by
    rw [← integrable_norm_rpow_iff hm (by norm_num) (by norm_num)]
    simpa only [he] using hi
  refine ⟨hp,?_⟩
  rw [hp.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  simp only [he]
  have h₀ : 0 ≤ ∫ ω, (F ω)^4 ∂P := integral_nonneg fun ω => by positivity
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg h₀ _)]
  refine (Real.rpow_le_rpow h₀ hb (by norm_num)).trans_eq ?_
  rw [show (ENNReal.toReal 4)⁻¹ = ((4:ℕ):ℝ)⁻¹ by norm_num]
  exact Real.pow_rpow_inv_natCast hB (by norm_num)

/-- The centred sticky score is √α times the centred physical score. -/
lemma units (X : Ages.Diagram Ω) {s : ℝ} (hs : 0 ≤ s) (u : ℝ) (y : ℤ) (ω : Ω) :
    X.score 0 s u y ω - s * X.speed u =
      X.d * scoreError X.law X.N X.B (X.physical s) (u/X.d) y ω := by
  have hα := X.pos
  have hd : 0 < X.d := Real.sqrt_pos.mpr hα
  have hsq : X.d*X.d = (X.α:ℝ) := Real.mul_self_sqrt hα.le
  have hw : X.slab 0 s = initialWindow (X.physical s) := by
    apply Subtype.ext
    simp [Ages.Diagram.slab,moveWindow,initialWindow,Ages.Diagram.physical]
  have ht : ((X.physical s : Time) : ℝ) = s/(X.α:ℝ) :=
    Real.coe_toNNReal _ (div_nonneg hs hα.le)
  unfold Ages.Diagram.score Ages.Diagram.speed scoreError scoreFromZero
  rw [hw,ht]
  change _ = X.d*(lineScore (X.N ω) (marks (X.B ω)) y _ .output (u/X.d) - _)
  have hv : s*(velocity X.law X.N (marks ∘ X.B) (u/X.d)/X.d) =
      X.d*(s/(X.α:ℝ)*velocity X.law X.N (marks ∘ X.B) (u/X.d)) := by
    rw [← hsq]; field_simp
  linear_combination -hv

end PowerSaving

universe v

theorem powerSavingSupply : PowerSavingSupply.{v} := by
  intro chord edge α hα
  obtain ⟨ω,hω,hω',he⟩ := edge α hα 1 one_pos
  obtain ⟨γ,C,hγ,hγ',hC,hc⟩ := chord α hα 1 ω one_pos hω hω'
  have hd : 0 < √(α:ℝ) := Real.sqrt_pos.mpr hα
  refine ⟨√(α:ℝ)*(ω/8),γ,√(α:ℝ)*C*(1/(α:ℝ))^(1/2-γ),by positivity,hγ,hγ',by positivity,?_⟩
  intro Ω _ X hX s hs u hu y F
  subst hX
  have hs₀ := zero_le_one.trans hs
  have ht : ((X.physical s : Time) : ℝ) = 1/(X.α:ℝ)*s := by
    rw [one_div_mul_eq_div]; exact Real.coe_toNNReal _ (div_nonneg hs₀ hα.le)
  have ht' : 1 ≤ ((X.physical s : Time) : ℝ) := by
    rw [ht]; exact one_le_mul_of_one_le_of_one_le ((one_le_div hα).mpr X.α.2.2) hs
  have hu' : |u/X.d| ≤ ω*1/8 := by
    rw [abs_div,abs_of_pos (show 0 < X.d from hd),div_le_iff₀ (show 0 < X.d from hd)]
    refine hu.trans_eq ?_
    change X.d*(ω/8) = _
    ring
  obtain ⟨hi,hb⟩ := hc Ω X.law X.N X.B X.clocks (he Ω X.law X.N X.B X.clocks) _ ht' _ hu' y
  have hF : F = fun x => X.d * scoreError X.law X.N X.B (X.physical s) (u/X.d) y x :=
    funext (PowerSaving.units X hs₀ u y)
  have hm : Integrable (scoreError X.law X.N X.B (X.physical s) (u/X.d) y) X.law :=
    (Competition.score_int X.clocks (X.physical s) y (u/X.d)).sub (integrable_const _)
  rw [hF]
  refine PowerSaving.root (hm.const_mul _).aestronglyMeasurable (by positivity) ?_ ?_
  · simpa only [mul_pow] using hi.const_mul (X.d^4)
  · simp only [mul_pow,integral_const_mul]
    refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq ?_
    rw [ht,Real.mul_rpow (by positivity) hs₀]
    unfold Ages.Diagram.d
    ring

end TetrominoDeposition.Cell
