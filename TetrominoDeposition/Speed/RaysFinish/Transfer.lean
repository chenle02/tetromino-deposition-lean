/-
Le Chen. Transfer the entire box violation through the slab reader. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Speed.RaysAssembly.Interfaces
public import TetrominoDeposition.Speed.GradientSubadd
public import TetrominoDeposition.Ages.KernelReader

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
namespace TetrominoDeposition.Speed.RaysFinish
open Graphical Cell Ages Rays

universe v
variable {Ω : Type v} [MeasurableSpace Ω] (X : Diagram Ω)

/-- One event for the entire box, including all reachable scores. -/
def breach (u ν h T A ε a : ℝ) (p : ℤ) : Set Ω :=
  {ω | ∃ x y : ℤ, box ν A T (D X u T) x y ∧
    ∃ q : ℝ, X.HasScore a T u (x+p) (y+p) ω q ∧
      D X u T * ε < q - T * X.speed u + h/4 * |(x:ℝ)-y-T*ν|}

lemma breach_law (u ν h T A ε a : ℝ) (ha : 0 ≤ a) (p : ℤ) :
    X.law.real (breach X u ν h T A ε a p) =
    X.law.real (breach X u ν h T A ε 0 0) := by
  let U := {f : ClockField | ∃ x y k : ℤ, Diagram.reads (X.physical T) f x y k ∧
      box ν A T (D X u T) x y ∧ D X u T * ε <
      X.d*k-X.drift*T+u*((x:ℝ)-y)-T*X.speed u+h/4*|(x:ℝ)-y-T*ν|}
  obtain ⟨hm,hr⟩ := X.kernel_reader lineInput.{v} T
  have hU : MeasurableSet U := by
    simp only [U,ofPred_exists,ofPred_and]
    exact MeasurableSet.iUnion fun x => MeasurableSet.iUnion fun y =>
      MeasurableSet.iUnion fun k => (hm x y k).inter ((MeasurableSet.const _).inter (MeasurableSet.const _))
  let W := fun (s : ℝ) (i : ℤ) ω (b : Tag) => X.piece s T ω (b.1+i,b.2)
  have he (s : ℝ) (hs : 0 ≤ s) (i : ℤ) :
      breach X u ν h T A ε s i =ᵐ[X.law] W s i ⁻¹' U := by
    filter_upwards [hr s hs i] with ω hω
    simp only [breach,U,W,mem_preimage,mem_ofPred_eq,hω,Diagram.HasScore,Int.cast_add,
      add_sub_add_right_eq_sub]
    constructor
    · rintro ⟨x,y,hbox,_,⟨k,hk,rfl⟩,hle⟩
      exact ⟨x,y,k,hk,hbox,hle⟩
    rintro ⟨x,y,k,hk,hbox,hle⟩
    exact ⟨x,y,hbox,_,⟨k,hk,rfl⟩,hle⟩
  rw [measureReal_congr (he a ha p),measureReal_congr (he 0 le_rfl 0)]
  exact congrArg ENNReal.toReal (((X.kernel_shift_law a T p).trans
    (X.kernel_shift_law 0 T 0).symm).measure_mem_eq hU)

lemma real_mono {E F : Set Ω} (he : E ≤ᵐ[X.law] F) :
    X.law.real E ≤ X.law.real F := by
  exact ENNReal.toReal_mono (measure_ne_top X.law F) (measure_mono_ae he)

lemma breach_small {u ν h A ε δ : ℝ} (hc : Cost X u ν h)
    (hA : 0 < A) (hε : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ T : ℝ in atTop, 0 < D X u T → ∀ a : ℝ, 0 ≤ a → ∀ p : ℤ,
      X.law.real (breach X u ν h T A ε a p) ≤ δ := by
  obtain ⟨R,hlim,hh⟩ := hc A hA
  filter_upwards [hh,hlim.eventually_lt_const (mul_pos hδ hε)] with T hR hl
  intro hd a ha p
  rw [breach_law X u ν h T A ε a ha p]
  have hsub : breach X u ν h T A ε 0 0 ≤ᵐ[X.law] {ω | ε ≤ |R T ω|} := by
    filter_upwards [hR.2] with ω hw
    rintro ⟨x,y,hb,q,hq,hgt⟩
    rw [add_zero,add_zero] at hq
    exact (le_of_lt (lt_of_mul_lt_mul_left (hgt.trans_le (hw x y hb q hq)) hd.le)).trans
      (le_abs_self _)
  have hmark := mul_meas_ge_le_integral_of_nonneg (μ := X.law) (f := fun ω => |R T ω|)
    (Eventually.of_forall fun _ => abs_nonneg _) hR.1.abs ε
  refine (real_mono X hsub).trans ?_
  apply le_of_mul_le_mul_right _ hε
  rw [mul_comm]
  exact hmark.trans hl.le

end TetrominoDeposition.Speed.RaysFinish
