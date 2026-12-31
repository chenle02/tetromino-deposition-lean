/-
Le Chen. Failure bounds for prescribed sites and a fresh displacement. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.SteerJoin
public import TetrominoDeposition.Ages.SteerChoice
public import TetrominoDeposition.Ages.SteerVariance
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

open Cell

def Aim (X : Diagram Ω) (u a B δ m S R : ℝ) : Prop :=
  ∀ x : ℤ, X.law.real (X.failure 0 a u B x 0) ≤ δ + (((x:ℝ)-m)^2+S)/R^2

variable {u a B δ m S R k K s D w z : ℝ} {f : ClockField → ℤ}

lemma aim_of_box (hR : 0 < R) (hd : 0 ≤ δ)
    (hp : ∀ x : ℤ, |(x:ℝ)-m| ≤ R → X.law.real (X.failure 0 a u B x 0) ≤ δ) :
    X.Aim u a B δ m 0 R := by
  intro x
  rw [add_zero]
  by_cases hx : |(x:ℝ)-m| ≤ R
  · exact (hp _ hx).trans (le_add_of_nonneg_right (by positivity))
  refine measureReal_le_one.trans (le_add_of_nonneg_of_le hd ((one_le_div (by positivity)).mpr ?_))
  simpa only [sq_abs] using pow_le_pow_left₀ hR.le (le_of_not_ge hx) 2

lemma Aim.step (hp : X.Aim u a B δ m S R) (h : LineInput.{v}) (hk : X.KernelInput)
    (ha : 0 ≤ a) (hs : 0 ≤ s) (hf : Measurable f)
    (hg : X.GoodStart k K u s D w (f ∘ X.record s)) (hc : 0 < k)
    (hw : 0 < w) (hz : 1 ≤ z) :
    X.Aim u (a+s) (B+z*D) (δ+K*Real.exp (-k*z))
      (m+∫ v, (f (X.record s v):ℝ) ∂X.law) (S+(tailMomentConstant k K*w)^2) R := by
  intro x
  let Z := X.chosen f a s
  let A := fun i => X.failure 0 a u B x i
  let g := fun i : ℤ => δ + (((x:ℝ)-i-m)^2+S)/R^2
  have hl := chosen_law hk ha hs hf
  obtain ⟨hi,he⟩ := steer_variance hl hg hc hw δ x m S R
  have h₁ : X.law.real {ω | ω ∈ A (Z ω)} ≤ ∫ ω, g (Z ω) ∂X.law := by
    refine picked_cost (g := g) (A := A) h hl.aemeasurable_fst
      (chosen_reads h hk ha hf s) ?_ (Eventually.of_forall fun _ he => he) hi ?_
    · intro i
      simpa only [zero_add] using! (success_reads h hk le_rfl ha u B x i).compl
    intro i
    unfold A g
    rw [failure_law h hk le_rfl ha]
    simpa only [Int.cast_sub] using hp (x-i)
  have h₂ := chosen_loss hk ha hs hf hg hz
  refine le_trans ?_ ((measureReal_union_le _ _).trans
    ((add_le_add (h₁.trans he) h₂).trans_eq (add_right_comm _ _ _)))
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hk.1] with ω hω h'
  by_contra hn
  have ht := not_or.mp hn
  exact h' (success_join (not_not.mp ht.1) (not_not.mp ht.2) hω.1 ha hs)

end Diagram

end TetrominoDeposition.Ages
