/-
Le Chen. Joining a displacement and its reflection at zero slope. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.SteerPass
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

variable {a p u B D q R s C : ℝ} {x y z : ℤ}

lemma success_join {ω : Ω} (h₁ : ω ∈ X.success 0 a u B x y)
    (h₂ : ω ∈ X.success a p u D y z) (hn : good (X.N ω)) (ha : 0 ≤ a) (hp : 0 ≤ p) :
    ω ∈ X.success 0 (a+p) u (B+D) x z := by
  obtain ⟨b,hb,hb'⟩ := h₁
  obtain ⟨d,hd,hd'⟩ := h₂
  have hd₁ : X.HasScore (0+a) p u y z ω d := by rwa [zero_add]
  obtain ⟨q,hq,hq'⟩ := hb.join hd₁ hn le_rfl ha hp
  exact ⟨q,hq,by linarith only [hb',hd',hq']⟩

lemma failure_join (hk : X.KernelInput) (ha : 0 ≤ a) (hp : 0 ≤ p) (y : ℤ) :
    X.law.real (X.failure 0 (a+p) u (B+D) x z) ≤
      X.law.real (X.failure 0 a u B x y) + X.law.real (X.failure a p u D y z) := by
  refine le_trans ?_ (measureReal_union_le _ _)
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hk.1] with ω hω h'
  by_contra hn
  have hs := not_or.mp hn
  exact h' (success_join (not_not.mp hs.1) (not_not.mp hs.2) hω.1 ha hp)

/-- Doubling one successful slab with a reflected displacement fixes
the centre at zero without adding randomization to the clock space. -/
lemma steering_finish (h : LineInput.{v}) (hk : X.KernelInput)
    (ha : 0 ≤ a) (hR : 0 ≤ R) (hB : 0 ≤ B)
    (hs : a ≤ C*(s+D)) (hc : B ≤ C*D) (i : ℤ)
    (hp : ∀ x : ℤ, |(x:ℝ)-i| ≤ R → X.law.real (X.failure 0 a u B x 0) ≤ 1/8) :
    X.Steering (2*C) u s D R := by
  by_cases hu : u = 0
  · subst u
    refine ⟨a+a,⟨add_nonneg ha ha,by linarith only [hs]⟩,0,fun _ => rfl,?_⟩
    intro x hx
    have h₁ := failure_join (u := 0) (B := B) (D := B) (x := x) (z := 0) hk ha ha (-i)
    rw [failure_law h hk le_rfl ha, failure_law h hk ha ha,sub_zero,
      failure_prob h hk le_rfl ha 0 B (-i),X.success_reflect h a B i,
      ← failure_prob h hk le_rfl ha] at h₁
    have hx' : |((x - -i : ℤ):ℝ)-i| ≤ R := by
      simpa only [Int.cast_sub,Int.cast_neg,Int.cast_add,Int.cast_zero,sub_zero,sub_neg_eq_add,
        add_sub_cancel_right] using hx
    have hi := hp i (by simpa using hR)
    have h₂ := h₁.trans (add_le_add (hp _ hx') hi)
    rw [failure_prob h hk le_rfl (add_nonneg ha ha)] at h₂
    refine le_trans (b := X.law.real (X.success 0 (a+a) 0 (B+B) x 0))
      (by linarith only [h₂]) (measureReal_mono ?_)
    rintro ω ⟨v,hv,hv'⟩
    exact ⟨v,hv,by linarith only [hv',hc]⟩
  refine ⟨a,⟨ha,by linarith only [ha,hs]⟩,i,fun he => (hu he).elim,?_⟩
  intro x hx
  have he := hp x hx
  rw [failure_prob h hk le_rfl ha] at he
  refine le_trans (b := X.law.real (X.success 0 a u B x 0))
    (by linarith only [he]) (measureReal_mono ?_)
  rintro ω ⟨v,hv,hv'⟩
  exact ⟨v,hv,by linarith only [hv',hc,hB]⟩

end Diagram

end TetrominoDeposition.Ages
