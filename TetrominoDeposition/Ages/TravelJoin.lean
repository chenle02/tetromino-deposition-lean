/-
Le Chen. Charging the earlier interval for a deficit after the fresh step. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.Travel
public import TetrominoDeposition.Ages.TravelCost
public import TetrominoDeposition.Ages.SlabCut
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

variable {u a r k K D w σ t L m A B : ℝ} {i j : ℤ}

lemma travel_join {ω : Ω} {q : ℝ} (hn : good (X.N ω)) (ha : 0 ≤ a) (hr : 0 ≤ r)
    (hq : X.HasScore a r u i 0 ω q)
    (hp : ω ∈ X.travel 0 a u σ (A-σ*i) (B-(r*X.speed u-q)) i) :
    ω ∈ X.travel 0 (a+r) u σ A B 0 := by
  obtain ⟨x,p,hp,hx,hb⟩ := hp
  have hq' : X.HasScore (0+a) r u i 0 ω q := by rwa [zero_add]
  obtain ⟨b,he,ht⟩ := hp.join hq' hn le_rfl ha hr
  refine ⟨x,b,he,?_,by linarith only [ht,hb]⟩
  rw [Int.cast_zero,sub_zero]
  linarith only [hx]

lemma travel_cost {I : Ω → ℤ × ℤ} {g q : ℤ × ℤ → ℝ}
    (h : LineInput.{v}) (hk : X.KernelInput) (ha : 0 ≤ a) (hr : 0 ≤ r)
    (hi : AEMeasurable I X.law)
    (hf : ∀ i, X.Reads (X.future a) {ω | I ω = i})
    (he : ∀ᵐ ω ∂X.law, X.HasScore a r u (I ω).1 0 ω (q (I ω)))
    (hg : Integrable (fun ω => g (I ω)) X.law)
    (hp : ∀ i : ℤ × ℤ, X.law.real
      (X.travel 0 a u σ (A-σ*i.1) (B-(r*X.speed u-q i)) 0)ᶜ ≤ g i) :
    X.law.real (X.travel 0 (a+r) u σ A B 0)ᶜ ≤ ∫ ω, g (I ω) ∂X.law := by
  let E := fun i : ℤ × ℤ => (X.travel 0 a u σ (A-σ*i.1) (B-(r*X.speed u-q i)) i.1)ᶜ
  refine travel_picked_cost (A := E) (g := g) h hi hf ?_ ?_ hg ?_
  · intro i
    exact ((X.past_sees h le_rfl ha (zero_add a).le).travel hk le_rfl ha _ _ _ _ _).compl
  · filter_upwards [hk.1,he] with ω hω hq h' h₁
    exact h' (travel_join hω.1 ha hr hq h₁)
  intro i
  unfold E
  rw [travel_law hk le_rfl ha]
  exact hp i

end Diagram

end TetrominoDeposition.Ages
