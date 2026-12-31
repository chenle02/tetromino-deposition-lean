/-
Le Chen. Three tests at zero slope in physical units. Book, Chapters 14, 15 and 16.
-/
module

public import TetrominoDeposition.Cell.PhysicalTestTests
public import TetrominoDeposition.Cell.PhysicalTestExcess
public import TetrominoDeposition.Cell.PhysicalTestLower
public import TetrominoDeposition.Ages.PathProof

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical Ages Shells.Variables

namespace PhysicalTest

universe u

lemma allowance {α : unitInterval} (hα : 0 < (α:ℝ)) {a : ℝ} (ha : a ∈ Ioc (0:ℝ) (1/4))
    (hi : TestInput.{u} α a) : PhysicalAllowance.{u} α := by
  obtain ⟨η,A,c,C,hη,hA,hc,hC,hh⟩ := conditionalPathTest.{u} α hα a ha hi
  refine ⟨η,A,c,C,hη.1,hA,hc,hC,?_⟩
  intro Ω m P prob N M hcl
  let X : Diagram Ω := ⟨α,hα,P,prob,N,M,hcl⟩
  intro v d t h K ht hh₀ hh₁ hK htest
  have hs := to_sticky X hh₀ hK htest
  have htst := hh Ω X rfl
  obtain ⟨hb,ξ,hξ,htails⟩ := htst 0 (by rw [abs_zero]; exact ha.1.le)
    (duration X t) ht (X.d*h) ⟨hh₀,hh₁⟩ (X.d*K) hK hs
  refine ⟨?_,?_⟩
  · rw [bend, mul_left_comm A, mul_le_mul_iff_right₀ X.d_pos] at hb
    exact hb
  intro z hz
  obtain ⟨hu,hl⟩ := htails (duration X t) le_rfl z hz
  rw [hξ rfl, ratio] at hu
  rw [neg_mul] at hu hl
  constructor
  · intro i j hij hw
    obtain ⟨_,_,_,_,hsup⟩ := hi.2
    have hg := (hsup Ω X rfl).1.1.mono (fun _ he => he.1)
    exact (upper X hg t h K z i j).trans (hu i j hij hw)
  · intro s hst y
    have he := lower X hi.1 s y K z (duration X t - duration X s)
    exact he.trans_le (hl _ ⟨duration_nonneg X s, duration_le X hst⟩)

end PhysicalTest

end TetrominoDeposition.Cell
