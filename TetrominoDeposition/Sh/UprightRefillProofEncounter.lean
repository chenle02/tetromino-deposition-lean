/-
Le Chen. T:sh-order, I13 R3. L:sh-i13. Replacing the middle. Adapted from
Sh.Refill.Encounter (SQ2). Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightRefillProofCompare

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function
open scoped NNReal ENNReal Classical Topology

namespace TetrominoDeposition.Sh.Upright.Refill.Box
open Graphical Shells Anchor Exchange Cuts CuttingPlanarity
open Shells.Variables (Scales radius)
universe u v

variable {Q : Box} {o : Cut} {m n : Counts} {v D₀ C₁ C₂ C₃ L δ ε C : ℝ}
  {p : Bool → History} {S : Scales}

def slack (C₁ C₂ C₃ : ℝ) := 1 + loss C₁ C₂ C₃

lemma encounter (hf : Q.Framed)
    (ho : Q.Original o m v D₀ C₁ δ ε p) (hw : WitnessPair Q.d m o L p)
    (hD : 30 ≤ Q.D) (hW : 0 < Q.W) (hL : L ≤ Q.B)
    (hkeep : Q.Keep m n (loss C₁ C₂ C₃) C₃ p)
    (hpass : Q.Pass n v C₃ p)
    (hsl : slack C₁ C₂ C₃ * Q.B ≤ C * S.B (6*Q.r))
    (hcost : C₃ * Q.B ≤ C * S.B (6*Q.r))
    (hstay : C₃*Q.W ≤ C * S.W (6*Q.r))
    (hwide : (C₁+1)*Q.W ≤ C * S.W (6*Q.r))
    (hfit : S.W (6*Q.r) ≤ 6*Q.W) :
    Q.Encounter S n v C := by
  choose f h using rebuild hf hw hkeep
  have hp (J : Bool) := (h J).1.1
  refine ⟨f,retained_early hf hw ho hp (fun i => (h i).2),?_⟩
  intro J
  obtain ⟨⟨hpath,a,M,hi,hm,hhi⟩,hk⟩ := h J
  have hleft := hk.1 Q.left hf.left_on (.inl le_rfl)
  have hright := hk.1 Q.right hf.right_on (.inr le_rfl)
  refine ⟨⟨hpath,a,M,hi,hm,hhi.trans ?_⟩,confine hf ho J hk hstay hwide,?_,?_⟩
  · unfold slack at hsl
    linarith
  · have hq : path n Q.left Q.right ((f J).restrict Q.left Q.right) :=
      restrict_across hpath.1 (pre_layer _ _) (post_layer _ _)
        ⟨hpath.2.1.trans_le hf.start,hf.marks,hf.stop.trans_eq hpath.2.2.symm⟩
    have hh : ((f J).restrict Q.left Q.right).finish = (p J).site Q.right :=
      (site_piece hpath.1.2.2.2.1 ⟨hf.marks,le_rfl⟩).trans hright
    exact (neg_le_neg hcost).trans (hpass.2 _ _ _ hq (.inr ⟨rfl,rfl,J,hleft,hh⟩))
  · intro c x hc ht hx
    have hpt : Q.point 1 c x := by
      have htime := mem_Icc.mp ht
      refine ⟨hc,abs_le.mpr ?_,?_⟩
      · constructor <;> linarith [hf.positive]
      · nlinarith
    obtain ⟨hln,hrn⟩ := hpass.1 J c x hpt
    rw [hleft,hright]
    exact ⟨rescale_link hln hstay hcost,rescale_link hrn hstay hcost⟩

end TetrominoDeposition.Sh.Upright.Refill.Box
