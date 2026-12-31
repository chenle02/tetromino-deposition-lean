/- Le Chen. R3. Replacing the middle. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.Refill.Compare

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function
open scoped NNReal ENNReal Classical Topology

namespace TetrominoDeposition.Sh.Refill.Box
open Graphical Shells Anchor Exchange Cuts CuttingPlanarity
open Shells.Variables (Scales radius)
universe u v

variable {Q : Box} {o : Cut} {m n : Counts} {v D₀ C₁ C₂ C₃ L δ ε C : ℝ}
  {p : Bool → History} {S : Scales}

lemma encounter (hm : good m) (hn : good n) (hf : Q.Framed) (ha : Q.Outside m n)
    (ho : Q.Original o m v D₀ C₁ δ ε p) (hw : Witness Q.d m o L p)
    (hB : 0 < Q.B) (hW : 0 < Q.W) (hD : 30 ≤ Q.D)
    (h₁ : 1 ≤ C₁) (h₂ : 1 ≤ C₂) (h₃ : C₂ ≤ C₃)
    (href : ∀ J, ∃ i, Q.Reference m n (listOf Q.d J) v C₁ C₂ (p J) i)
    (hpass : Q.Pass n v C₃ p)
    (hsl : slack C₁ C₂ C₃ * Q.B ≤ C * S.B (6*Q.r))
    (hcost : C₃ * Q.B ≤ C * S.B (6*Q.r))
    (hstay : 2*C₃*Q.W ≤ C * S.W (6*Q.r))
    (hwide : (C₁+1)*Q.W ≤ C * S.W (6*Q.r))
    (hfit : S.W (6*Q.r) ≤ 6*Q.W) :
    Q.Encounter S n v C := by
  have hp (J : Bool) : path m Q.start stop (p J) := (href J).choose_spec.old
  choose f h using rebuild hm hn hf ha hB hW hD h₁ h₂ h₃ href hpass
  refine ⟨f,?_,?_⟩
  · change (Q.front (f true) Q.left).Apart (Q.front (f false) Q.left) none
    rw [(h true).2.1,(h false).2.1]
    exact apart hf hw ho hp
  intro J
  obtain ⟨⟨hpath,a,⟨i,hj,he⟩,hlo,hhi⟩,hl,hr,hmid⟩ := h J
  have hedges := same_edges (hp J) hpath hl hr
  have hleft := hedges.1 Q.left ⟨hf.start,le_rfl⟩
  have hright := hedges.2 Q.right ⟨le_rfl,hf.stop⟩
  refine ⟨⟨hpath,a,⟨i,hj,he⟩,hlo,hhi.trans hsl⟩,
    confine hf ho J rfl (hp J) hpath hl hr ?_ hwide,?_,?_⟩
  · exact fun t ht => le_trans (hmid t ht) hstay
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
    have hW' : C₃*Q.W ≤ C*S.W (6*Q.r) := by nlinarith
    obtain ⟨hln,hrn⟩ := hpass.1 J c x hpt
    rw [hleft,hright]
    exact ⟨rescale_link hln hW' hcost,rescale_link hrn hW' hcost⟩

end TetrominoDeposition.Sh.Refill.Box
