/-
Le Chen. T:sh-order, I13 R3. L:sh-i13. Keep the old choices through both faces of the
first mark, even at a ring. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightRefillProofReference
public import TetrominoDeposition.Sh.UprightRefillProofKeep

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function ProbabilityTheory
open scoped NNReal ENNReal Classical Topology

namespace TetrominoDeposition.Sh.Upright.Refill.Box

open Graphical Shells Anchor Exchange Cuts CuttingPlanarity
open Shells.Variables (Scales radius)
universe u v

variable {Q : Box} {m n : Counts} {v L K C : ℝ} {o : Cut} {p : Bool → History}

def RetainedEnds (Q : Box) (q f : History) (w : ℝ) : Prop :=
  (∀ c ∈ Icc Q.start stop, time c ≤ time Q.left ∨ Q.right ≤ c → f.site c = q.site c) ∧
    ∀ c ∈ Icc Q.start stop, IsLayer none c →
      f.site c = q.site c ∨ |(f.site c:ℝ) - Q.b.2| ≤ w

lemma Framed.before_visit (hf : Q.Framed) {a : Layer} {x : ℤ} (ha : Q.point 0 a x) :
    time Q.left < time a := by
  have h := (strip.mp ha.2.1).1
  unfold lo at h
  change Q.b.1-15*Q.r-Q.d.H < _
  linarith [hf.positive]

/-- Choose the prefix reconstruction at first entry. In the absence
of any visit the old witness is itself available. -/
lemma rebuild (hf : Q.Framed) (hw : WitnessPair Q.d m o L p)
    (hkeep : Q.Keep m n K C p) (J : Bool) :
    ∃ f, Q.d.near n J (L+K*Q.B) f ∧ Q.RetainedEnds (p J) f (C*Q.W) := by
  have hp := witness_near hw J
  obtain ⟨ha,hb⟩ := hkeep J _ _ hp
  rcases (Q.visits (p J)).eq_empty_or_nonempty with h|h
  · exact ⟨_,ha h,fun _ _ _ => rfl,fun _ _ _ => .inl rfl⟩
  obtain ⟨a,b,ha,-,-,⟨f,hf',hfront,hback,hmid⟩,-⟩ := hb h
  have h₁ (c : Layer) (hc : c ∈ Icc Q.start a) : f.site c = (p J).site c := by
    rw [← site_piece hf'.1.1.2.2.2.1 hc,← site_piece hp.1.1.2.2.2.1 hc]
    exact congrArg (fun q : History => q.site c) hfront
  have h₂ (c : Layer) (hc : c ∈ Icc Q.right stop) : f.site c = (p J).site c := by
    rw [← site_piece hf'.1.1.2.2.2.1 hc,← site_piece hp.1.1.2.2.2.1 hc]
    exact congrArg (fun q : History => q.site c) hback
  refine ⟨f,hf',?_,?_⟩
  · intro c hc ht
    rcases ht with ht|ht
    · exact h₁ _ ⟨hc.1,(lt_time (ht.trans_lt (hf.before_visit ha.1.2))).le⟩
    exact h₂ _ ⟨ht,hc.2⟩
  intro c hc hl
  rcases le_total c a with hca|hca
  · exact .inl (h₁ _ ⟨hc.1,hca⟩)
  rcases le_total Q.right c with hcb|hcb
  · exact .inl (h₂ _ ⟨hcb,hc.2⟩)
  right
  rw [← site_piece hf'.1.1.2.2.2.1 (show c ∈ Icc a Q.right from ⟨hca,hcb⟩)]
  exact hmid c ⟨hl,hca,hcb⟩

end TetrominoDeposition.Sh.Upright.Refill.Box
