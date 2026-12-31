/-
Le Chen. T:sh-order, I13 R4. L:sh-i13. Nested tests. Adapted from Sh.Refill.KeepSide
(SQ2). Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightRefillProofReplacement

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

variable {Q : Box} {m n : Counts} {p : Bool → History} {q f : History}
  {C₆ C₇ h : ℝ} {J : Bool} {a b : Layer}

private lemma same_site (hf : path n Q.start stop f) (hq : path m Q.start stop q)
    (he : f.restrict a b = q.restrict a b) (x : Layer) (hx : x ∈ Icc a b) :
    f.site x = q.site x := by
  rw [← site_piece hf.1.2.2.2.1 hx,← site_piece hq.1.2.2.2.1 hx,he]

private lemma inside_site (hf : path n Q.start stop f)
    (hm : (f.restrict a b).Confined none {i | |(i:ℝ)-Q.b.2| ≤ C₇*Q.W})
    (x : Layer) (hx : IsLayer none x) (hh : x ∈ Icc a b) :
    |(f.site x:ℝ)-Q.b.2| ≤ C₇*Q.W := by
  rw [← site_piece hf.1.2.2.2.1 hh]
  exact hm _ ⟨hx,hh⟩

/-- Both compared histories can choose the same retained side. Every new
site on the other side comes from the same witness or the local link. -/
lemma Keep.side (hk : Q.Keep m n C₆ C₇ p)
    (hp : path m Q.start stop (p J))
    (hq : Q.d.near m J h q) (leftSide : Bool) :
    ∃ f, Q.d.near n J (h + C₆*Q.B) f ∧
      ∀ x, IsLayer none x → x ∈ Icc Q.start stop →
        ((if leftSide then age Q.d x < Q.b.1 - 6*Q.r else Q.b.1 + 6*Q.r < age Q.d x) →
          f.site x = q.site x) ∧
        (f.site x = q.site x ∨ f.site x = (p J).site x ∨ |(f.site x:ℝ)-Q.b.2| ≤ C₇*Q.W) := by
  obtain ⟨hmiss,hhit⟩ := hk J q h hq
  rcases (Q.visits q).eq_empty_or_nonempty with hh|hh
  · exact ⟨q,hmiss hh,fun _ _ _ => ⟨fun _ => rfl,.inl rfl⟩⟩
  obtain ⟨a,b,ha,_,hc,⟨f,hf',hl,hr,hc'⟩,g,hg,hl',hr',hc''⟩ := hhit hh
  cases leftSide
  · refine ⟨g,hg,fun x hx h => ?_⟩
    have hr₁ := same_site (Q := Q) hg.1 hq.1 hr' x
    have hl₁ := same_site (Q := Q) hg.1 hp hl' x
    refine ⟨fun he => hr₁ ⟨?_,h.2⟩,?_⟩
    · change Q.b.1 + 6*Q.r < age Q.d x at he
      apply le_of_lt;apply lt_time
      have hi := (abs_le.mp hc.2.1).2
      unfold age at he hi
      linarith
    rcases le_total (after (time b)) x with h'|h'
    · exact .inl (hr₁ ⟨h',h.2⟩)
    rcases le_total x Q.left with h''|h''
    · exact .inr (.inl (hl₁ ⟨h.1,h''⟩))
    exact .inr (.inr (inside_site hg.1 hc'' x hx ⟨h'',h'⟩))
  · refine ⟨f,hf',fun x hx h => ?_⟩
    have hl₁ := same_site (Q := Q) hf'.1 hq.1 hl x
    have hr₁ := same_site (Q := Q) hf'.1 hp hr x
    refine ⟨fun he => hl₁ ⟨h.1,?_⟩,?_⟩
    · change age Q.d x < Q.b.1 - 6*Q.r at he
      apply le_of_lt;apply lt_time
      have hi := (abs_le.mp ha.1.2.2.1).1
      unfold age at he hi
      linarith
    rcases le_total x a with h'|h'
    · exact .inl (hl₁ ⟨h.1,h'⟩)
    rcases le_total Q.right x with h''|h''
    · exact .inr (.inl (hr₁ ⟨h'',h.2⟩))
    exact .inr (.inr (inside_site hf'.1 hc' x hx ⟨h',h''⟩))

end TetrominoDeposition.Sh.Upright.Refill.Box
