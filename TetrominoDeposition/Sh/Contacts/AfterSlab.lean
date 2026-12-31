/-
Le Chen. T:sh-order. Two high labels after the slab force two fast subpaths with
disjoint keys. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Contacts.TopPrefix
public import TetrominoDeposition.Sh.AnchorTestsTarget

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.Sh.Contacts

open Graphical Shells
open Anchor (pay used)
open AnchorTest (fast twoFast)

variable {n : Counts} {s t u ℓ : Time} {A B : Sources} {a i : ℤ} {d v w gain : ℝ}

/-- Each high prefix furnishes its own fast subinterval. They may differ
in both endpoints. Only inclusion of used keys is needed to transfer
disjointness from the full prefixes. -/
lemma no_both_after_slab (hp : PathMaxima) (hc : CutLaw) (hn : good n)
    (hst : s ≤ t) (hAB : Separated A B)
    (left : ∀ p, topPrefix n t s A p → ∀ z ∈ A, p.start = z.1 →
      d ≤ pay p + continuation n s p.finish + z.2 →
      ∃ r, used n r ⊆ used n p ∧ fast n v u ℓ i w gain r)
    (right : ∀ q, topPrefix n t s B q → ∀ z ∈ B, q.start = z.1 →
      d ≤ pay q + continuation n s q.finish + z.2 + a →
      ∃ r, used n r ⊆ used n q ∧ fast n v u ℓ i w gain r)
    (hex : ¬ twoFast n v u ℓ i w gain) :
    ¬ Both n t s A B a d := by
  intro e
  obtain ⟨p,q,htp,htq,hd,⟨z,hz,hp0,hp1⟩,⟨y,hy,hq0,hq1⟩⟩ :=
    e.disjoint_prefixes hp hc hn hst hAB
  obtain ⟨p',hs₁,hf₁⟩ := left p htp z hz hp0 hp1
  obtain ⟨q',hs₂,hf₂⟩ := right q htq y hy hq0 hq1
  exact hex ⟨p',q',hd.mono hs₁ hs₂,hf₁,hf₂⟩

end TetrominoDeposition.Sh.Contacts
