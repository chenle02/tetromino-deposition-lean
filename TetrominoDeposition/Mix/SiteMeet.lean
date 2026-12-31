/-
Le Chen. A box that may lie across the cut r. A near site at the cut
stays near after the redraw, with a larger allowance, or it is close to the box, and then some
near site of the new clocks is close to the box too. Only displacements on the old clocks are
used: below its last meeting with the box a path of the new clocks is a path of the old ones.
Book, Chapter 19, L:mix-count with E:mix-22.
-/
module

public import TetrominoDeposition.Mix.SiteRise

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Mix

open Graphical (Counts Time good ring)

variable {d W : ℝ} {n n' : Counts} {w w' : Noise} {a b r s t u₀ T : Time} {e : Bool}
  {x x₀ y z i : ℤ} {c : List ℤ} {q : ℝ}

section Pair

variable (hw : ∀ i, IsCadlag (w i)) (hw' : ∀ i, IsCadlag (w' i))
  (S : SameOutside a b x₀ W n n' w w')

include hw hw' S

/-- The last meeting of a path that starts below the top of the box, for any position of its end. -/
theorem SameOutside.last_from (hb : before e u₀ t) (ht : t ≤ b)
    (k : NoiseRoute d n' w' u₀ e t x c y q) :
    NoiseRoute d n w u₀ e t x c y q ∨ |(y:ℝ) - x₀| ≤ W + 1 ∨
      ∃ (s : Time) (f : Bool) (z : ℤ) (c' : List ℤ) (q' : ℝ), s ≤ b ∧ before f u₀ s ∧
        |(z:ℝ) - x₀| ≤ W + 1 ∧ NoiseRoute d n w u₀ f s z c' y q' := by
  induction k with
  | @stop e t x no =>
    by_cases hx : |(x:ℝ) - x₀| ≤ W
    · exact Or.inr (Or.inl (by linarith))
    · left
      rw [S.wait hw hw' hx hb]
      exact .stop fun v hv hg => no v hv ((S.1 x v (Or.inl (not_le.1 hx))).1 hg)
  | @step e t x v j rest y q hv hit last hj tail ih =>
    have hv' := window_bounds hv
    rcases ih hv'.1 (hv'.2.trans ht) with old | meet
    · by_cases hx : |(x:ℝ) - x₀| ≤ W
      · refine Or.inr (Or.inr ⟨v,false,x+j,rest,q,hv'.2.trans ht,hv'.1,?_,old⟩)
        have h2 : |(j:ℝ)| ≤ 1 := by rcases hj with rfl | rfl | rfl <;> simp
        calc |((x+j : ℤ):ℝ) - x₀| = |((x:ℝ) - x₀) + j| := by push_cast; ring_nf
          _ ≤ _ := (abs_add_le _ _).trans (add_le_add hx h2)
      · exact Or.inl (S.hop hw hw' hx hv hit last hj old)
    · exact Or.inr meet

end Pair

/-- **A box below the cut.** Every near site stays near. -/
lemma BoxPair.keep_site {A : Time} {K G h : ℝ} (P : BoxPair d n n' w w' A a b x₀ W K G)
    (hG : 0 ≤ G) (hr : b ≤ r) (hT : r ≤ T) (hi : siteNear d n w T r y h i) :
    siteNear d n' w' T r y (h + 2*(2*K + G)) i := by
  obtain ⟨c,v,k,hv⟩ := hi.route P.old
  have k' : NoiseRoute d n' w' r true T y c i v :=
    P.same.symm.high P.newPath P.oldPath (e := true) hT hr k
  refine siteNear_of P.new k' ?_
  have h1 := P.top_near hG (hr.trans hT) y
  have h2 := P.rest_near hG hr i
  linarith [(abs_le.1 h2).1]

/-- **A box with its top above the cut.** The number M bounds the displacement of the old paths
from the sites next to the box down to the cut. -/
theorem BoxPair.move_site {A : Time} {K G h M : ℝ} (P : BoxPair d n n' w w' A a b x₀ W K G)
    (hG : 0 ≤ G) (hab : a ≤ b) (hr : r ≤ b) (hT : b ≤ T) (hM : 0 ≤ M)
    (move : ∀ (s : Time) (f : Bool) (z : ℤ) (c : List ℤ) (k : ℤ) (q : ℝ), s ≤ b → before f r s →
      |(z:ℝ) - x₀| ≤ W + 1 → NoiseRoute d n w r f s z c k q → |(k:ℝ) - z| ≤ M)
    (hi : siteNear d n w T r y h i) :
    siteNear d n' w' T r y (h + 2*(2*K + G)) i ∨ (|(i:ℝ) - x₀| ≤ W + 1 + M ∧
      ∃ k, siteNear d n' w' T r y (h + 2*(2*K + G)) k ∧ |(k:ℝ) - x₀| ≤ W + 1 + M) := by
  obtain ⟨c,v,k,hv⟩ := hi.route P.old
  have top := P.top_near hG hT y
  have far : ∀ j : ℤ, (|(j:ℝ) - x₀| ≤ W + 1 ∨ ∃ (s : Time) (f : Bool) (z : ℤ) (c' : List ℤ)
      (q' : ℝ), s ≤ b ∧ before f r s ∧ |(z:ℝ) - x₀| ≤ W + 1 ∧ NoiseRoute d n w r f s z c' j q') →
      |(j:ℝ) - x₀| ≤ W + 1 + M := by
    rintro j (h1 | ⟨s,f,z,c',q',h1,h2,h3,h4⟩)
    · linarith
    · calc |(j:ℝ) - x₀| = |((j:ℝ) - z) + (z - x₀)| := by ring_nf
        _ ≤ _ := (abs_add_le _ _).trans (by linarith [move s f z c' j q' h1 h2 h3 h4])
  rcases P.same.symm.first P.newPath P.oldPath hr hT hab k with new |
    ⟨s,z,c',q',-,h2,h3,h4,h5,h6,c₂,q₂,h7,h8⟩
  · -- the path misses the box
    left
    refine siteNear_of P.new new ?_
    have g := P.best_near hG (e := true) (zero_le (a := r)) hr i
    rw [closed_rest, closed_rest]
    rw [closed_rest, closed_rest] at hv top
    linarith [(abs_le.1 g).1]
  · -- it meets the box, and from there the new clocks go on in their best way
    right
    refine ⟨far i (Or.inr ⟨s,true,z,c₂,q₂,h2,h3,h4,h7⟩),?_⟩
    obtain ⟨c₁,k₁,q₁,g1,g2⟩ := rest_cut_le (d := d) (w := w') P.new h3 z
    refine ⟨k₁,siteNear_of P.new (h5.append (h2.trans hT) h3 g1) ?_,?_⟩
    · have e1 := layer_ge P.old h7 (show before true r s from h3)
      have e2 := P.best_near hG (e := true) (zero_le (a := s)) h2 z
      rw [closed_rest] at g2 hv
      rw [closed_rest d n' w' r k₁] at g2 ⊢
      rw [closed_rest d n w r i] at hv
      rw [closed_rest, closed_rest] at top
      rw [closed_rest]
      linarith [(abs_le.1 e2).1]
    · refine far k₁ ?_
      rcases P.same.last_from P.oldPath P.newPath (e := true) h3 h2 g1 with old | near | meet
      · exact Or.inr ⟨s,true,z,c₁,q₁,h2,h3,h4,old⟩
      · exact Or.inl near
      · exact Or.inr meet

end TetrominoDeposition.Mix
