/-
Le Chen. P:sh-chord B2. Tilted optimization implements the prescribed gain in displacement.
Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.ChordEdge.Joining.Winner
public import TetrominoDeposition.Sh.ChordEdge.Joining.Reach

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.ChordEdge.Joining

open Graphical Cell

variable {Ω : Type*} {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark}
  {r v M C ε H a A : ℝ}

open Boxes

variable {s : ℝ} {ω : Ω}

lemma compare (hn : good (N ω)) (hd : exactDepth (N ω)) {x q : ℤ}
    (hp : passage (N ω) (B ω) 0 (chordTime μ r) x 0 = ↑q) (u : ℝ) :
    (q:ℝ) + u*x ≤ ((win μ N B r u ω).2:ℝ) + u * move μ N B r u ω := by
  rw [(win_spec hn hd B μ r u).2]
  have hl : leg (N ω) (B ω) 0 (chordTime μ r) x 0 u (q + u*x) :=
    ⟨q,hp.ge,by simp⟩
  exact hl.to_output (v:=initialWindow _) hn hd

lemma favour (hn : good (N ω)) (hd : exactDepth (N ω)) (hs : s = -1 ∨ s = 1)
    (hr : 0 < r) (hM : 0 < M) (hA : 0 < A) (hH : 0 ≤ H)
    (he : H + 2*C ≤ A*ε)
    (ho : Offer (N ω) (B ω) (chordTime μ r) v M r s a H)
    (hw : X μ N B v r ω + Y μ N B v r ω ≤ C*M) :
    (a-ε)*r ≤ s*move μ N B r (A*M/r*s) ω := by
  let u := A*M/r*s
  obtain ⟨hp,hq⟩ := win_spec hn hd B μ r 0
  rw [zero_mul,add_zero] at hq
  obtain ⟨x,q,hx,hp',hm⟩ := exchange_offer hs hH hM.le hn ho hp hq
  have hc := compare hn hd hp' u
  have hu : ((win μ N B r u ω).2:ℝ) ≤ chordScore μ N B r 0 0 ω :=
    flat_upper hn hd (win_spec hn hd B μ r u).1
  have hw' : chordScore μ N B r 0 0 ω - r*v ≤ X μ N B v r ω :=
    (le_max_left _ _).trans (le_X (zero_site r) ω)
  have hy : 0 ≤ Y μ N B v r ω := le_max_right _ _
  have ht : 0 < A*M/r := by positivity
  have hh : A*M/r * (ε*r) = A*ε*M := by field_simp
  have hg : (A*M/r) * (s*x) ≤ (A*M/r) * (s*move μ N B r u ω) + A*ε*M := by
    rw [← mul_assoc,← mul_assoc _ s (move _ _ _ _ _ _)]
    change (u*x:ℝ) ≤ u*move μ N B r u ω + A*ε*M
    linarith [mul_le_mul_of_nonneg_right he hM.le]
  apply le_of_mul_le_mul_left _ ht
  change _ ≤ A*M/r * (s*move μ N B r u ω)
  linarith only [hh,hg,mul_le_mul_of_nonneg_left hx ht.le]

lemma win_cost (hn : good (N ω)) (hd : exactDepth (N ω)) (hs : s = -1 ∨ s = 1)
    (hr : 0 < r) (hM : 0 < M) (hA : 0 < A) (v : ℝ) :
    ‖loss μ N B v r (A*M/r*s) ω‖ ≤ Y μ N B v r ω +
      (2*A*M/r) * (radius μ N B r chordRight ω + radius μ N B r chordLeft ω) := by
  let u := A*M/r*s
  let R := radius μ N B r chordRight ω
  let L := radius μ N B r chordLeft ω
  have hR : 0 ≤ R := Nat.cast_nonneg _
  have hL : 0 ≤ L := Nat.cast_nonneg _
  have hb (w : ℝ) : |move μ N B r w ω| ≤ R + L := by
    have he : -L ≤ move μ N B r w ω ∧ move μ N B r w ω ≤ R :=
      within hn (win_spec hn hd B μ r w).1
    exact abs_le.mpr ⟨by linarith [he.1],by linarith [he.2]⟩
  have hu : |u| = A*M/r := by
    unfold u
    rw [abs_mul,abs_of_pos (by positivity : 0 < A*M/r)]
    rcases hs with rfl | rfl <;> norm_num
  have hb' (w : ℝ) : |u*move μ N B r w ω| ≤ A*M/r * (R+L) := by
    rw [abs_mul,hu]
    exact mul_le_mul_of_nonneg_left (hb w) (by positivity)
  obtain ⟨hp,he⟩ := win_spec hn hd B μ r 0
  rw [zero_mul,add_zero] at he
  have hy : r*v - (win μ N B r 0 ω).2 ≤ Y μ N B v r ω := by rw [he]; exact le_max_left _ _
  have hh : 0 ≤ Y μ N B v r ω := le_max_right _ _
  have hc := compare hn hd hp u
  change ((win μ N B r 0 ω).2:ℝ) + u*move μ N B r 0 ω ≤ _ at hc
  change ‖max (r*v - (win μ N B r u ω).2) 0‖ ≤ Y μ N B v r ω + (2*A*M/r)*(R+L)
  rw [Real.norm_of_nonneg (le_max_right _ _)]
  refine max_le ?_ (by positivity)
  rw [show 2*A*M/r = 2*(A*M/r) by ring]
  linarith [(abs_le.mp (hb' 0)).1,(abs_le.mp (hb' u)).2]

end TetrominoDeposition.Sh.ChordEdge.Joining
