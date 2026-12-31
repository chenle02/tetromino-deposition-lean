/-
Le Chen. Splitting guarded excess at the first crossing of either tilt. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.GuardPenaltyFirst
public import TetrominoDeposition.Ages.GuardCost
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Ages.Diagram

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω} {ω : Ω}
  {e u l ξ B z : ℝ} {G : Finset ℝ} {F : Finset ℤ}

/-- Follow the original excess witness up to the first crossing anywhere
in the box. Its remaining leg is guarded on the translated tail grid. -/
lemma safeExcess_split (hn : good (X.N ω)) (hd : exactDepth (X.N ω))
    (hl : 0 < l) (hB : 0 < B) (hz : 6 < z) (hG : ∀ q ∈ G, q ∈ Icc 0 e)
    (h₀ : 0 ∈ G) (hF : ∀ i ∈ F, ∀ j ∈ F, (i : ℝ)-j ≤ B/l)
    (h : ω ∈ X.safeExcess e u l ξ B z G F) :
    ∃ p : G, ω ∈ firstOn (fun t : G => X.crossAt e u l ξ B F t) p ∧
      0 < (p : ℝ) ∧ ∃ j : ℤ, ω ∈ X.safeExcess (e-p) u l ξ B (z-7+|(j : ℝ)|/2)
        (gridTail G p) (shiftBox F (B/l) (ξ*p) j) := by
  obtain ⟨q,hq,y,hy,hguard,i,c,hc,he⟩ := h
  obtain ⟨p,hp,hpos,hpq⟩ := first_cross_of_excess hn hd hl hB hz hG hq hy hc he
  obtain ⟨x,a,b,ha,hb,hsum⟩ := hc.split_suffix hn hpos.le hpq (hG q hq).2
  have hpen := first_cross_penalty hn hd hG h₀ hp hpos hy hguard hb
  obtain ⟨j,hx⟩ := shiftBox_cover F (div_pos hB hl) (ξ*p) x
  have htail : q-(p : ℝ) ∈ gridTail G p :=
    mem_gridTail.mpr ⟨sub_nonneg.mpr hpq,by rwa [add_sub_cancel]⟩
  have hnext := hguard.inherit hn hG p.property hb
  rw [hsum] at he
  refine ⟨p,hp,hpos,j,q-p,htail,x,hx,hnext,i,a,?_,guard_cost hl hB hF hy hx hpen he⟩
  rwa [show e-(p : ℝ)-(q-p) = e-q by ring]

end TetrominoDeposition.Ages.Diagram
