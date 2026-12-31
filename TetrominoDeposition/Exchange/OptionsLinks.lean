/-
Le Chen. The path estimates at one scale give connections of bounded cost which stay in a
window, with the centre at the origin. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Variables.Paths
public import TetrominoDeposition.Shells.Count.Witness
public import TetrominoDeposition.Shells.Count.Ride
public import TetrominoDeposition.Shells.Interior.LocalWide
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Exchange

open Cell (AxisZ)
open Shells
open Shells.Variables

variable {X : AxisZ} {v r w b T K A gap L L' δ η δ' η' C : ℝ} {a c : Layer} {i k : ℤ}

/-- A path between two times of the range with bounded cost stays in the window. -/
lemma confined_of_paths (hB : BoundedPaths X none v r w b T K A L δ η) {p : History}
    (hp : p.Valid X none) (h1 : nearTime (T*r) p.first) (h2 : nearTime (T*r) p.last)
    (hs : nearSite (K*w) p.start ∨ nearSite (K*w) p.finish) (hc : p.cost v ≤ A*b) :
    p.Confined none (siteWindow 0 (L*w)) := by
  intro d hd
  have ht : nearTime (T*r) d := abs_le.mpr
    ⟨(abs_le.mp h1).1.trans (Interior.time_mono hd.2.1),
      (Interior.time_mono hd.2.2).trans (abs_le.mp h2).2⟩
  have h := ((hB p hp h1 h2 hs).2.2 hc).1 d hd ht
  simpa [siteWindow,nearSite] using h

/-- The least-cost path is a connection in the sense of the count. -/
theorem link_of_paths (hB : BoundedPaths X none v r w b T K A L δ η)
    (hC : Connections X none v r w b T K gap L' δ' η')
    (h : Separated none r w T K gap a c i k) (hA : L' ≤ A) (hb : 0 ≤ b) (hw : 0 ≤ w)
    (h1 : L ≤ C) (h2 : L' ≤ C) : Count.Link v b w C 0 X a c i k := by
  obtain ⟨m,hm,hml⟩ := (hC a c i k h).1
  obtain ⟨-,-,ha,hc,-,hi,-⟩ := h
  obtain ⟨p,hp,hpm⟩ : ∃ p, Endpoints X none a c i k p ∧ p.cost v ≤ m := by
    rcases hm with ⟨-,h⟩ | ⟨p,hp,h,-⟩
    · exact absurd h (WithTop.coe_ne_top)
    · exact ⟨p,hp,(WithTop.coe_injective h).ge⟩
  have hcost : p.cost v ≤ L'*b := hpm.trans ((le_abs_self m).trans hml)
  have hq := confined_of_paths hB hp.1.1 (hp.1.2.1.symm ▸ ha) (hp.1.2.2.symm ▸ hc)
    (.inl (hp.2.1.symm ▸ hi)) (hcost.trans (mul_le_mul_of_nonneg_right hA hb))
  refine ⟨p,hp,fun d hd => ?_,hcost.trans (mul_le_mul_of_nonneg_right h2 hb)⟩
  exact (hq d hd).trans (mul_le_mul_of_nonneg_right h1 hw)

/-- No path between the same ends gains more than the same bound. -/
theorem gain_of_paths (hC : Connections X none v r w b T K gap L' δ' η')
    (h : Separated none r w T K gap a c i k) (hb : 0 ≤ b) (h2 : L' ≤ C) {q : History}
    (hq : Endpoints X none a c i k q) : q.centered v ≤ C*b := by
  obtain ⟨m,hm,hml⟩ := (hC a c i k h).1
  have hmq : m ≤ q.cost v := by
    rcases hm with ⟨h,-⟩ | ⟨p,-,h,hl⟩
    · exact absurd ⟨q,hq⟩ h
    · exact (WithTop.coe_injective h).le.trans (hl q hq)
  have h3 := (abs_le.mp hml).1
  have h4 := mul_le_mul_of_nonneg_right h2 hb
  unfold History.cost at hmq
  unfold History.centered
  linarith

/-- The middle piece of a bridge: a ride of bounded loss inside the window. -/
theorem ride_of_paths (hB : BoundedPaths X none v r w b T K A L δ η)
    (hC : Connections X none v r w b T K gap L' δ' η')
    (h : Separated none r w T K gap a c i k) (hA : L' ≤ A) (hb : 0 ≤ b) (hw : 0 ≤ w)
    (h1 : L ≤ C) (h2 : L' ≤ C) :
    ∃ q, Count.Ride v X a c i k (-(C*b)) q ∧ q.Confined none (siteWindow 0 (C*w)) := by
  obtain ⟨p,hp,hs,hc⟩ := link_of_paths hB hC h hA hb hw h1 h2
  refine ⟨p,⟨hp.1,hp.2.1,hp.2.2,?_⟩,hs⟩
  unfold History.cost at hc
  unfold History.centered
  linarith

end TetrominoDeposition.Exchange
