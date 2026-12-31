/-
Le Chen. Cut a fixed route at all the division points. Book, Chapter 16 (E:tt-strip).
-/
module

public import TetrominoDeposition.Cell.PhysicalConfinementTarget
public import TetrominoDeposition.Cell.StripPathUnique
public import TetrominoDeposition.Cell.PhysicalScaleRatioProxy

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace TetrominoDeposition.Cell.PhysicalConfinement

open Graphical PhysicalScaleRatio

variable {n : Counts} {a : Bits} {w s t : Time} {x y q : ℤ} {cs : List ℤ} {m : ℕ}

lemma grid_end (w : Time) (ht : (t : ℝ) = m * (s : ℝ)) :
    gridTime w s m = w + t := by
  apply NNReal.eq
  change (gridTime w s m : ℝ) = (w : ℝ) + (t : ℝ)
  rw [gridTime_real,ht]

lemma grid_between (w : Time) (ht : (t : ℝ) = m * (s : ℝ)) {j : ℕ} (hj : j ≤ m) :
    gridTime w s j ∈ Icc w (w+t) := by
  rw [← grid_end w ht]
  exact ⟨gridTime_le s.coe_nonneg (Nat.zero_le j),gridTime_le s.coe_nonneg hj⟩

lemma grid_interval (hm : 1 ≤ m) {r : Time} (hr : r ∈ Icc w (gridTime w s m)) :
    ∃ i < m, r ∈ Icc (gridTime w s i) (gridTime w s (i+1)) := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h : gridTime w s m ≤ r
    · exact ⟨m,Nat.lt_succ_self _,h,hr.2⟩
    have hm' : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr fun e => h (by simpa [e] using hr.1)
    obtain ⟨i,hi,hg⟩ := ih hm' ⟨hr.1, le_of_not_ge h⟩
    exact ⟨i,hi.trans (Nat.lt_succ_self _),hg⟩

/-- At each grid time retain the site and reward of the later leg.
Each pair of consecutive legs determines a piece of the original route. -/
lemma route_mesh (ht : (t : ℝ) = m * (s : ℝ))
    (h : Route n (marks a) w y (Ioc w (w+t)) cs x q) :
    ∃ p d : ℕ → ℤ, p 0 = x ∧ p m = y ∧ d 0 = q ∧ d m = 0 ∧
      (∀ j ≤ m, modOrdCut n (marks a) w (w+t) cs x y q (gridTime w s j) (p j)) ∧
      ∀ j < m, d j - d (j+1) ∈ weightsAt n (marks a)
        (gridTime w s j) (gridTime w s j + s) (p j) (p (j+1)) := by
  have split (j : ℕ) (hj : j ≤ m) :=
    cut_route (grid_between w ht hj).1 (grid_between w ht hj).2 h
  choose! p l e f d hl he hc hq using split
  have h0 := StripPath.agree (hl 0 (Nat.zero_le _)) h
    (e := e 0) (f := []) (by simpa using (hc 0 (Nat.zero_le _)).symm)
  have hm := hl m le_rfl
  rw [grid_end w ht] at hm
  have hz : Route n (marks a) (w+t) y (Ioc (w+t) (w+t)) [] y 0 :=
    .stop fun _ hu => (not_lt_of_ge hu.2 hu.1).elim
  have hend := StripPath.agree hm hz (e := e m) (f := cs) (by simpa using (hc m le_rfl).symm)
  refine ⟨p,d,h0.1,hend.1,h0.2,hend.2,?_,?_⟩
  · exact fun j hj => ⟨l j,e j,d j,f j,hl j hj,he j hj,hc j hj,hq j hj⟩
  intro j hj
  obtain ⟨z,l',e',u,v,hu,hv,hl',hd⟩ :=
    cut_route (gridTime_le s.coe_nonneg (Nat.le_succ j))
      (grid_between w ht hj).2 (hl j hj.le)
  obtain ⟨hz',hv'⟩ := StripPath.agree hu (hl (j+1) hj)
    (e := e' ++ e j) (f := e (j+1)) (by rw [← List.append_assoc,← hl',← hc j hj.le,hc (j+1) hj])
  rw [hd,hv',add_sub_cancel_right,← hz']
  exact ⟨e',hv⟩

end TetrominoDeposition.Cell.PhysicalConfinement
