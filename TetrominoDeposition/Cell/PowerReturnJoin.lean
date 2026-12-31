/-
Le Chen. Confined routes. A route found by a search of depth at most k stays
within 4k of its output, and two consecutive routes join, with the union of the visited sets.
Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.PowerReturnTarget
public import TetrominoDeposition.Cell.PowerReturnQuiet
public import TetrominoDeposition.Cell.JoinRoute

@[expose] public section
noncomputable section

open Function Set

namespace TetrominoDeposition.Cell

open Graphical Ring.Confined Ring.Lift

namespace Return

variable {n : Counts} {M : Bits} {s r t : Time} {w : Set Time} {x y z a d q : ℤ}
  {V V' : Set ℤ} {k : ℕ}

/-- For the one-cell rule a launch covers its own site only. -/
lemma hit_site {n : Counts} {i : ℤ} {u : Time} {g : Mark} (hf : fires n (marks M) i u g)
    (h : y - i ∈ footprint g) : y = i := by
  obtain ⟨-,hg⟩ := hf
  have hc : footprint (cell (M (i,leftLim (n i) u))) = {0} := (cell_data _).1
  have h' : y - i ∈ footprint (cell (M (i,leftLim (n i) u))) := by rw [← hg] at h; exact h
  rw [hc] at h'
  simpa [sub_eq_zero] using h'

/-- The visited set of a concatenation. -/
lemma seen_append {cs : List ℤ} (h : Route n (marks M) r y w cs z d) (e : List ℤ) :
    seen y (Ring.Lift.visits y (cs ++ e)) = seen y (Ring.Lift.visits y cs) ∪ seen z (Ring.Lift.visits z e) := by
  induction h with
  | @stop y w no =>
    ext v
    simp only [List.nil_append, seen, Ring.Lift.visits, mem_union, mem_ofPred_eq, List.mem_cons,
      List.not_mem_nil, or_false]
    tauto
  | @step y w u i g c rest z d hu fire hit last read tail ih =>
    obtain rfl := hit_site fire hit
    rw [List.cons_append, Ring.Lift.visits, Ring.Lift.visits, seen_cons, seen_cons, ih, insert_union]

/-- Two consecutive routes. -/
lemma trace_join (hsr : s ≤ r) (hrt : r ≤ t) (h : traceLine n M r (Ioc r t) y z d V)
    (h' : traceLine n M s (Ioc s r) z x a V') :
    traceLine n M s (Ioc s t) y x (a + d) (V ∪ V') := by
  obtain ⟨l,hl,rfl⟩ := h
  obtain ⟨e,he,rfl⟩ := h'
  exact ⟨l ++ e,join_route hsr hrt hl he,(seen_append hl e).symm⟩

/-- The sites of a route at small depth. -/
lemma route_near {cs : List ℤ} (h : Route n (marks M) s y w cs x q)
    (hk : ¬ chain n s (k+1) y w) : ∀ v ∈ seen y (Ring.Lift.visits y cs), |v - y| ≤ 4*(k:ℤ) := by
  induction h generalizing k with
  | @stop y w no =>
    intro v hv
    have : v = y := by simpa [seen, Ring.Lift.visits] using hv
    rw [this, sub_self, abs_zero]; positivity
  | @step y w u i g c rest x q hu fire hit last read tail ih =>
    have l : Last n (marks M) y w u i g := ⟨hu,fire,hit,last⟩
    have hs := l.shorter hk read
    have hd := child_distance hit read
    obtain rfl := hit_site fire hit
    cases k with
    | zero => exact absurd trivial hs
    | succ k =>
      intro v hv
      rw [Ring.Lift.visits, seen_cons] at hv
      rcases hv with rfl | hv
      · rw [sub_self, abs_zero]; positivity
      · have a₁ := ih hs v hv
        have a₂ := abs_sub_le v (y+c) y
        push_cast
        linarith

/-- A confined path over the slab as a segment. -/
lemma returns_of_trace {ℓ : Time} {i : ℤ} {W : ℝ}
    (h : traceLine n M s (Ioc s (s+ℓ)) i i q V) (hV : V ⊆ {z | |(z:ℝ) - i| ≤ W}) :
    Returns n M s ℓ i W q := by
  have e₁ : Ioc s (s+ℓ) ∩ Ioi s = Ioc s (s+ℓ) := inter_eq_left.2 fun _ hv => hv.1
  have e₂ : Ioc s (s+ℓ) ∩ {s} = ∅ := by
    ext v
    simp only [mem_inter_iff, mem_singleton_iff, mem_empty_iff_false, iff_false, not_and]
    rintro hv rfl
    exact lt_irrefl _ hv.1
  refine ⟨V,⟨i,q,0,V,{i},by rw [e₁]; exact h,?_,by rw [add_zero],?_⟩,hV⟩
  · rw [e₂]
    exact ⟨[],.stop fun _ hv => hv.elim,by simp [seen, Ring.Lift.visits]⟩
  · obtain ⟨cs,-,rfl⟩ := h
    exact (union_eq_left.2 (by simp [seen])).symm

end Return

end TetrominoDeposition.Cell
