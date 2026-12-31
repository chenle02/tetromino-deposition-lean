/-
Le Chen. Finiteness and attainment of the normalized strip rewards. Book, Chapter 16
(E:tt-strip, E:tt-strip-cost).
-/
module

public import TetrominoDeposition.Cell.PhysicalConfinement.ReaderCuts
public import TetrominoDeposition.Cell.PhysicalConfinement.ReaderValue

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace TetrominoDeposition.Cell.PhysicalConfinement

open Graphical Chord

namespace Reader

variable {X : Counts × Bits} {t : Time} {z v b ζ K : ℝ}

/-- Each possible output belongs to a finite integer interval. For
each such output there are finitely many paths of this duration. -/
lemma finite_values (hx : good X.1) :
    (physicalStripValues X.1 (marks X.2) 0 t z v b ζ K).Finite := by
  let L := 4 * ζ * b ^ 2
  let S := Icc ⌈z - L⌉ ⌊z + L⌋
  let pay := fun p : List ℤ × ℤ × ℤ => ((p.2.2:ℝ) - t * v) / b
  have hf : (⋃ y ∈ S, pay '' routes X.1 (marks X.2) 0 t y).Finite :=
    (finite_Icc _ _).biUnion fun y _ =>
      ((path_formula hx (marks X.2) 0 t bot_le y).1.image pay)
  unfold physicalStripValues
  rw [zero_add]
  apply Set.Finite.insert
  refine hf.subset ?_
  rintro u ⟨x,y,q,l,h,hs,rfl⟩
  obtain ⟨hl,hr⟩ := abs_le.mp (output_bound h hs)
  have hy : y ∈ S := ⟨Int.ceil_le.mpr (by unfold L; linarith),
    Int.le_floor.mpr (by unfold L; linarith)⟩
  exact mem_biUnion hy ⟨(l,x,q),h,rfl⟩

lemma reward_eq {n : Counts} {a : Bits} {x y q : ℤ} {l : List ℤ}
    (h : Route n (marks a) 0 y (Ioc 0 t) l x q) :
    (q : ℝ) = (l.count 0 : ℝ) := by
  have he : q = (l.count 0 : ℤ) := congrArg (fun p => p.2.2) (route_value h)
  exact_mod_cast he

lemma candidate_mem (hx : good X.1) (j : ℤ × List ℤ) :
    candidate t z v b ζ K X j ∈ physicalStripValues X.1 (marks X.2) 0 t z v b ζ K := by
  unfold candidate physicalStripValues
  rw [zero_add]
  split
  next hj =>
    have ha := (avoid_index_iff hx.1 le_rfl).mp hj
    obtain ⟨x,q,h⟩ := avoiding_route ha
    rcases max_choice (-K) (((j.2.count 0:ℝ) - t * v) / b) with he|he
    · exact Or.inl he
    exact Or.inr ⟨x,j.1,q,j.2,h,(cuts_iff h).mpr ha,by rw [he,reward_eq h]⟩
  next => exact Or.inl rfl

lemma candidate_ge (hx : good X.1) {u : ℝ}
    (hu : u ∈ physicalStripValues X.1 (marks X.2) 0 t z v b ζ K) :
    ∃ j, u ≤ candidate t z v b ζ K X j := by
  unfold physicalStripValues at hu
  rw [zero_add] at hu
  rcases hu with rfl | ⟨x,y,q,l,h,hs,rfl⟩
  · refine ⟨(0,[]),?_⟩
    unfold candidate
    split
    · exact le_max_left _ _
    exact le_rfl
  refine ⟨(y,l),?_⟩
  have hi := (avoid_index_iff hx.1 le_rfl).mpr ((cuts_iff h).mp hs)
  rw [candidate, ite_eq_left hi, reward_eq h]
  exact le_max_right _ _

end Reader

end TetrominoDeposition.Cell.PhysicalConfinement
