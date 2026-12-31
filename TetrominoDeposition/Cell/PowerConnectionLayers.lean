/-
Le Chen. Extend a path by stays without adding any visited site. The split of the time set and
the initial launch follow Ring.Join.joined_inner in Ring/Join/Ends.lean. Here the inner trace
is kept throughout. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.PowerConnectionTarget
public import TetrominoDeposition.Ring.DyadicBox.Stays
public import TetrominoDeposition.Ring.DyadicBox.Concatenate

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell.PowerConnection

open Graphical SpatialTest

open Ring.Confined
variable {n : Counts} {s a b t : Time} {w : Set Time}

lemma interior_union (hsa : s ≤ a) (hab : a ≤ b) (hbt : b < t) (hi : Ioo s t ⊆ w) :
    Ioc s a ∪ (Ioc a b ∪ (w ∩ Ioi b)) = w ∩ Ioi s := by
  ext r
  simp only [mem_union, mem_Ioc, mem_inter_iff, mem_Ioi]
  constructor
  · rintro (⟨hr, he⟩ | ⟨hr, he⟩ | ⟨hw, hr⟩)
    · exact ⟨hi ⟨hr, (he.trans hab).trans_lt hbt⟩, hr⟩
    · exact ⟨hi ⟨hsa.trans_lt hr, he.trans_lt hbt⟩, hsa.trans_lt hr⟩
    · exact ⟨hw, (hsa.trans hab).trans_lt hr⟩
  · rintro ⟨hw, hr⟩
    rcases le_or_gt r a with h | h
    · exact .inl ⟨hr, h⟩
    rcases le_or_gt r b with h' | h'
    · exact .inr (.inl ⟨h, h'⟩)
    · exact .inr (.inr ⟨hw, h'⟩)

/-- The initial layer is optional. It need not be silent. -/
lemma initial_stay (hn : regular n) (M : Bits) (s : Time) (w : Set Time) (x : ℤ) :
    ∃ p : ℤ, 0 ≤ p ∧ traceLine n M s (w ∩ {s}) x x p {x} := by
  by_cases h : s ∈ w ∧ ring n x s
  · have last := Ring.Box.last_at M (show s ∈ w ∩ {s} from ⟨h.1, rfl⟩)
      (fun r hr => (mem_singleton_iff.mp hr.2).le) h.2
    have empty : traceLine n M s (Ioo s s) x x 0 {x} :=
      (route_empty fun z (h' : z ∈ Ioo s s) => absurd (h'.1.trans h'.2) (lt_irrefl s)).mpr ⟨rfl, rfl, rfl⟩
    have stay := Ring.Box.stay_step hn last empty
    rw [zero_add] at stay
    exact ⟨1, by norm_num, stay⟩
  · refine ⟨0, le_rfl, (route_empty ?_).mpr ⟨rfl, rfl, rfl⟩⟩
    rintro r ⟨hr, he⟩ fire
    obtain rfl := mem_singleton_iff.mp he
    exact h ⟨hr, fire⟩

/-- Including either, both or neither of s,t leaves the same visited set.
The extra rewards on both ends are nonnegative. -/
lemma extend_trace {M : Bits} {x y q : ℤ} {V : Set ℤ}
    (hn : regular n) (hsa : s ≤ a) (hab : a ≤ b) (hbt : b < t)
    (h : traceLine n M a (Ioc a b) y x q V) (hi : Ioo s t ⊆ w) (ho : w ⊆ Icc s t) :
    ∃ p : ℤ, Ring.Box.segment n M s w y x p V ∧ q ≤ p := by
  have hx : {x} ⊆ V := singleton_subset_iff.mpr (Ring.Box.trace_terminal h)
  have hy : {y} ⊆ V := singleton_subset_iff.mpr h.mem
  obtain ⟨u, hu, top⟩ := Ring.Box.stays (w := w ∩ Ioi b) (a := b) (b := t) hn M y
    (fun _ hz => ⟨hz.2, (ho hz.1).2⟩)
  have mid := Ring.Box.trace_join hab (show w ∩ Ioi b ⊆ Ioi b from fun _ hz => hz.2) top h
  rw [union_eq_self_of_subset_left hy] at mid
  obtain ⟨r, hr, low⟩ := Ring.Box.stays (w := Ioc s a) (a := s) (b := a) hn M x subset_rfl
  have full := Ring.Box.trace_join hsa (fun z hz => by
    rcases hz with hz | hz
    · exact hz.1
    · exact hab.trans_lt hz.2) mid low
  rw [interior_union hsa hab hbt hi, union_eq_self_of_subset_right hx] at full
  obtain ⟨l, hl, launch⟩ := initial_stay hn M s w x
  exact ⟨_, ⟨x, _, l, V, {x}, full, launch, rfl, (union_eq_self_of_subset_right hx).symm⟩,
    by omega⟩

end TetrominoDeposition.Cell.PowerConnection
