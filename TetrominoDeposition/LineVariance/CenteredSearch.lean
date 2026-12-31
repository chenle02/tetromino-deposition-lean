/-
Le Chen. The time windows of the line reader correspond to prefixes of the centered word.
Book, Chapter 5.
-/
module

public import TetrominoDeposition.LineVariance.CenteredRanks
public import TetrominoDeposition.Ring.Launch
public import TetrominoDeposition.Graphical.Space

@[expose] public section
noncomputable section

set_option autoImplicit false
open Function Set

namespace TetrominoDeposition.LineVariance.G2

open Graphical TetrominoDeposition.Ring

variable {L : ℕ} [NeZero L] {n : Counts} {b : Marks} {u t : Time}
  {w : Set Time} {j k m : ℕ} {x a : ℤ} {g : Mark}

/-- Every letter of the prefix comes from a jump in the window, and
every jump there has rank in the prefix. -/
structure Prefix (L : ℕ) [NeZero L] (n : Counts) (w : Set Time) (m : ℕ) : Prop where
  jump : ∀ j < m, ∃ u ∈ w, ∃ i : ZMod L, ring n (centerRep L i) u ∧
    prior (centeredClocks L n) u = j
  bound : ∀ (u : Time), u ∈ w → ∀ i : ZMod L, ring n (centerRep L i) u →
    prior (centeredClocks L n) u < m

lemma prefix_closed (L : ℕ) [NeZero L] (hn : regular n) (t : Time) :
    Prefix L n (Ioc 0 t) (total (centeredClocks L n) t) := by
  obtain ⟨σ,hσ⟩ := perm_exists L
  have hr := perm_regular σ hn
  constructor
  · intro j hj
    rw [← perm_sites hσ] at hj
    obtain ⟨u,hu,i,hi,he⟩ := jump_of_rank hr hj
    rw [perm_sites hσ] at he
    exact ⟨u, ⟨hi.1,hu⟩, i, (perm_ring (i := i) hσ).mp hi, he⟩
  · intro u hu i hi
    rw [← perm_sites hσ, ← Nat.succ_le_iff, Nat.succ_eq_add_one, ← total_jump (i := i) hr
      ((perm_ring (i := i) hσ).mpr hi)]
    exact total_mono L hr hu.2

lemma rank_lt (hn : regular n) {i : ZMod L} (hi : ring n (centerRep L i) u) (hut : u < t) :
    prior (centeredClocks L n) u < prior (centeredClocks L n) t := by
  obtain ⟨σ,hσ⟩ := perm_exists L
  have hr := perm_regular σ hn
  rw [← perm_sites hσ, ← Nat.succ_le_iff, Nat.succ_eq_add_one, ← total_jump (i := i) hr
    ((perm_ring (i := i) hσ).mpr hi)]
  exact total_le_prior hr hut

/-- The children of a latest cover use the prefix ending strictly before it. -/
lemma prefix_open (hn : regular n) {i : ZMod L} (hi : ring n (centerRep L i) t) :
    Prefix L n (Ioo 0 t) (prior (centeredClocks L n) t) := by
  have hc := prefix_closed L hn t
  constructor
  · intro j hj
    obtain ⟨u,hu,r,hr,he⟩ := hc.jump j (hj.trans (hc.bound t ⟨hi.1,le_rfl⟩ i hi))
    have hut : u ≠ t := fun h => hj.ne (he.symm.trans (congrArg _ h))
    exact ⟨u,⟨hu.1,hu.2.lt_of_ne hut⟩,r,hr,he⟩
  · exact fun _ hu _ hr => rank_lt hn hr hu.2

omit [NeZero L] in
lemma height_succ (z : ℕ → Letter L) (m : ℕ) :
    height z (m+1) = launch (height z m) (z m) := by
  simp [height, run, List.range_succ]

/-- If all inspected anchors represent themselves, every letter that
can change the output comes from an actual line cover. -/
lemma cover_of_hit (hn : regular n) (hp : Prefix L n w m)
    (near : ∀ z, |z-x| ≤ 4 * ((k+1 : ℕ) : ℤ) → centerRep L (z : ZMod L) = z)
    (hj : j < m) {d : ℤ} (hd : d ∈ footprint (centeredStream L n b j).2)
    (he : (centeredStream L n b j).1 + d = (x : ZMod L)) :
    ∃ u ∈ w, cover n b x u ∧ prior (centeredClocks L n) u = j ∧
      ∃ i : ZMod L, ring n (centerRep L i) u := by
  obtain ⟨u,hu,i,hi,hij⟩ := hp.jump j hj
  have ha := at_jump hn b hi
  rw [hij] at ha
  rw [ha] at hd he
  have ei : ((x-d : ℤ) : ZMod L) = i := by
    rw [Int.cast_sub, ← he, add_sub_cancel_right]
  have hh : x - (x-d) ∈ footprint (b (centerRep L i, leftLim (n (centerRep L i)) u)) := by
    rw [sub_sub_cancel]
    exact hd
  have ea := near _ (anchor_near hh k)
  rw [ei] at ea
  refine ⟨u,hu,⟨centerRep L i, _, ⟨hi,rfl⟩,?_⟩,hij,i,hi⟩
  exact (congrArg (fun z => x-z) ea).symm ▸ hh

/-- Once there is no later cover the output stays unchanged through
all the remaining letters, including those at the right endpoint. -/
lemma stabilized (hn : regular n) (hp : Prefix L n w m)
    (near : ∀ z, |z-x| ≤ 4 * ((k+1 : ℕ) : ℤ) → centerRep L (z : ZMod L) = z)
    (hj : j ≤ m)
    (last : ∀ u ∈ w, cover n b x u → ∀ i : ZMod L, ring n (centerRep L i) u →
      prior (centeredClocks L n) u < j) :
    height (centeredStream L n b) m x = height (centeredStream L n b) j x := by
  suffices ∀ r, j ≤ r → r ≤ m →
      height (centeredStream L n b) r x = height (centeredStream L n b) j x from
    this m hj le_rfl
  intro r hr
  induction r, hr using Nat.le_induction with
  | base => exact fun _ => rfl
  | succ r hr ih =>
    intro hrm
    rw [height_succ, off_foot, ih (Nat.le_of_succ_le hrm)]
    intro d hd he
    obtain ⟨u,hu,hc,heq,i,hi⟩ := cover_of_hit hn hp near (show r < m from hrm) hd he
    exact hr.not_gt (heq ▸ last u hu hc i hi)

end TetrominoDeposition.LineVariance.G2
