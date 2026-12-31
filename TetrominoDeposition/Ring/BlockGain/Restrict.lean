/-
Le Chen. The C_L word is the C_{2L} word with the letters of the sites L, …, 2L−1 dropped: the
same launches on the lines 0, …, L−1, in the same order, with the same bits. Used for the
book's "independent of the middle clocks" Chapter 17.
-/
module

public import TetrominoDeposition.Ring.BlockGain.Pieces
public import TetrominoDeposition.Ring.TwoChances.Relabel
public import TetrominoDeposition.Ring.OuterPrices.Windows
public import TetrominoDeposition.Ring.Lift.Doubling

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ring.BlockGain

open Graphical Lift ArcGain TwoChances

variable {L : ℕ} [NeZero L]

/-- Keep a letter of the ring of size 2L iff its site lies in 0..L−1. -/
def keep (L : ℕ) [NeZero L] (a : Letter (2*L)) : Option (Letter L) :=
  if a.1.val < L then some (((a.1.val : ℕ) : ZMod L), a.2) else none

/-- A site of the ring of size L as the site of the same line on the ring of size 2L. -/
def lift (L : ℕ) [NeZero L] (j : ZMod L) : ZMod (2*L) := ((j.val : ℕ) : ZMod (2*L))

/-- A letter of size L as a letter of size 2L. -/
def liftL (L : ℕ) [NeZero L] (a : Letter L) : Letter (2*L) := (lift L a.1, a.2)

lemma lift_val (j : ZMod L) : (lift L j).val = j.val :=
  ZMod.val_cast_of_lt (by have := ZMod.val_lt j; omega)

lemma keep_lift (a : Letter L) : keep L (liftL L a) = some a := by
  have h := ZMod.val_lt a.1
  simp [keep, liftL, lift_val, h]

lemma sum_val {M : ℕ} [NeZero M] (f : ℕ → ℕ) :
    ∑ i : ZMod M, f i.val = ∑ j ∈ Finset.range M, f j := by
  refine Finset.sum_nbij' (fun i => i.val) (fun j => (j : ZMod M)) ?_ ?_ ?_ ?_ ?_
  · intro i _; simp [ZMod.val_lt]
  · intro j _; simp
  · intro i _; simp
  · intro j hj
    rw [Finset.mem_range] at hj
    simp [ZMod.val_cast_of_lt hj]
  · intro i _; rfl

lemma total_range {M : ℕ} [NeZero M] (n : Counts) (t : Time) :
    total (sites M n) t = ∑ j ∈ Finset.range M, n (j : ℤ) t :=
  sum_val (fun j => n (j : ℤ) t)

section Supported

variable {n : Counts} (hz : ∀ j : ℕ, L ≤ j → n (j : ℤ) = fun _ => 0)
include hz

lemma total_two : total (sites (2*L) n) = total (sites L n) := by
  funext t
  rw [total_range, total_range]
  refine (Finset.sum_subset (Finset.range_subset_range.2 (by omega)) ?_).symm
  intro j _ hj
  simp only [Finset.mem_range, not_lt] at hj
  rw [hz j hj]

lemma state_lo (k : ℕ) (i : ZMod (2*L)) (hi : i.val < L) :
    stateAt (sites (2*L) n) k i = stateAt (sites L n) k ((i.val : ℕ) : ZMod L) := by
  unfold stateAt
  simp only [total_two hz, sites, ZMod.val_cast_of_lt hi]

lemma state_hi (k : ℕ) (i : ZMod (2*L)) (hi : L ≤ i.val) :
    stateAt (sites (2*L) n) k i = 0 := by
  unfold stateAt
  simp only [sites, hz _ hi, ite_self, ciSup_const]

lemma anchor_two (k : ℕ) : anchor (sites (2*L) n) k = lift L (anchor (sites L n) k) := by
  let p2 := fun i => stateAt (sites (2*L) n) k i < stateAt (sites (2*L) n) (k+1) i
  let p1 := fun j => stateAt (sites L n) k j < stateAt (sites L n) (k+1) j
  have hlo : ∀ i : ZMod (2*L), i.val < L → (p2 i ↔ p1 ((i.val : ℕ) : ZMod L)) := by
    intro i hi
    simp only [p2, p1, state_lo hz _ i hi]
  have hhi : ∀ i : ZMod (2*L), L ≤ i.val → ¬ p2 i := by
    intro i hi
    simp [p2, state_hi hz _ i hi]
  have up : ∀ j, p1 j → p2 (lift L j) := by
    intro j hj
    have h := ZMod.val_lt j
    refine (hlo _ (by rw [lift_val]; exact h)).2 ?_
    rwa [lift_val, ZMod.natCast_zmod_val]
  have uniq_up : ∀ j, uniqueAt p1 j → uniqueAt p2 (lift L j) := by
    intro j hj
    refine ⟨up j hj.1, fun i hi => ?_⟩
    by_cases hv : i.val < L
    · have e := hj.2 _ ((hlo i hv).1 hi)
      apply ZMod.val_injective
      rw [lift_val, ← e, ZMod.val_cast_of_lt hv]
    · exact absurd hi (hhi i (not_lt.mp hv))
  have uniq_down : ∀ i, uniqueAt p2 i → uniqueAt p1 ((i.val : ℕ) : ZMod L) := by
    intro i hi
    have hv : i.val < L := by
      by_contra hv
      exact hhi i (not_lt.mp hv) hi.1
    refine ⟨(hlo i hv).1 hi.1, fun j hj => ?_⟩
    have e := hi.2 _ (up j hj)
    rw [← e, lift_val, ZMod.natCast_zmod_val]
  unfold anchor
  by_cases h : ∃ j, uniqueAt p1 j
  · obtain ⟨j, hj⟩ := h
    rw [pick_eq _ _ hj, pick_eq _ _ (uniq_up j hj)]
    rfl
  · have h2 : ¬ ∃ i, uniqueAt p2 i := fun ⟨i, hi⟩ => h ⟨_, uniq_down i hi⟩
    have h' : ¬ ∃ j, uniqueAt
        (fun j => stateAt (sites L n) k j < stateAt (sites L n) (k+1) j) j := h
    have h2' : ¬ ∃ i, uniqueAt
        (fun i => stateAt (sites (2*L) n) k i < stateAt (sites (2*L) n) (k+1) i) i := h2
    simp only [Graphical.pick, h', h2', dite_false]
    simp [lift]

lemma letter_two (b : Cell.Bits) (k : ℕ) :
    letter (2*L) n b k = liftL L (letter L n b k) := by
  have ha : anchor (sites (2*L) n) = fun k => lift L (anchor (sites L n) k) :=
    funext (anchor_two hz)
  simp only [letter, colourRanks, liftL, ha, lift_val]

lemma word_two (b : Cell.Bits) (T : Time) :
    word (2*L) n b T = (word L n b T).map (liftL L) := by
  unfold word
  rw [total_two hz, List.map_map]
  congr 1
  funext k
  exact letter_two hz b k

lemma restrict_supported (b : Cell.Bits) (T : Time) :
    (word (2*L) n b T).filterMap (keep L) = word L n b T := by
  rw [word_two hz, List.filterMap_map]
  have h : keep L ∘ liftL L = some := funext keep_lift
  rw [h, List.filterMap_some]

end Supported

lemma flatMap_toList {α β : Type*} (f : α → Option β) (l : List α) :
    l.flatMap (fun a => (f a).toList) = l.filterMap f := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : f a <;> simp [h, ih]

theorem word_restrict {L : ℕ} [NeZero L] {n : Counts} (hn : regular n)
    (b : Cell.Bits) (T : Time) :
    word L n b T = (word (2*L) n b T).filterMap (keep L) := by
  let A : Set ℤ := {z | z < L}
  have hz : ∀ j : ℕ, L ≤ j → rst A n (j : ℤ) = fun _ => 0 := by
    intro j hj
    refine rst_out ?_
    simp only [A, Set.mem_ofPred_eq, not_lt]
    exact_mod_cast hj
  have h1 := rst_word (M := L) A hn (fun l => [l]) (fun l hl => absurd (by
    simp only [A, Set.mem_ofPred_eq]
    exact_mod_cast ZMod.val_lt l.1) hl) b T
  have h2 := rst_word (M := 2*L) A hn (fun l => (keep L l).toList) (fun l hl => by
    have hv : ¬ l.1.val < L := by
      intro h
      exact hl (by simp only [A, Set.mem_ofPred_eq]; exact_mod_cast h)
    simp [keep, hv]) b T
  simp only [List.flatMap_singleton'] at h1
  rw [flatMap_toList, flatMap_toList] at h2
  rw [h1, h2, restrict_supported hz]

theorem piece_restrict {L : ℕ} [NeZero L] {n : Counts} (hn : regular n)
    (b : Cell.Bits) {s s' : Time} (h : s ≤ s') :
    piece L n b s s' = (piece (2*L) n b s s').filterMap (keep L) := by
  have e1 := word_restrict (L := L) hn b s'
  have e2 := word_restrict (L := L) hn b s
  rw [word_split (M := L) hn b h, word_split (M := 2*L) hn b h, List.filterMap_append,
    ← e2] at e1
  exact List.append_cancel_left e1

section Independence

open MeasureTheory ProbabilityTheory

attribute [local instance] Lift.wordSpace Lift.wordSingleton

/-- The outer C_L pieces of a block are independent of the pair of middle pieces, C_L and C_{2L}:
all four are read from the windows of the C_{2L} word (`piece_restrict`, a.s. on regular
records), and `OuterPrices.outer_indep` at size 2L gives the outer C_{2L} windows independent
of the middle one. The book's "independent of the middle clocks", Chapter 17. -/
theorem outer_pair_indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Ω → Counts} {K : Ω → Cell.Bits} {α : unitInterval}
    (hm : MarkedClocks α P N K) (L : ℕ) [NeZero L] {s₀ s₁ s₂ s₃ : Time}
    (h01 : s₀ ≤ s₁) (h12 : s₁ ≤ s₂) (h23 : s₂ ≤ s₃) :
    IndepFun (fun ω => (piece L (N ω) (K ω) s₀ s₁, piece L (N ω) (K ω) s₂ s₃))
      (fun ω => (piece L (N ω) (K ω) s₁ s₂, piece (2*L) (N ω) (K ω) s₁ s₂)) P := by
  have h := OuterPrices.outer_indep (2*L) hm h01 h12 h23
  have hc := h.comp
    (φ := fun p : List (Letter (2*L)) × List (Letter (2*L)) =>
      (p.1.filterMap (keep L), p.2.filterMap (keep L)))
    (ψ := fun m : List (Letter (2*L)) => (m.filterMap (keep L), m))
    (measurable_of_countable _) (measurable_of_countable _)
  have hreg : ∀ᵐ ω ∂P, regular (N ω) := by
    filter_upwards [(depth_and_good (Cell.cell_inputs hm).1).2] with ω hω
    exact hω.1
  refine hc.congr ?_ ?_
  · filter_upwards [hreg] with ω hω
    show ((piece (2*L) (N ω) (K ω) s₀ s₁).filterMap (keep L),
        (piece (2*L) (N ω) (K ω) s₂ s₃).filterMap (keep L)) = _
    rw [← piece_restrict hω _ h01, ← piece_restrict hω _ h23]
  · filter_upwards [hreg] with ω hω
    show ((piece (2*L) (N ω) (K ω) s₁ s₂).filterMap (keep L), piece (2*L) (N ω) (K ω) s₁ s₂) = _
    rw [← piece_restrict hω _ h12]

end Independence

end TetrominoDeposition.Ring.BlockGain
