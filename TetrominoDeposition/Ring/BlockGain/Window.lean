/-
Le Chen. A window of the chronological word is the word of the record restarted at its start.
Book, Chapter 17 (each time interval of a block is read from the clocks after its start).
-/
module

public import TetrominoDeposition.Ring.ArcGain.Target
public import TetrominoDeposition.Ring.ColourCount
public import TetrominoDeposition.Ring.Rank
public import TetrominoDeposition.Ring.Ranks

@[expose] public section
noncomputable section

open Filter Set
open scoped Topology NNReal

namespace TetrominoDeposition.Ring.BlockGain

open Graphical Lift ArcGain

variable {M : ℕ} [NeZero M] {n : Counts}

/-- Right continuity: a later time with the same counts at every site. -/
lemma later_same (hn : regular n) (t : Time) :
    ∃ r, t < r ∧ ∀ i : ZMod M, sites M n i r = sites M n i t := by
  have he : ∀ᶠ r in 𝓝[>] t, ∀ i : ZMod M, sites M n i r = sites M n i t := by
    refine eventually_all.mpr fun i => ?_
    have hc : Tendsto (n i.val) (𝓝[>] t) (𝓝 (n i.val t)) :=
      (hn i.val).2.2.1.isRightContinuous t
    rwa [nhds_discrete, tendsto_pure] at hc
  obtain ⟨r, hr, htr⟩ := (he.and (eventually_mem_set.mpr self_mem_nhdsWithin)).exists
  exact ⟨r, htr, hr⟩

omit [NeZero M] in
lemma sites_shift (s τ : Time) (i : ZMod M) :
    sites M (shiftCounts s n) i τ = sites M n i (s + τ) - sites M n i s := rfl

omit [NeZero M] in
lemma sites_shift_add (hn : regular n) (s τ : Time) (i : ZMod M) :
    sites M (shiftCounts s n) i τ + sites M n i s = sites M n i (s + τ) := by
  rw [sites_shift]
  exact Nat.sub_add_cancel ((hn i.val).2.1 le_self_add)

lemma total_shift (hn : regular n) (s τ : Time) :
    total (sites M (shiftCounts s n)) τ + total (sites M n) s = total (sites M n) (s + τ) := by
  rw [total, total, total, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => sites_shift_add hn s τ i

/-- The restarted record is also sampled exactly on the dense times. -/
lemma sample_shift (hn : regular n) (s τ : Time) :
    ∃ m, ∀ i : ZMod M,
      sites M (shiftCounts s n) i (CountingPath.d m) = sites M (shiftCounts s n) i τ := by
  obtain ⟨r, hr, hsame⟩ := later_same (M := M) hn (s + τ)
  obtain ⟨m, hm, hm'⟩ := CountingPath.sample_between (show τ < r - s from lt_tsub_iff_left.mpr hr)
  refine ⟨m, fun i => ?_⟩
  rw [sites_shift, sites_shift]
  congr 1
  refine le_antisymm ?_ ((hn i.val).2.1 (by gcongr : s + τ ≤ s + CountingPath.d m))
  exact ((hn i.val).2.1 (lt_tsub_iff_left.mp hm').le).trans_eq (hsame i)

lemma site_le_total (c : SiteCounts M) (i : ZMod M) (t : Time) : c i t ≤ total c t :=
  Finset.single_le_sum (f := fun j => c j t) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

lemma state_bdd (c : SiteCounts M) (k : ℕ) (i : ZMod M) :
    BddAbove (range fun m => if total c (CountingPath.d m) ≤ k then c i (CountingPath.d m) else 0) := by
  refine ⟨k, ?_⟩
  rintro _ ⟨m, rfl⟩
  dsimp only
  split
  · exact (site_le_total c i _).trans ‹_›
  · exact Nat.zero_le _

lemma le_state {c : SiteCounts M} {k : ℕ} {τ : Time}
    (hs : ∃ m, ∀ j, c j (CountingPath.d m) = c j τ) (hk : total c τ ≤ k) (i : ZMod M) :
    c i τ ≤ stateAt c k i := by
  obtain ⟨m, hm⟩ := hs
  have he : total c (CountingPath.d m) = total c τ := Finset.sum_congr rfl fun j _ => hm j
  unfold stateAt
  refine le_trans (le_of_eq ?_) (le_ciSup (state_bdd c k i) m)
  simp only [he.trans_le hk, ite_true, hm i]

lemma state_le {c : SiteCounts M} {k : ℕ} {i : ZMod M} {X : ℕ}
    (h : ∀ m, total c (CountingPath.d m) ≤ k → c i (CountingPath.d m) ≤ X) : stateAt c k i ≤ X := by
  unfold stateAt
  refine ciSup_le fun m => ?_
  split
  · exact h m ‹_›
  · exact Nat.zero_le _

/-- The state counts of the restarted record are those of the record,
offset by the total at the restart and by the site count there. -/
lemma state_shift (hn : regular n) (s : Time) (k : ℕ) (i : ZMod M) :
    stateAt (sites M (shiftCounts s n)) k i + sites M n i s =
      stateAt (sites M n) (total (sites M n) s + k) i := by
  have hcs : sites M n i s ≤ stateAt (sites M n) (total (sites M n) s + k) i :=
    le_state (sample_right M hn s) (Nat.le_add_right _ _) i
  apply le_antisymm
  · have h1 : stateAt (sites M (shiftCounts s n)) k i ≤
        stateAt (sites M n) (total (sites M n) s + k) i - sites M n i s := by
      refine state_le fun m hm => ?_
      have h3 := total_shift (M := M) hn s (CountingPath.d m)
      have h4 := le_state (sample_right M hn (s + CountingPath.d m))
        (show total (sites M n) (s + CountingPath.d m) ≤ total (sites M n) s + k by omega) i
      have h5 := sites_shift_add hn s (CountingPath.d m) i
      omega
    omega
  · refine state_le fun m hm => ?_
    by_cases hle : CountingPath.d m ≤ s
    · exact ((hn i.val).2.1 hle).trans (Nat.le_add_left _ _)
    · replace hle := not_le.mp hle
      have hτ : s + (CountingPath.d m - s) = CountingPath.d m := add_tsub_cancel_of_le hle.le
      rw [← hτ] at hm ⊢
      have h3 := total_shift (M := M) hn s (CountingPath.d m - s)
      have h4 := sites_shift_add hn s (CountingPath.d m - s) i
      have h5 := le_state (sample_shift hn s (CountingPath.d m - s))
        (show total (sites M (shiftCounts s n)) (CountingPath.d m - s) ≤ k by omega) i
      omega

/-- The anchors of the restarted record are those of the record after the
launches up to the restart. -/
lemma anchor_shift (hn : regular n) (s : Time) (k : ℕ) :
    anchor (sites M (shiftCounts s n)) k = anchor (sites M n) (total (sites M n) s + k) := by
  unfold anchor
  congr 1
  funext i
  rw [show total (sites M n) s + k + 1 = total (sites M n) s + (k + 1) by omega,
    ← state_shift hn s k i, ← state_shift hn s (k + 1) i]
  exact propext ⟨fun h => by omega, fun h => by omega⟩

omit [NeZero M] in
lemma localRank_add (a : ℕ → ZMod M) (i : ZMod M) (p k : ℕ) :
    localRank a i (p + k) = localRank a i p + localRank (fun j => a (p + j)) i k := by
  have hs : ∀ (b : ℕ → ZMod M) (q : ℕ),
      localRank b i (q + 1) = localRank b i q + if b q = i then 1 else 0 := by
    intro b q
    unfold localRank
    by_cases he : b q = i <;> simp [Finset.range_add_one, Finset.filter_insert, he]
  induction k with
  | zero => simp [localRank]
  | succ k ih =>
    rw [← Nat.add_assoc, hs, hs, ih, Nat.add_assoc]

/-- Each letter of the restarted record is the letter of the record after
the launches up to the restart: same site, same bit. -/
lemma letter_shift (hn : regular n) (b : Cell.Bits) (s : Time) (k : ℕ) :
    letter M (shiftCounts s n) (shiftBits s n b) k =
      letter M n b (total (sites M n) s + k) := by
  have ha : anchor (sites M (shiftCounts s n)) =
      fun j => anchor (sites M n) (total (sites M n) s + j) := funext (anchor_shift hn s)
  have hrank : n (((anchor (sites M n) (total (sites M n) s + k)).val : ℕ) : ℤ) s +
      localRank (anchor (sites M (shiftCounts s n)))
        (anchor (sites M n) (total (sites M n) s + k)) k =
      localRank (anchor (sites M n)) (anchor (sites M n) (total (sites M n) s + k))
        (total (sites M n) s + k) := by
    rw [localRank_add, ha]
    congr 1
    exact histogram hn s _
  simp only [letter, colourRanks, readRow, shiftBits]
  rw [int_earlier _ k (congrFun ha k), int_earlier _ (total (sites M n) s + k) rfl, ← hrank,
    congrFun ha k]

/-- A window of the word in drop form is the word of the restarted record. -/
theorem window_word (hn : regular n) (b : Cell.Bits) (s r : Time) :
    (word M n b (s + r)).drop (total (sites M n) s) =
      word M (shiftCounts s n) (shiftBits s n b) r := by
  have ht := total_shift (M := M) hn s r
  unfold word
  apply List.ext_getElem
  · simp only [List.length_drop, List.length_map, List.length_range]
    omega
  · intro k h1 h2
    simp only [List.getElem_drop, List.getElem_map, List.getElem_range]
    exact (letter_shift hn b s k).symm

end TetrominoDeposition.Ring.BlockGain
