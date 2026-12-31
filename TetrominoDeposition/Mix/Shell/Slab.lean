/-
Le Chen. L:mix-shell, the record of the cost bounds as a measurable function of what a field
shows in a shell. A crop starts at zero, and a mark that is not launched in the window reads
as an unmarked cell, as in `Cell.modSlab`. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Shell.Exchange
public import TetrominoDeposition.Cell.ReadBack
public import TetrominoDeposition.Cell.PhysicalModulusTarget
import TetrominoDeposition.Cell.ColourJumps
import TetrominoDeposition.Cell.ElapsedRings

@[expose] public section
noncomputable section

open MeasureTheory Set Function
open scoped NNReal

namespace TetrominoDeposition.Mix.Shell

open Graphical (Counts Marks Time regular)
open Cell (RecordZ Bits readCounts readBits storeField fieldOf marks modSlab Risen)

/-- The increments of a record on (a, a+l], from the origin a. -/
def cropAt (a l : Time) (x : RecordZ) : RecordZ := fun p t => x p (a + min t l) - x p a

/-- The record of clocks that a crop shows. -/
def slabOf (c : RecordZ) : Counts × Marks := (readCounts c, marks (readBits c))

lemma marks_meas : Measurable marks :=
  Measurable.of_eval fun p => (measurable_of_countable Cell.cell).comp (measurable_pi_apply p)

lemma slabOf_meas : Measurable slabOf :=
  Cell.readCounts_meas.prodMk (marks_meas.comp Cell.readBits_meas)

lemma cropAt_meas (a l : Time) : Measurable (cropAt a l) := by
  unfold cropAt
  fun_prop

variable {n : Counts}

/-- **The record of a slab** is read from the crop. -/
theorem slab_crop (hn : regular n) (b : Bits) (a l : Time) :
    modSlab n (marks b) a (a+l) = slabOf (cropAt a l (storeField (fieldOf n b))) := by
  classical
  let v (j : ℤ) (e : Bool) (t : Time) : ℕ := fieldOf n b (j,e) t
  have hsum (j : ℤ) (t : Time) : v j true t + v j false t = n j t :=
    (Cell.decomposition n hn b).1 j t
  have hmono (j : ℤ) (e : Bool) : Monotone (v j e) := (((Cell.decomposition n hn b).2 e).1 j).2.1
  have hle (t : Time) : a ≤ a + min t l := le_self_add
  have read (j : ℤ) (e : Bool) (t : Time) :
      (cropAt a l (storeField (fieldOf n b)) (j,e) t).toNat = v j e (a + min t l) - v j e a := by
    change ((v j e (a + min t l) : ℤ) - (v j e a : ℤ)).toNat = _
    omega
  have count (j : ℤ) (t : Time) : readCounts (cropAt a l (storeField (fieldOf n b))) j t =
      n j (a + min t l) - n j a := by
    unfold readCounts
    rw [read, read, ← hsum, ← hsum]
    have := hmono j true (hle t)
    have := hmono j false (hle t)
    omega
  have hN (j : ℤ) (t : Time) : n j a ≤ n j (a + min t l) := (hn j).2.1 (hle t)
  have hits (j : ℤ) (t : Time) : v j true t = Cell.hits (fun k => b (j,k)) 0 (n j t) := rfl
  refine Prod.ext (funext fun j => funext fun t => ?_) (funext fun ⟨j, k⟩ => ?_)
  · change _ = readCounts _ j t
    rw [count]
    change n j (min (a+t) (a+l)) - n j (min a (a+l)) = _
    rw [min_add_add_left, min_eq_left le_self_add]
  · change (if n j (min a (a+l)) + k < n j (a+l) then marks b (j, n j (min a (a+l)) + k)
      else (19,false)) = Cell.cell (readBits _ (j,k))
    rw [min_eq_left (show a ≤ a+l from le_self_add)]
    have key : Risen (cropAt a l (storeField (fieldOf n b))) (j,k) ↔
        n j a + k < n j (a+l) ∧ b (j, n j a + k) = true := by
      simp only [Risen, count, read]
      constructor
      · rintro ⟨u, w, h1, h2, h3⟩
        have hu := hN j (CountingPath.d u)
        have hw := hN j (CountingPath.d w)
        have e1 : n j (a + min (CountingPath.d u) l) = n j a + k := by omega
        have e2 : n j (a + min (CountingPath.d w) l) = n j a + k + 1 := by omega
        have hl : n j (a + min (CountingPath.d w) l) ≤ n j (a+l) :=
          (hn j).2.1 (add_le_add_right (min_le_right _ _) a)
        refine ⟨by omega, ?_⟩
        have m1 := hmono j true (hle (CountingPath.d u))
        have m2 := hmono j true (hle (CountingPath.d w))
        have h4 : v j true (a + min (CountingPath.d w) l) = v j true (a + min (CountingPath.d u) l) + 1 := by
          omega
        rw [hits, hits, e1, e2, Cell.hits_succ] at h4
        by_contra hb
        simp [hb] at h4
      · rintro ⟨hk, hb⟩
        have hr := Cell.elapsed_regular hn a
        have hkl : k + 1 ≤ Cell.elapsed a n j l := by
          change k + 1 ≤ n j (a+l) - n j a
          omega
        have level {i : ℕ} (hi : i ≤ Cell.elapsed a n j l) :
            ∃ u, n j (a + min (CountingPath.d u) l) = n j a + i := by
          obtain ⟨u, hu⟩ := Cell.level_seen hr hi
          have e (t : Time) : n j (a+t) = n j a + Cell.elapsed a n j t :=
            (Cell.elapsed_value hn t a j).symm
          refine ⟨u, ?_⟩
          rw [e]
          rcases le_total (CountingPath.d u) l with h | h
          · rw [min_eq_left h, hu]
          · rw [min_eq_right h, le_antisymm ((hr j).2.1 h |>.trans hu.le) hi]
        obtain ⟨u, hu⟩ := level (Nat.le_of_succ_le hkl)
        obtain ⟨w, hw⟩ := level hkl
        refine ⟨u, w, by omega, by omega, ?_⟩
        have m1 := hmono j true (hle (CountingPath.d u))
        have h4 : v j true (a + min (CountingPath.d w) l) = v j true (a + min (CountingPath.d u) l) + 1 := by
          rw [hits, hits, hu, hw, ← add_assoc, Cell.hits_succ, ite_eq_left hb]
        omega
    have hb : readBits (cropAt a l (storeField (fieldOf n b))) (j,k) =
        decide (n j a + k < n j (a+l) ∧ b (j, n j a + k) = true) := by
      unfold readBits
      exact decide_eq_decide.2 key
    rw [hb]
    split
    next h =>
      change Cell.cell _ = _
      cases e : b (j, n j a + k) <;> simp [h]
    next h => simp [h, Cell.cell]

end TetrominoDeposition.Mix.Shell
