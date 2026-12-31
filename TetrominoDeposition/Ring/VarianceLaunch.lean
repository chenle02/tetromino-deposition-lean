/-
Le Chen. Launch times determine the ranked anchors, for P:ring-variance. Book, Chapter 1.
-/
module

public import TetrominoDeposition.Ring.VarianceTarget
public import TetrominoDeposition.Ring.Ranks

@[expose] public section
noncomputable section

open Function Set
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

variable {L : ℕ} [NeZero L]

/-- At every time the first ranked anchors give back the counts of all sites. -/
def RanksCount (c : SiteCounts L) : Prop :=
  ∀ (s : Time) (i : ZMod L),
    c i s = ((Finset.range (total c s)).filter fun k => anchor c k = i).card

variable {c : SiteCounts L} {t : Time} {m : ℕ} {x : Fin m → ZMod L} {τ : Fin m → Time}

lemma LaunchTimes.total_until (h : LaunchTimes c t x τ) {s : Time} (hs : s ≤ t) :
    total c s = (Finset.univ.filter fun k => τ k ≤ s).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := x) (t := Finset.univ) (fun _ _ => by simp)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h.2.2 s hs i, Finset.filter_filter]
  exact congrArg Finset.card (Finset.filter_congr fun k _ => and_comm)

lemma LaunchTimes.total_end (h : LaunchTimes c t x τ) : total c t = m := by
  rw [h.total_until le_rfl, Finset.filter_true_of_mem fun k _ => h.2.1 k, Finset.card_univ,
    Fintype.card_fin]

lemma LaunchTimes.total_at (h : LaunchTimes c t x τ) (j : Fin m) :
    total c (τ j) = j.val + 1 := by
  rw [h.total_until (h.2.1 j)]
  have e : (Finset.univ.filter fun k => τ k ≤ τ j) = Finset.Iic j := by
    ext k; simp [h.1.le_iff_le]
  rw [e, Fin.card_Iic]

/-- The first p launches and the first p ranks have the same sites. -/
lemma LaunchTimes.prefix_count (h : LaunchTimes c t x τ) (hc : RanksCount c) (p : ℕ) (hp : p ≤ m)
    (i : ZMod L) :
    (Finset.univ.filter fun k : Fin m => x k = i ∧ k.val < p).card =
      ((Finset.range p).filter fun k => anchor c k = i).card := by
  rcases p with _ | j
  · simp
  · let k : Fin m := ⟨j, hp⟩
    have e := (h.2.2 (τ k) (h.2.1 k) i).symm.trans (hc (τ k) i)
    rw [h.total_at k] at e
    rw [← e]
    refine congrArg Finset.card (Finset.filter_congr fun a _ => and_congr_right fun _ => ?_)
    rw [h.1.le_iff_le, Nat.lt_succ_iff]
    rfl

/-- The anchor of launch j is the anchor of rank j. -/
lemma LaunchTimes.anchor_eq (h : LaunchTimes c t x τ) (hc : RanksCount c) (j : Fin m) :
    x j = anchor c j.val := by
  by_contra hne
  have h1 := h.prefix_count hc j.val j.isLt.le (x j)
  have h2 := h.prefix_count hc (j.val + 1) j.isLt (x j)
  rw [Finset.range_add_one, Finset.filter_insert, ite_eq_right (Ne.symm hne), ← h1] at h2
  refine absurd h2 (Finset.card_lt_card ?_).ne'
  refine Finset.ssubset_iff_of_subset (fun a ha => ?_) |>.mpr ⟨j, ?_, ?_⟩
  · have := (Finset.mem_filter.mp ha).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, this.1, this.2.trans (Nat.lt_succ_self _)⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, Nat.lt_succ_self _⟩
  · intro ha; exact lt_irrefl _ (Finset.mem_filter.mp ha).2.2

omit [NeZero L] in
lemma dropProfile_height (z : ℕ → Letter L) (n : ℕ) :
    dropProfile (fun k : Fin n => (z k).1) (fun k : Fin n => (z k).2) = height z n := by
  unfold dropProfile height
  rw [List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.map_map]
  rfl

/-- The profile of the launches is the ranked profile. -/
lemma LaunchTimes.profile_eq (h : LaunchTimes c t x τ) (hc : RanksCount c) (g : ℕ → Mark) :
    dropProfile x (fun k => g k) = height (fun k => (anchor c k, g k)) (total c t) := by
  rw [h.total_end, ← dropProfile_height]
  exact congrArg (fun y => dropProfile y fun k : Fin m => g k) (funext fun j => h.anchor_eq hc j)

end TetrominoDeposition.Ring
