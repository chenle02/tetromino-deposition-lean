/-
Le Chen. The original paired word as a function of the merged word. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.SplitRest.Proposals

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Ring.SplitRest

open Graphical Confined Lift Crossing Exterior TwoChances ExteriorModel
open scoped Classical

variable {L : ℕ} [NeZero L] {n : Counts}

/-- With fixed exterior groups, the prefix contains only the arc singles. -/
lemma exterior_fixed (hn : regular n) (k : Cell.Bits) (T : Time) :
    (word (2*L) n k T).flatMap (output L false) =
      asm (offered (arcs L) true n k) fixedGroup T (launches L T n k) 0 := by
  induction hk : total (sites (2*L) n) T using Nat.strong_induction_on generalizing T with
  | _ m ih =>
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · simp [word, launches_eq, hk, lower_zero hk, asm, offered]
  · obtain ⟨u, s, h, i, hi⟩ := last_cut hn (hk ▸ hpos)
    have hlt : total (sites (2*L) n) s < m := by rw [← hk, h.total_eq hn hi]; omega
    have IH := ih _ hlt s rfl
    have hw := h.word_eq hn hi k
    have huT : word (2*L) n k u = word (2*L) n k T :=
      word_total (Finset.sum_congr rfl fun j _ => h.after j) k
    let a : Letter (2*L) := (i, Cell.cell (k (i.val, Function.leftLim (n i.val) u)))
    have hstep : offered (arcs L) true n k T = offered (arcs L) true n k s ++
        pick (arcs L) true a := by
      rw [offered, hw, List.flatMap_append, List.flatMap_singleton]; rfl
    have hc : launches L T n k = launches L s n k ++
        (if i ∉ arcs L ∧ i.val < L then [(u, a, true)] else []) := by
      by_cases hl : i.val < L
      · let j : ZMod L := i.val
        have hj : j.val = i.val := ZMod.val_natCast_of_lt hl
        have he : lower j = i := ZMod.val_injective _ ((lower_val j).trans hj)
        have hr : ring n j.val u := by rwa [hj]
        rw [cut_launches h.restrict hn hr]
        simp [extP, a, hj, he, hl, arcs, -ZMod.natCast_val]
      · rw [launches_congr (h.skip_upper hn hi (le_of_not_gt hl))]
        simp [hl]
    rw [hc, hw, List.flatMap_append, List.flatMap_singleton]
    change _ ++ output L false a = _
    by_cases ha : i ∉ arcs L ∧ i.val < L
    · have ht : offered (arcs L) true n k T = offered (arcs L) true n k s := by
        simp [hstep, pick, emit, a, ha.1]
      have hu : offered (arcs L) true n k u = offered (arcs L) true n k T := by
        simp only [offered, huT]
      rw [ite_eq_left ha, asm_snoc, hu, List.drop_length, List.append_nil,
        asm_top _ _ (hu.trans ht) _ 0, ← IH]
      simp [output, pick, emit, a, ha.1, (first_iff i).mpr ha.2, fixedGroup, duplicate]
    · rw [ite_eq_right ha, List.append_nil, asm_extend _ _ hstep _ 0
        (fun d hd => prefix_mono _ true hn k ((launches_standing hn s k).1.2.2 d hd).1)
        (Nat.zero_le _), ← IH]
      by_cases hA : i ∈ arcs L
      · simp [output, pick, emit, a, hA]
      · have hh : ¬ i.val < (twin i).val := fun hh => ha ⟨hA, (first_iff i).mp hh⟩
        simp [output, pick, emit, a, hA, hh]

lemma original {n₁ n₂ : Counts} {k₁ k₂ : Cell.Bits}
    (h₁ : regular n₁) (h₂ : regular n₂) (hm : regular (mergeCounts L n₁ n₂))
    (r : Time) :
    paired (launches L r n₁ k₁) r n₂ (bitsOf true) (rowsFor (2*L) true k₂) =
      (word (2*L) (mergeCounts L n₁ n₂) (mergeBits L k₁ k₂) r).flatMap (output L false) := by
  have hD := (launches_standing (L := L) h₁ r k₁).1
  have he : (launches L r n₁ k₁).filter (fun d => decide (d.1 ≤ r)) = launches L r n₁ k₁ :=
    upto_launches h₁ le_rfl k₁
  rw [paired, he, insert_eq hD true h₂, exterior_fixed hm, launches_merge hm h₁,
    arcs_merge hm h₂]

end TetrominoDeposition.Ring.SplitRest
