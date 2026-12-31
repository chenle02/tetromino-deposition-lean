/-
Le Chen. Read the same record with the arc launches fixed. Book, Chapter 17.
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

/-- In this reading the fixed groups are precisely the single arc letters. -/
lemma arcs_fixed (hn : regular n) (k : Cell.Bits) (e : Bool) (T : Time) :
    (word (2*L) n k T).flatMap (output L e) =
      asm (offered (arcs L)ᶜ e n k) fixedGroup T (singles L n k T) 0 := by
  induction hk : total (sites (2*L) n) T using Nat.strong_induction_on generalizing T with
  | _ m ih =>
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · simp [word, singles, hk, asm, offered]
  · obtain ⟨u, s, h, i, hi⟩ := last_cut hn (hk ▸ hpos)
    have hlt : total (sites (2*L) n) s < m := by rw [← hk, h.total_eq hn hi]; omega
    have IH := ih _ hlt s rfl
    have hw := h.word_eq hn hi k
    have huT : word (2*L) n k u = word (2*L) n k T :=
      word_total (Finset.sum_congr rfl fun j _ => h.after j) k
    rw [cut_singles h hn hi, hw, List.flatMap_append, List.flatMap_singleton]
    by_cases ha : i ∈ arcs L
    · have ht : offered (arcs L)ᶜ e n k T = offered (arcs L)ᶜ e n k s := by
        simp [offered, hw, pick, emit, ha]
      have hu : offered (arcs L)ᶜ e n k u = offered (arcs L)ᶜ e n k T := by
        simp only [offered, huT]
      rw [ite_eq_left ha, asm_snoc, hu, List.drop_length, List.append_nil,
        asm_top _ _ (hu.trans ht) _ 0, ← IH]
      simp [output, ha, fixedGroup]
    · have ht : offered (arcs L)ᶜ e n k T = offered (arcs L)ᶜ e n k s ++
          pick (arcs L)ᶜ e (i, Cell.cell (k (i.val, Function.leftLim (n i.val) u))) := by
        rw [offered, hw, List.flatMap_append, List.flatMap_singleton]; rfl
      rw [ite_eq_right ha, List.append_nil, asm_extend _ _ ht _ 0
        (fun d hd => prefix_mono _ e hn k ((standing hn k s).2.2 d hd).1)
        (Nat.zero_le _), ← IH]
      simp [output, ha]

/-- For each channel this reading has the same background from copy two.
Its exterior proposals come only from copy one. -/
lemma with_singles {n₁ n₂ : Counts} {k₁ k₂ : Cell.Bits}
    (h₁ : regular n₁) (h₂ : regular n₂) (hm : regular (mergeCounts L n₁ n₂))
    (e : Bool) (r : Time) :
    pairedWord (arcs L)ᶜ r (singles L n₂ k₂ r) n₁ (bitsOf e) (rowsFor (2*L) e k₁) =
      (word (2*L) (mergeCounts L n₁ n₂) (mergeBits L k₁ k₂) r).flatMap (output L e) := by
  rw [insert_eq (standing h₂ k₂ r) e h₁, arcs_fixed hm, singles_merge hm h₂,
    outside_merge hm h₁]

end TetrominoDeposition.Ring.SplitRest
