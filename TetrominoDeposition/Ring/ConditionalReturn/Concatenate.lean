/-
Le Chen. Concatenating confined returns on a deterministic partition. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalReturn.Rewards
public import TetrominoDeposition.Ring.ConditionalBox.Level

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Returns

open Graphical Lift Confined Box

variable {L : ℕ} [NeZero L] {s t r : Time} {n : Counts} {m : Cell.Bits}

/-- The two boundaries belong to the preceding windows. -/
def sliceWord (L : ℕ) [NeZero L] (n : Counts) (m : Cell.Bits) (s t : Time) :=
  (word L n m t).drop (total (sites L n) s)

lemma slice_self (L : ℕ) [NeZero L] (n : Counts) (m : Cell.Bits) (s : Time) :
    sliceWord L n m s s = [] := by
  exact List.drop_eq_nil_of_le (by simp [word])

lemma slice_append (L : ℕ) [NeZero L] (hn : regular n) (m : Cell.Bits)
    (hsr : s ≤ r) (hrt : r ≤ t) :
    sliceWord L n m s t = sliceWord L n m s r ++ sliceWord L n m r t := by
  have hl : total (sites L n) s ≤ (word L n m r).length := by
    simpa only [word,List.length_map,List.length_range] using total_mono L hn hsr
  have he : total (sites L n) r = (word L n m r).length := by simp [word]
  obtain ⟨v,hv⟩ := prefix_word L hn m r t hrt
  unfold sliceWord
  rw [← hv,he,List.drop_append_of_le_length hl,List.drop_append_length]

omit [NeZero L] in
lemma append_return {u w : List (Letter L)} {x q p : ℤ} {d : ℝ}
    (hu : q ∈ confinedWeights u x d) (hw : p ∈ confinedWeights w x d) :
    q+p ∈ confinedWeights (u++w) x d := by
  obtain ⟨_,⟨a,ha,rfl⟩,hu⟩ := hu
  obtain ⟨_,⟨b,hb,rfl⟩,hw⟩ := hw
  refine ⟨seen x (b ++ a),⟨b ++ a,?_,rfl⟩,?_⟩
  · rw [List.reverse_append,walk_append_iff]
    exact ⟨x,b,a,q,p,hb,ha,rfl,rfl⟩
  · intro y hy
    simp only [seen,mem_ofPred_eq,List.mem_cons,List.mem_append] at hy
    rcases hy with h|h|h
    · exact hu y (List.mem_cons.mpr (Or.inl h))
    · exact hw y (List.mem_cons.mpr (Or.inr h))
    · exact hu y (List.mem_cons.mpr (Or.inr h))

/-- The k pieces make an actual return with the sum of their rewards.
The lift at each cut is x, including across empty pieces. -/
lemma concatenate {j : ℕ} {d h : ℝ} {x : ℤ} (hn : regular n) (hst : s ≤ t)
    (hd : 0 ≤ d)
    (pieces : ∀ i < 2^j, ∃ q ∈ confinedWeights
      (sliceWord L n m (grid s t j i) (grid s t j (i+1))) x d, h ≤ (q:ℝ)) :
    2^j * h ≤ ((sSup (confinedWeights (sliceWord L n m s t) x d) : ℤ) : ℝ) := by
  have aux (i : ℕ) (hi : i ≤ 2^j) :
      ∃ q ∈ confinedWeights (sliceWord L n m s (grid s t j i)) x d, i*h ≤ (q:ℝ) := by
    induction i with
    | zero =>
      rw [show grid s t j 0 = s by simp [grid],slice_self]
      obtain ⟨q,hq,hq'⟩ := confined_stay ([] : List (Letter L)) x hd
      exact ⟨q,hq,by rw [Nat.cast_zero,zero_mul]; exact_mod_cast hq'⟩
    | succ i ih =>
      obtain ⟨q,hq,hq'⟩ := ih (Nat.le_of_succ_le hi)
      obtain ⟨p,hp,hp'⟩ := pieces i hi
      have hs : s ≤ grid s t j i := le_self_add
      rw [slice_append L hn m hs (grid_mono s t j (Nat.le_succ i))]
      refine ⟨q+p,append_return hq hp,?_⟩
      rw [Nat.cast_succ,add_mul,one_mul,Int.cast_add]
      exact add_le_add hq' hp'
  obtain ⟨q,hq,hq'⟩ := aux (2^j) le_rfl
  have he : grid s t j (2^j) = t := by
    rw [grid,Nat.cast_pow,Nat.cast_ofNat,mul_div_cancel₀ _ (pow_ne_zero _ two_ne_zero),
      add_tsub_cancel_of_le hst]
  rw [he] at hq
  rw [Nat.cast_pow,Nat.cast_ofNat] at hq'
  exact hq'.trans (Int.cast_le.mpr ((confined_greatest _ x hd).2 hq))

end TetrominoDeposition.Ring.Returns
