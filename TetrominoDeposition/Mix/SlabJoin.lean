/-
Le Chen. The two parts of the slab joined. Before the sticky launch at the vacancy o the site
o is ahead of z by w. In the whole slab z leads all the sites other than o. Used for Chapter
14.
-/
module

public import TetrominoDeposition.Mix.SlabNumbers
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section
noncomputable section

open Finset

namespace TetrominoDeposition.Mix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {a b w K s : ℕ} {o z : ι}

omit [Fintype ι] in
lemma tally_append (f : Fin a → ι) (g : Fin b → ι) (i : ι) :
    tally (Fin.append f g) i = tally f i + tally g i := by
  unfold tally
  simp only [card_filter,Fin.sum_univ_add,Fin.append_left,Fin.append_right]

/-- The slab words that pay a lead of w when the sticky launch at o comes after a letters. -/
def slabWords (a b w : ℕ) (o z : ι) : Finset (Fin (a+b) → ι) :=
  univ.filter fun f => tally (fun k => f (Fin.castAdd b k)) z + w ≤
    tally (fun k => f (Fin.castAdd b k)) o ∧ ∀ j, j ≠ o → tally f j ≤ tally f z

lemma join_card (a b w : ℕ) (o z : ι) :
    (ahead a w o z).card * (leads b o z).card ≤ (slabWords a b w o z).card := by
  rw [← card_product]
  refine card_le_card_of_injOn (fun q => Fin.append q.1 q.2) (fun q hq => ?_) fun q _ r _ h => ?_
  · obtain ⟨h₁,h₂⟩ := mem_product.1 hq
    obtain ⟨_,hw,hj⟩ := mem_filter.1 h₁
    refine mem_coe.2 (mem_filter.2 ⟨mem_univ _,?_,fun j hjo => ?_⟩)
    · simpa only [Fin.append_left] using hw
    · rw [tally_append,tally_append]
      exact Nat.add_le_add (hj j hjo) ((mem_filter.1 h₂).2 j hjo)
  · refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
    · simpa only [Fin.append_left] using congrFun h (Fin.castAdd b k)
    · simpa only [Fin.append_right] using congrFun h (Fin.natAdd a k)

/-- The share of the slab words that pay a lead of w, for a first part with K letters for each
site and w more. The second part may have any length. -/
theorem slab_share (h : z ≠ o) (hK : 0 < K) (hs : s ≤ 2*K)
    (hl : 4*K*Real.log (2*(Fintype.card ι:ℝ)^2) ≤ (s:ℝ)^2) (w b : ℕ) :
    (Fintype.card ι:ℝ)^(K * Fintype.card ι + w + b) ≤
      2*(Fintype.card ι:ℝ)^3 * Real.exp (w*((s+w)/K)) *
        ((slabWords (K * Fintype.card ι + w) b w o z).card : ℝ) := by
  have h₁ := ahead_share h hK hs hl w
  have h₂ : (Fintype.card ι:ℝ)^b ≤ Fintype.card ι * ((leads b o z).card : ℝ) := by
    exact_mod_cast (lead_share (n:=b) h).trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
  have h₃ : ((ahead (K * Fintype.card ι + w) w o z).card : ℝ) * (leads b o z).card ≤
      (slabWords (K * Fintype.card ι + w) b w o z).card := by exact_mod_cast join_card _ _ _ _ _
  rw [pow_add]
  refine (mul_le_mul h₁ h₂ (by positivity) (by positivity)).trans (le_trans (le_of_eq ?_)
    (mul_le_mul_of_nonneg_left h₃
      (by positivity : 0 ≤ 2*(Fintype.card ι:ℝ)^3 * Real.exp (w*((s+w)/K)))))
  ring

end TetrominoDeposition.Mix
