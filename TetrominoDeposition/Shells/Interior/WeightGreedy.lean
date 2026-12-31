/-
Le Chen. Each added interval removes at least half a unit of mass. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.WeightSites

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Interior

open scoped Classical

variable {ι : Type} [Fintype ι]

lemma weight_greedy (n : ℕ) (h : ℝ) (P : ℤ → ι → Prop) (Y : Set ℤ) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : (∑ i, w i) ≤ (n:ℝ)/2)
    (hy : ∀ z ∈ Y, 1/2 ≤ ∑ i, if P z i then w i else 0)
    (hg : ∀ x ∈ Y, ∀ z ∈ Y, ∀ i, P x i → P z i → |(x:ℝ)-z| ≤ h/2) :
    Covered n h Y := by
  induction n generalizing Y w with
  | zero =>
    refine ⟨fun _ => 0,?_⟩
    intro z hz
    have hu := (hy _ hz).trans ((Finset.sum_le_sum fun i _ =>
      show (if P z i then w i else 0) ≤ w i by split <;> simp [hw]).trans hs)
    norm_num at hu
  | succ n ih =>
    rcases Y.eq_empty_or_nonempty with rfl | ⟨z,hz⟩
    · exact ⟨fun _ => 0,by simp⟩
    let v (i) := if P z i then 0 else w i
    have hv (i) : 0 ≤ v i := by unfold v; split <;> simp [hw]
    have he : (∑ i, v i) + (∑ i, if P z i then w i else 0) = ∑ i, w i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold v
      split <;> simp
    have hs' : (∑ i, v i) ≤ (n:ℝ)/2 := by
      rw [Nat.cast_succ] at hs
      linarith only [he,hs,hy z hz]
    refine weight_extend z (ih _ v hv hs' ?_ ?_)
    · rintro x ⟨hx,hxz⟩
      refine (hy x hx).trans_eq (Finset.sum_congr rfl fun i _ => ?_)
      by_cases hi : P x i
      · have hn : ¬ P z i := fun hj => (not_le.mpr hxz) (hg x hx z hz i hi hj)
        simp [v,hi,hn]
      · simp [hi]
    · exact fun x hx y hy => hg x hx.1 y hy.1

end TetrominoDeposition.Shells.Interior
