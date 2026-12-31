/-
Le Chen. Inserting w letters o into the words where o is first and z leads the rest. The site
o is then ahead of z by at least w, and pairs (word, inserted places) are counted in two ways.
Used for Chapter 14.
-/
module

public import TetrominoDeposition.Mix.SlabCount
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Combinatorics.Enumerative.DoubleCounting

@[expose] public section
noncomputable section

open Finset Equiv

namespace TetrominoDeposition.Mix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n w T : ℕ} {o z : ι}
  {S : Finset (Fin (n+w))}

lemma places_card (hS : S.card = w) : Fintype.card {k // k ∉ S} = n := by
  rw [Fintype.card_subtype_compl,Fintype.card_fin,Fintype.card_coe,hS]
  omega

/-- The places outside S in some fixed order. -/
def places (hS : S.card = w) : {k // k ∉ S} ≃ Fin n := Fintype.equivFinOfCardEq (places_card hS)

/-- The word f outside S and the letter o on S. -/
def fillIn (hS : S.card = w) (o : ι) (f : Fin n → ι) : Fin (n+w) → ι :=
  fun k => if h : k ∈ S then o else f (places hS ⟨k,h⟩)

omit [Fintype ι] [DecidableEq ι] in
lemma fill_inj (hS : S.card = w) (o : ι) : Function.Injective (fillIn hS o) := by
  intro f g h
  funext k
  obtain ⟨⟨l,hl⟩,rfl⟩ := (places hS).surjective k
  simpa [fillIn,hl] using congrFun h l

omit [Fintype ι] in
lemma tally_fill (hS : S.card = w) (o : ι) (f : Fin n → ι) (i : ι) :
    tally (fillIn hS o f) i = tally f i + if i = o then w else 0 := by
  have h₁ : (univ.filter fun k => fillIn hS o f k = i ∧ k ∉ S).card = tally f i := by
    refine (card_bij (fun k _ => ((places hS).symm k).1) ?_ ?_ ?_).symm
    · intro k hk
      have hn := ((places hS).symm k).2
      refine mem_filter.2 ⟨mem_univ _,?_,hn⟩
      rw [fillIn,dite_eq_right hn]
      simpa using hk
    · intro a _ b _ h
      exact (places hS).symm.injective (Subtype.ext h)
    · intro k hk
      obtain ⟨hk,hn⟩ := (mem_filter.1 hk).2
      refine ⟨places hS ⟨k,hn⟩,?_,by simp⟩
      simpa [fillIn,hn] using hk
  have h₂ : (univ.filter fun k => fillIn hS o f k = i ∧ k ∈ S).card = if i = o then w else 0 := by
    split_ifs with hi
    · refine (congrArg card ?_).trans hS
      ext k
      by_cases hk : k ∈ S <;> simp [fillIn,hk,hi]
    · rw [card_eq_zero,filter_eq_empty_iff]
      rintro k _ ⟨hk,hs⟩
      exact hi (by simpa [fillIn,hs] using hk.symm)
  refine Eq.trans ?_ (congrArg₂ (· + ·) h₁ h₂)
  refine Eq.trans ?_ (Nat.add_comm _ _)
  unfold tally
  rw [← card_filter_add_card_filter_not (s:=univ.filter fun k => fillIn hS o f k = i)
    (p:=fun k => k ∈ S),filter_filter,filter_filter]

/-- The site o is ahead of z by w, and z leads the rest. -/
def ahead (n w : ℕ) (o z : ι) : Finset (Fin n → ι) :=
  univ.filter fun f => tally f z + w ≤ tally f o ∧ ∀ j, j ≠ o → tally f j ≤ tally f z

/-- The cost of a lead of w: only words with at most T letters o are used. -/
theorem lead_cost (h : z ≠ o) (T : ℕ) :
    (n+w).choose w * ((tops n o z).filter fun f => tally f o ≤ T).card ≤
      (T+w).choose w * (ahead (n+w) w o z).card := by
  let F := (tops n o z).filter fun f => tally f o ≤ T
  let G := (ahead (n+w) w o z).filter fun g => tally g o ≤ T+w
  let r := fun (S : Finset (Fin (n+w))) (g : Fin (n+w) → ι) => ∀ k ∈ S, g k = o
  have h₁ : ∀ S ∈ powersetCard w (univ : Finset (Fin (n+w))),
      F.card ≤ (G.filter fun g => r S g).card := by
    intro S hS
    have hc := (mem_powersetCard.1 hS).2
    refine card_le_card_of_injOn (fillIn hc o) (fun f hf => ?_) (fill_inj hc o).injOn
    obtain ⟨hf,ht⟩ := mem_filter.1 hf
    obtain ⟨_,hz,hj⟩ := mem_filter.1 hf
    refine mem_coe.2 (mem_filter.2 ⟨mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _,?_,?_⟩,?_⟩,?_⟩)
    · simpa [tally_fill,h] using hz
    · intro j hjo
      simpa [tally_fill,h,hjo] using hj j hjo
    · simpa [tally_fill] using ht
    · intro k hk
      simp [fillIn,hk]
  have h₂ : ∀ g ∈ G, ((powersetCard w (univ : Finset (Fin (n+w)))).filter fun S => r S g).card ≤
      (T+w).choose w := by
    intro g hg
    have e : ((powersetCard w (univ : Finset (Fin (n+w)))).filter fun S => r S g) =
        powersetCard w (univ.filter fun k => g k = o) := by
      ext S
      simp only [mem_filter,mem_powersetCard,true_and,r,subset_iff,mem_univ,implies_true]
      exact and_comm
    rw [e,card_powersetCard]
    exact Nat.choose_le_choose w (mem_filter.1 hg).2
  calc (n+w).choose w * F.card
      = ∑ S ∈ powersetCard w (univ : Finset (Fin (n+w))), F.card := by
        simp
    _ ≤ ∑ S ∈ powersetCard w (univ : Finset (Fin (n+w))), (G.filter fun g => r S g).card :=
        sum_le_sum h₁
    _ = ∑ g ∈ G, ((powersetCard w (univ : Finset (Fin (n+w)))).filter fun S => r S g).card :=
        sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r
    _ ≤ G.card * (T+w).choose w := sum_le_card_nsmul _ _ _ h₂
    _ ≤ (T+w).choose w * (ahead (n+w) w o z).card := by
        rw [mul_comm]
        exact Nat.mul_le_mul_left _ (card_le_card (filter_subset _ _))

end TetrominoDeposition.Mix
