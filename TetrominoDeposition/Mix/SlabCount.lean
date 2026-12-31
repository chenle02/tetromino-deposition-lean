/-
Le Chen. Words with uniform sites: how many have a given pair of sites on top. A permutation
of the sites keeps the number of words, so each choice has its fair share. Used for Chapter
14.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Perm

@[expose] public section
noncomputable section

open Finset Equiv

namespace TetrominoDeposition.Mix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} {o z o' z' : ι}

/-- The number of letters i in the word. -/
def tally (f : Fin n → ι) (i : ι) : ℕ := (univ.filter fun k => f k = i).card

omit [Fintype ι] in
lemma tally_perm (σ : Perm ι) (f : Fin n → ι) (i : ι) : tally (σ ∘ f) (σ i) = tally f i := by
  simp [tally]

/-- The site z has the largest count when o is left out. -/
def leads (n : ℕ) (o z : ι) : Finset (Fin n → ι) :=
  univ.filter fun f => ∀ j, j ≠ o → tally f j ≤ tally f z

/-- The site o has the largest count and z the largest of the others. -/
def tops (n : ℕ) (o z : ι) : Finset (Fin n → ι) :=
  univ.filter fun f => tally f z ≤ tally f o ∧ ∀ j, j ≠ o → tally f j ≤ tally f z

/-- Renaming the sites carries the words for (o,z) into those for their images. -/
lemma leads_perm (σ : Perm ι) : (leads n o z).card ≤ (leads n (σ o) (σ z)).card := by
  refine card_le_card_of_injOn (fun f => σ ∘ f) (fun f hf => ?_)
    fun f _ g _ h => σ.injective.comp_left h
  simp only [leads,coe_filter,mem_univ,true_and,Set.mem_ofPred_eq] at hf ⊢
  intro j hj
  obtain ⟨i,rfl⟩ := σ.surjective j
  rw [tally_perm,tally_perm]
  exact hf i fun h => hj (h ▸ rfl)

lemma tops_perm (σ : Perm ι) : (tops n o z).card ≤ (tops n (σ o) (σ z)).card := by
  refine card_le_card_of_injOn (fun f => σ ∘ f) (fun f hf => ?_)
    fun f _ g _ h => σ.injective.comp_left h
  simp only [tops,coe_filter,mem_univ,true_and,Set.mem_ofPred_eq] at hf ⊢
  refine ⟨by rw [tally_perm,tally_perm]; exact hf.1,fun j hj => ?_⟩
  obtain ⟨i,rfl⟩ := σ.surjective j
  rw [tally_perm,tally_perm]
  exact hf.2 i fun h => hj (h ▸ rfl)

omit [Fintype ι] in
/-- Any two distinct sites can be renamed to any other two. -/
lemma pair_perm (h : z ≠ o) (h' : z' ≠ o') : ∃ σ : Perm ι, σ o = o' ∧ σ z = z' := by
  let τ := swap o o'
  have ho : τ o = o' := swap_apply_left _ _
  have hz : τ z ≠ o' := fun e => h (τ.injective (e.trans ho.symm))
  refine ⟨τ.trans (swap (τ z) z'),?_,swap_apply_left _ _⟩
  change swap (τ z) z' (τ o) = o'
  rw [ho]
  exact swap_apply_of_ne_of_ne hz.symm h'.symm

/-- Among the words the site z leads the sites other than o in at least its fair share. -/
theorem lead_share (h : z ≠ o) :
    Fintype.card ι ^ n ≤ (Fintype.card ι - 1) * (leads n o z).card := by
  have cover : (univ : Finset (Fin n → ι)) ⊆ (univ.erase o).biUnion fun z' => leads n o z' := by
    intro f _
    obtain ⟨z',hz,hm⟩ := exists_max_image (univ.erase o) (tally f) ⟨z,by simp [h]⟩
    exact mem_biUnion.2 ⟨z',hz,by simpa [leads] using hm⟩
  have hs := (card_le_card cover).trans (card_biUnion_le.trans
    (sum_le_card_nsmul _ _ (leads n o z).card fun z' hz => ?_))
  · simpa [card_erase_of_mem] using hs
  · obtain ⟨σ,ho,hz'⟩ := pair_perm (ne_of_mem_erase hz) h
    simpa only [ho,hz'] using leads_perm (n:=n) (o:=o) (z:=z') σ

/-- The ordered pair (o,z) is on top in at least its fair share of the words. -/
theorem pair_share (h : z ≠ o) :
    Fintype.card ι ^ n ≤ Fintype.card ι * (Fintype.card ι - 1) * (tops n o z).card := by
  let T := (univ : Finset ι).sigma fun o' => univ.erase o'
  have cover : (univ : Finset (Fin n → ι)) ⊆ T.biUnion fun q => tops n q.1 q.2 := by
    intro f _
    obtain ⟨o',_,hm⟩ := exists_max_image univ (tally f) ⟨o,mem_univ _⟩
    have hne : (univ.erase o').Nonempty := by
      by_cases hz : z = o'
      · exact ⟨o,by simp [← hz,h.symm]⟩
      · exact ⟨z,by simp [hz]⟩
    obtain ⟨z',hz,hm'⟩ := exists_max_image (univ.erase o') (tally f) hne
    refine mem_biUnion.2 ⟨⟨o',z'⟩,by simpa [T] using hz,?_⟩
    simpa [tops] using And.intro (hm z' (mem_univ _)) hm'
  have hT : T.card = Fintype.card ι * (Fintype.card ι - 1) := by
    simp [T,card_sigma,card_erase_of_mem]
  have hs := (card_le_card cover).trans (card_biUnion_le.trans
    (sum_le_card_nsmul _ _ (tops n o z).card fun q hq => ?_))
  · simpa [hT] using hs
  · have hq' : q.2 ≠ q.1 := by simpa [T] using hq
    obtain ⟨σ,ho,hz'⟩ := pair_perm hq' h
    simpa only [ho,hz'] using tops_perm (n:=n) (o:=q.1) (z:=q.2) σ

end TetrominoDeposition.Mix
