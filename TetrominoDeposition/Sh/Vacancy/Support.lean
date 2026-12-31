/- Le Chen. X1a. Finite support, genuine maxima and price exceptions. -/
module

public import TetrominoDeposition.Sh.Vacancy.Labels

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped Classical

namespace TetrominoDeposition.Sh.Vacancy
open Graphical Shells Anchor

variable {D : Rows} {b : ℝ} {i j z : ℤ} {F H : Scores}

open Exchange.PriceIdentity

structure BoundedRows (D : Rows) : Prop where
  finA : (live D.A).Finite
  finB : (live D.B).Finite
  reached : (live D.A).Nonempty
  cont : ∀ i, D.H i ≠ ⊥

def Sorted (D : Rows) (b : ℝ) : Prop :=
  ∀ i j, label D b i = some true → label D b j = some false → i < j

lemma present : i ∈ live (combined D b) ↔ i ∈ live D.A ∪ live D.B := by
  simp [live,combined]; tauto

lemma finite_launch (hf : (live F).Finite) (j : ℤ) : (live (launch j F)).Finite := by
  refine (hf.union (show ({j-1,j,j+1} : Set ℤ).Finite by simp)).subset ?_
  intro i hi
  by_cases h : i = j ∨ i = j-1 ∨ i = j+1
  · right; simp only [mem_insert_iff, mem_singleton_iff]; tauto
  left
  simpa only [live,mem_ofPred_eq,launch,ite_eq_right (not_or.mp h).1,ite_eq_right (not_or.mp h).2] using hi

lemma launch_ge (F : Scores) (j i : ℤ) : F i ≤ launch j F i := by
  unfold launch
  split_ifs with h
  · subst i
    cases F j <;> simp [-WithBot.coe_one,← WithBot.coe_add]
  · exact le_max_left _ _
  exact le_rfl

lemma BoundedRows.up (h : BoundedRows D) (j : ℤ) : BoundedRows (update D j) := by
  obtain ⟨x,hx⟩ := h.reached
  exact ⟨finite_launch h.finA _,finite_launch h.finB _,
    ⟨x,ne_bot_of_gt ((bot_lt_iff_ne_bot.mpr hx).trans_le (launch_ge D.A j x))⟩,h.cont⟩

lemma BoundedRows.finite (h : BoundedRows D) (b : ℝ) : (live (combined D b)).Finite :=
  (h.finA.union h.finB).subset fun _ hi => present.mp hi

lemma BoundedRows.shift (h : BoundedRows D) (b : ℝ) : (live (hat D b)).Finite :=
  ((h.finite b).union ((h.finite b).image (fun z => z - 1))).subset
    (shiftArr_support_subset (fun _ hz => hz))

lemma dest_le (D : Rows) (b : ℝ) (i : ℤ) : combined D b i ≤ hat D b (dest D b i) := by
  unfold hat dest Exchange.PriceSample.shiftArr
  split
  next h => rw [sub_add_cancel,ite_eq_left h]; exact le_max_right _ _
  next => exact le_max_left _ _

lemma image_live (D : Rows) (b : ℝ) :
    dest D b '' live (combined D b) = live (hat D b) := by
  ext i
  constructor
  · rintro ⟨j,hj,rfl⟩
    exact ne_bot_of_gt ((bot_lt_iff_ne_bot.mpr hj).trans_le (dest_le D b j))
  intro hi
  change hat D b i ≠ ⊥ at hi
  unfold hat Exchange.PriceSample.shiftArr at hi
  by_cases h : label D b (i+1) = some true
  · exact ⟨i+1,(fun e => by rw [none_iff.mpr e] at h; cases h),by simp [dest,h]⟩
  rw [ite_eq_right h,max_bot_right] at hi
  split at hi
  · exact (hi rfl).elim
  next h' => exact ⟨i,hi,ite_eq_right h'⟩

lemma labelled (h : i ∈ live (combined D b)) :
    label D b i = some true ∨ label D b i = some false := by
  rcases e : label D b i with _|_|_
  · exact (h (none_iff.mp e)).elim
  · exact .inr rfl
  · exact .inl rfl

lemma landing_inj (ho : Sorted D b) : InjOn (dest D b) (live (combined D b)) := by
  intro x hx y hy h
  have h₁ := labelled hx
  have h₂ := labelled hy
  unfold dest at h
  split_ifs at h with ex ey ey
  · omega
  · have := ho _ _ ex (h₂.resolve_left ey); omega
  · have := ho _ _ ey (h₁.resolve_left ex); omega
  · exact h

lemma BoundedRows.base_eq (h : BoundedRows D) (b : ℝ) :
    value (hat D b) D.H = ↑(base D b) := by
  obtain ⟨i,hi⟩ := h.reached
  have hh : dest D b i ∈ live (hat D b) := (image_live D b) ▸
    mem_image_of_mem (dest D b) (present.mpr (.inl hi))
  have he : value (hat D b) D.H ≠ ⊥ :=
    gSup_ne_bot_of_some hh (h.cont _) (gSup_range_finite _ (h.shift b))
  obtain ⟨v,hv⟩ := WithBot.ne_bot_iff_exists.mp he
  rw [base,← hv]; rfl

lemma swap (h : BoundedRows D) (b : ℝ) (j : ℤ) :
    value (hat D b) (backward j D.H) = value (launch j (hat D b)) D.H :=
  Pair.transpose _ _ _ (gSup_range_finite _ (h.shift b)).bddAbove
    (gSup_range_finite _ (finite_launch (h.shift b) _)).bddAbove

lemma last_eq (h : BoundedRows D) (b : ℝ) (j : ℤ) :
    value (hat D b) (backward j D.H) = ↑(last D b j) := by
  have hh : value (hat D b) D.H ≠ ⊥ := by rw [h.base_eq]; simp
  have he : value (hat D b) (backward j D.H) ≠ ⊥ := by
    rw [swap h]
    apply ne_bot_of_gt
    refine (bot_lt_iff_ne_bot.mpr hh).trans_le (csSup_le (range_nonempty _) ?_)
    rintro _ ⟨x,rfl⟩
    exact (add_le_add_left (launch_ge _ _ x) _).trans
      (le_csSup (gSup_range_finite _ (finite_launch (h.shift b) j)).bddAbove ⟨x,rfl⟩)
  obtain ⟨v,hv⟩ := WithBot.ne_bot_iff_exists.mp he
  rw [last,← hv]; rfl

lemma quiet (h : i ∉ live D.A ∪ live D.B) : update D i = D := by
  have ha : D.A i = ⊥ := by_contra fun he => h (.inl he)
  have hb : D.B i = ⊥ := by_contra fun he => h (.inr he)
  rw [update,Pair.launch_vacant ha,Pair.launch_vacant hb]

lemma finite_tie (h : BoundedRows D) : {b | tie D b}.Finite := by
  refine (h.finA.image (fun i => (D.A i).unbotD 0 - (D.B i).unbotD 0)).subset ?_
  rintro b ⟨i,hi,e⟩
  refine ⟨i,hi,?_⟩
  dsimp only
  rw [e] at hi ⊢
  cases he : D.B i <;> simp [he,← WithBot.coe_add] at hi ⊢

lemma finite_ex (h : BoundedRows D) : (exceptions D).Finite := by
  refine ((finite_tie h).union ((h.finA.union h.finB).biUnion
    (fun j _ => finite_tie (h.up j)))).subset ?_
  rintro b (hb|⟨j,hj⟩)
  · exact .inl hb
  by_cases hx : j ∈ live D.A ∪ live D.B
  · exact .inr (mem_biUnion hx hj)
  rw [quiet hx] at hj
  exact .inl hj

lemma regular_rows (h : BoundedRows D) (ho : ∀ b, Sorted D b) : Regular D :=
  ⟨h.finA,h.finB,h.cont,finite_ex h,fun b =>
    ⟨ho b,landing_inj (ho b),image_live D b,h.base_eq b,fun j =>
      ⟨(h.up j).base_eq b,swap h b j,last_eq h b j⟩⟩⟩

end TetrominoDeposition.Sh.Vacancy
