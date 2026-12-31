/- Le Chen. X3. Survival of old scores after a launch and a shift. -/
module

public import TetrominoDeposition.Sh.VacancyBounds.Ranges

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped Classical NNReal

namespace TetrominoDeposition.Sh.Vacancy.Bounds

open Graphical Shells Anchor CuttingPlanarity

variable {D : Rows} {z i j : ℤ} {a d b u w : ℝ}

lemma finite_post (h : Regular D) (b : ℝ) (j : ℤ) :
    (live (hat (update D j) b)).Finite := by
  let S := (live D.A ∪ live D.B) ∪ Icc (j-1) (j+1)
  have hf : S.Finite := (h.1.union h.2.1).union (finite_Icc _ _)
  have vac (i : ℤ) (hi : i ∉ S) : combined (update D j) b i = ⊥ := by
    have ha : D.A i = ⊥ := by by_contra e; exact hi (.inl (.inl e))
    have hb : D.B i = ⊥ := by by_contra e; exact hi (.inl (.inr e))
    have ho : ¬ (j-1 ≤ i ∧ i ≤ j+1) := fun q => hi (.inr q)
    simp [combined,update,launch,show i ≠ j by omega,show i ≠ j-1 by omega,
      show i ≠ j+1 by omega,ha,hb]
  apply (hf.union (hf.image fun i => i-1)).subset
  intro i hi
  by_contra e
  have ha := vac i (fun q => e (.inl q))
  have hb := vac (i+1) (fun q => e (.inr ⟨_,q,by simp⟩))
  exact hi (by simp [hat,Exchange.PriceSample.shiftArr,ha,hb])

lemma first_least (h : Regular D) (b : ℝ) (j i : ℤ) :
    hat (update D j) b i + D.H i ≤ ↑(first D b j) := by
  let F := hat (update D j) b
  let f := fun k => F k + D.H k
  have hb : BddAbove (range f) := by
    apply ((Set.Finite.insert (⊥ : WithBot ℝ) ((finite_post h b j).image f)).bddAbove).mono
    rintro _ ⟨k,rfl⟩
    by_cases he : F k = ⊥
    · exact Or.inl (by simp [f,he])
    · exact Or.inr ⟨k,he,rfl⟩
  rw [← ((h.2.2.2.2 b).2.2.2.2 j).1]
  exact le_csSup hb ⟨i,rfl⟩

lemma shifted (D : Rows) (b : ℝ) (i : ℤ) :
    combined D b i ≤ hat D b (dest D b i) := by
  unfold dest hat Exchange.PriceSample.shiftArr
  split
  next h => exact le_max_of_le_right (by simp [h])
  next h => exact le_max_of_le_left (by simp)

lemma kept (h : Regular D) (hr : Ranges D z)
    (he : ↑u ≤ combined (update D j) b i) :
    ∃ k, (k = i-1 ∨ k = i) ∧ u + height D k ≤ first D b j := by
  let k := dest (update D j) b i
  refine ⟨k,by unfold k dest; split <;> simp,?_⟩
  have hl := first_least h b j k
  rw [hr.2.1 k] at hl
  rw [← WithBot.coe_le_coe (α := ℝ), WithBot.coe_add]
  exact (add_le_add_left (he.trans (shifted _ _ _)) _).trans hl

lemma launch_le (F : Scores) (i j : ℤ) : F i ≤ launch j F i := by
  by_cases hi : i = j
  · subst i
    simp only [launch,ite_true]
    cases F j with
    | bot => exact bot_le
    | coe r => rw [← WithBot.coe_add,WithBot.coe_le_coe]; linarith
  simp only [launch,hi,ite_false]
  split
  · exact le_max_left _ _
  · exact le_rfl

lemma preserve (D : Rows) (b : ℝ) (j i : ℤ) :
    combined D b i ≤ combined (update D j) b i :=
  max_le_max (launch_le _ _ _) (add_le_add_left (launch_le _ _ _) _)

lemma floor_one (h : Regular D) (hr : Ranges D z) (b : ℝ) (j : ℤ)
    (hi : i ∈ live D.A ∪ live D.B) (hu : ↑u ≤ combined D b i) :
    u + height D i - reachVariation D ≤ first D b j := by
  obtain ⟨k,hk,hv⟩ := kept h hr (hu.trans (preserve D b j i))
  rcases hk with rfl|rfl
  · have hi' : |i| ≤ radius D := hr.1.2 ⟨i,hi,rfl⟩
    have hv' := (abs_le.mp (hr.2.2.2.2 ⟨i-1,by rw [abs_le]; rw [abs_le] at hi'; omega,rfl⟩)).2
    rw [sub_add_cancel] at hv'
    linarith
  · linarith [(variation hr).2]

lemma floor_bound (h : Regular D) (hr : Ranges D z)
    (ha : Opt D.A D.H a) (hd : Opt D.B D.H d) (b : ℝ) (j : ℤ) :
    max a (d+b) - reachVariation D ≤ first D b j := by
  rw [← max_sub_sub_right]
  apply max_le
  · obtain ⟨i,u,hu,he⟩ := ha.realizes
    rw [hu,hr.2.1,← WithBot.coe_add,WithBot.coe_eq_coe] at he
    rw [← he]
    exact floor_one h hr b j (.inl (show D.A i ≠ ⊥ by simp [hu])) (hu.ge.trans (le_max_left _ _))
  · obtain ⟨i,w,hw,he⟩ := hd.realizes
    rw [hw,hr.2.1,← WithBot.coe_add,WithBot.coe_eq_coe] at he
    rw [← he,add_right_comm]
    apply floor_one h hr b j (.inr (show D.B i ≠ ⊥ by simp [hw]))
    rw [WithBot.coe_add,← hw]
    exact le_max_right _ _

end TetrominoDeposition.Sh.Vacancy.Bounds
