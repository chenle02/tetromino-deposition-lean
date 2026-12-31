/-
Le Chen. Staying on short pieces and taking the prescribed translation at zero. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.Variables.ShiftSum

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables

open Cell (AxisZ)
variable {X : AxisZ} {o : ZeroOption} {a b c : Layer} {M J v q s g D u w : ℝ}

lemma passive_stay (hr : RegularAxis X) (ha : IsLayer o a) (hb : IsLayer o b)
    (hab : a ≤ b) (hp : Passive a b) (x : ℤ) (v : ℝ) :
    Bridge X o v a b x 0 (v*(time b-time a)) := by
  obtain ⟨p,h,hc⟩ := stay hr ((hp.sub le_rfl hab).layer ha none) ((hp.sub hab le_rfl).layer hb none)
    hab x v
  rw [Bridge,add_zero]
  exact ⟨p,hp.endpoints h o,hc⟩

lemma point_action (hr : RegularAxis X) (hc : Cutting X)
    (ha : IsLayer o a) (hb : IsLayer o b) (hab : a ≤ b) (he : time a = time b) :
    ∃ j : ℤ, |j| ≤ 1 ∧ Takes X o a b j := by
  rcases lt_trichotomy (time a) 0 with h|h|h
  · have hp : Passive a b := Or.inl (earlier (a:=b) (b:=before 0) (he.symm.trans_lt h)).le
    exact ⟨0,by simp,fun x => (passive_stay hr ha hb hab hp x 0).imp fun _ h => h.1⟩
  · exact zero_step hc ha hb hab h (he.symm.trans h)
  · have hp : Passive a b := Or.inr (earlier (a:=after 0) (b:=a) h).le
    exact ⟨0,by simp,fun x => (passive_stay hr ha hb hab hp x 0).imp fun _ h => h.1⟩

lemma adjust_point (hr : RegularAxis X) (hc : Cutting X)
    (ha : IsLayer o a) (hb : IsLayer o b) (hab : a ≤ b) (he : time a = time b)
    (hu : 1 ≤ u) (hd : 2 ≤ D) :
    Adjust X o M J v q s g D a b u := by
  obtain ⟨i,hi,hb'⟩ := point_action hr hc ha hb hab he
  refine ⟨i,0,le_rfl,?_,?_,?_⟩
  · rw [he,sub_self,mul_zero,sub_zero]
    exact (show |(i:ℝ)| ≤ 1 by exact_mod_cast hi).trans hu
  · simp [he]; linarith
  intro j hj _ x _
  have : j = 0 := abs_nonpos_iff.mp hj
  subst j
  obtain ⟨p,hp⟩ := hb' x
  have ht := hp.1.2
  have hz : time p.first = time p.last := by rw [ht.1,ht.2,he]
  have h2 := (abs_le.mp (instant hp.1.1 hz v).2).2
  simp only [he,sub_self,mul_zero,Int.cast_zero,abs_zero,zero_add,add_zero,Bridge]
  exact ⟨p,hp,h2.trans (hd.trans (le_mul_of_one_le_right (by linarith) hu))⟩

lemma adjust_short (hr : RegularAxis X) (ha : IsLayer o a)
    (hb : IsLayer o b) (hab : a ≤ b) (hp : Passive a b)
    (hs : |s| ≤ q) (hq : q ≤ 1) (hu : time b - time a ≤ u)
    (hg : 0 ≤ g) (hd : 0 ≤ D) (hv : v ≤ D) :
    Adjust X o M J v q s g D a b u := by
  have ht := sub_nonneg.mpr (time_mono hab)
  refine ⟨0,0,le_rfl,?_,?_,?_⟩
  · rw [Int.cast_zero,zero_sub,abs_neg,abs_mul,abs_of_nonneg ht]
    exact (mul_le_of_le_one_left ht (hs.trans hq)).trans hu
  · rw [Int.cast_zero,zero_add]
    exact (mul_le_of_le_one_left ht hq).trans hu
  intro j hj _ x _
  have : j = 0 := abs_nonpos_iff.mp hj
  subst j
  simp only [add_zero,Int.cast_zero,abs_zero,zero_add]
  exact (passive_stay hr ha hb hab hp x v).weaken
    ((mul_le_mul_of_nonneg_right hv ht).trans ((mul_le_mul_of_nonneg_left hu hd).trans
      (le_add_of_nonneg_left (mul_nonneg hg ht))))

end TetrominoDeposition.Shells.Variables
