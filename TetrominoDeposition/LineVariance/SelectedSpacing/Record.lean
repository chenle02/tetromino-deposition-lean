/-
Le Chen. T:line-variance, L:jar-spacing. Dependence on lists and measurability, Chapter 13. Use the
all-input chain of Graphical/Target.lean.
-/
module

public import TetrominoDeposition.LineVariance.SelectedSpacing.SpacingTarget
public import TetrominoDeposition.Graphical.Depth

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.LineVariance.SelectedSpacing

open Graphical

open Cell.Competition (sliceEnd)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {n n' : Counts} {T : Time}

lemma sameRecord.symm (h : sameRecord n n' T) : sameRecord n' n T := by
  refine ⟨fun a => (h.1 a).symm, fun i hi a => (h.2.1 i hi a).symm, ?_⟩
  intro p q hp hq e
  rw [← h.1] at hp hq
  exact (h.2.2 p q hp hq e).symm

/-- Only the next possible covering anchors need their times compared
to the previous launch. Each new position has offset between −1 and 4. -/
lemma transfer (hn : regular n) (hn' : regular n') (h : sameRecord n n' T)
    (k : ℕ) (x : ℤ) (w w' : Set Time) (hw : ∀ u ∈ w, u ≤ T)
    (move : ∀ j ∈ Finset.Icc (0 : ℤ) 3, ∀ i < n (x-j) T,
      arrival n (x-j) T i ∈ w → arrival n' (x-j) T i ∈ w') :
    chain n 0 k x w → chain n' 0 k x w' := by
  induction k generalizing x w w' with
  | zero => exact fun _ => trivial
  | succ k ih =>
    rw [chain,chain]
    rintro ⟨u,hu,j,hj,hr,c,hc,tail⟩
    let i := leftLim (n (x-j)) u
    obtain ⟨hi,he⟩ := arrival_of_ring hn hr (hw _ hu)
    have hi' : i < n' (x-j) T := by rw [← h.1]; exact hi
    refine ⟨_,move j hj i hi (he.symm ▸ hu),j,hj,(arrival_spec hn' hi').1,c,hc,?_⟩
    apply ih _ (Ioo 0 u) _ (fun _ hv => hv.2.le.trans (hw _ hu)) _ tail
    intro l hl r hr' hv
    refine ⟨(arrival_spec hn' (show r < n' (x-j+c-l) T by rw [← h.1]; exact hr')).1.1,?_⟩
    apply (h.2.2 (x-j+c-l,r) (x-j,i) hr' hi ?_).mp
    · exact hv.2.trans_eq he.symm
    · simp only [Finset.mem_Icc] at hc hl
      dsimp
      apply abs_le.mpr
      omega

lemma transfer_top (hn : regular n) (hn' : regular n') (h : sameRecord n n' T)
    (k : ℕ) (x : ℤ) :
    chain n 0 k x (Ioc 0 T) → chain n' 0 k x (Ioc 0 T) := by
  refine transfer hn hn' h k x _ _ (fun _ h => h.2) ?_
  intro j _ i hi _
  rw [h.1] at hi
  exact ⟨(arrival_spec hn' hi).1.1,arrival_horizon _ _ _ _⟩

/-- The component test depends only on multiplicities in the slices
(ih,(i+1)h], with h = sliceWidth T even for nonintegral T. -/
lemma lists_same (hn : regular n) (hn' : regular n') (h : sameRecord n n' T) (m : ℕ) :
    goodLists n T m ↔ goodLists n' T m := by
  have hc (k : ℕ) (x : ℤ) : chain n 0 k x (Ioc 0 T) ↔ chain n' 0 k x (Ioc 0 T) :=
    ⟨transfer_top hn hn' h k x,transfer_top hn' hn h.symm k x⟩
  unfold goodLists
  refine and_congr ?_ ?_
  · simp only [hc]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  simp only [component,h.2.1 i hi]

private def steps (r : ℤ → ℤ → Prop) (a : ℤ) : ℕ → ℤ → Prop
  | 0, x => x = a
  | k+1, x => ∃ y, steps r a k y ∧ r y x

private lemma reach (r : ℤ → ℤ → Prop) (a x : ℤ) :
    Relation.ReflTransGen r a x ↔ ∃ k, steps r a k x := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0,rfl⟩
    | tail _ e h =>
      obtain ⟨k,hk⟩ := h
      exact ⟨k+1,_,hk,e⟩
  · rintro ⟨k,h⟩
    induction k generalizing x with
    | zero => rw [steps] at h; subst x; exact .refl
    | succ k ih =>
      rw [steps] at h
      obtain ⟨y,hy,he⟩ := h
      exact .tail (ih y hy) he

omit [IsProbabilityMeasure P] in
private lemma reach_meas (r : Ω → ℤ → ℤ → Prop) (hr : ∀ a b, MeasurableSet {ω | r ω a b})
    (a x : ℤ) : MeasurableSet {ω | Relation.ReflTransGen (r ω) a x} := by
  simp only [reach]
  apply test_exists
  intro k
  induction k generalizing x with
  | zero => simp only [steps]; exact test_const _
  | succ k ih =>
    simp only [steps]
    apply test_exists
    intro y
    exact (ih y).inter (hr y x)

omit [IsProbabilityMeasure P] in
lemma component_test (hn : Measurable N) (T : Time) (i : ℕ) (a : ℤ) (F : Finset ℤ) :
    MeasurableSet {ω | (F : Set ℤ) = component (N ω) T i a} := by
  have hm (x : ℤ) : Measurable (fun ω => multiplicity (N ω) T i x) :=
    hn.eval.eval.sub hn.eval.eval
  have hp (x : ℤ) : MeasurableSet {ω | 0 < multiplicity (N ω) T i x} :=
    measurableSet_lt measurable_const (hm x)
  have he (x : ℤ) : MeasurableSet {ω | x ∈ component (N ω) T i a} :=
    reach_meas (fun ω u v => 0 < multiplicity (N ω) T i u ∧
        0 < multiplicity (N ω) T i v ∧ |u-v| ≤ 20)
      (fun u v => (hp u).inter ((hp v).inter (test_const _))) a x
  simp only [Set.ext_iff,iff_iff_implies_and_implies]
  apply test_forall
  intro x
  exact (test_imp (test_const _) (he x)).inter (test_imp (he x) (test_const _))

lemma lists_meas (h : Clocks P N) (T : Time) (m : ℕ) :
    NullMeasurableSet {ω | goodLists (N ω) T m} P := by
  let k := ⌊100 * (T : ℝ)⌋₊ + 1
  have hm : NullMeasurableSet {ω | ∀ y : ℤ, 0 ≤ y → (y : ℝ) ≤ T →
      ¬ chain (N ω) 0 k y (Ioc 0 T)} P := by
    rw [ofPred_forall]
    apply NullMeasurableSet.iInter
    intro y
    by_cases hy : 0 ≤ y ∧ (y : ℝ) ≤ T
    · simp only [hy.1,hy.2,true_implies]
      exact ((depth_and_good h).1 0 T bot_le y k (Nat.succ_pos _)).1.compl
    · have e : {ω | 0 ≤ y → (y : ℝ) ≤ T → ¬ chain (N ω) 0 k y (Ioc 0 T)} = univ :=
        eq_univ_of_forall fun _ h₁ h₂ => (hy ⟨h₁,h₂⟩).elim
      rw [e]
      exact MeasurableSet.univ.nullMeasurableSet
  simp only [goodLists,Set.ofPred_and]
  refine hm.inter (MeasurableSet.nullMeasurableSet ?_)
  apply test_forall
  intro i
  apply test_imp (test_const _)
  apply test_forall
  intro a
  have hf (x : ℤ) : Measurable (fun ω => multiplicity (N ω) T i x) :=
    h.1.eval.eval.sub h.1.eval.eval
  apply test_imp (measurableSet_lt measurable_const (hf a))
  apply test_exists
  intro F
  exact (component_test h.1 T i a F).inter (test_imp (test_const _)
    (measurableSet_le (Finset.measurable_fun_sum _ (fun x _ => hf x)) measurable_const))

end TetrominoDeposition.LineVariance.SelectedSpacing
