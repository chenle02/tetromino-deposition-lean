/-
Le Chen. Half-axes are partitioned separately at the exact zero layers. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Variables.Radial

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables

variable {s : Bool} {T γ : ℝ} {o : ZeroOption} {a b : Layer}

def halfCharge (γ : ℝ) : ℝ := amount γ * 4^γ

lemma halfCharge_ge (hg : 0 < γ) : 1 ≤ halfCharge γ :=
  one_le_mul_of_one_le_of_one_le (by linarith [amount_two hg])
    (Real.one_le_rpow (by norm_num) hg.le)

lemma half_partition (ht : 1 ≤ T) (hg : 0 < γ)
    (ha : IsLayer o a) (hs : Start s a) (hb : IsLayer o b)
    (hab : outward s a < outward s b) (hlen : outward s b - outward s a ≤ T) :
    ∃ w, Radial s T γ o a b w ∧ w ≤ halfCharge γ := by
  obtain ⟨n,h⟩ := pow_unbounded_of_one_lt (outward s b) (show (1:ℝ) < 2 by norm_num)
  obtain ⟨w,hp,hw⟩ := radial_partition ht hg ha hs n hb hab hlen h.le
  have ht' : 0 < T := by linarith
  have hfee := toll_mono ht' hg (min_le_right (radius n) (4*T))
  have he : toll T γ (4*T) = 4^γ := by
    rw [toll,max_eq_right (by linarith),mul_div_cancel_right₀ _ ht'.ne']
  rw [he] at hfee
  exact ⟨w,hp,hw.trans (mul_le_mul_of_nonneg_left hfee (by linarith [amount_two hg]))⟩

lemma passive_partition (ht : 1 ≤ T) (hg : 0 < γ)
    (ha : IsLayer o a) (hb : IsLayer o b) (hab : a ≤ b) (pass : Passive a b)
    (hlen : time b - time a ≤ T) :
    ∃ w, Partition T γ o a b w ∧ w ≤ halfCharge γ := by
  rcases (time_mono hab).eq_or_lt with e|h
  · exact ⟨_,.point ha hb hab e,(toll_one ht hg (by linarith)).trans (halfCharge_ge hg)⟩
  rcases pass with h'|h'
  · apply half_partition (s:=false) ht hg hb h' ha (neg_lt_neg h)
    change -time a - -time b ≤ T
    linarith
  · exact half_partition (s:=true) ht hg ha h' hb h hlen

def totalCharge (γ : ℝ) := 2 * halfCharge γ + 1

/-- The only additional piece, if present, has duration zero. -/
theorem divide (ht : 1 ≤ T) (hg : 0 < γ)
    (ha : IsLayer o a) (hb : IsLayer o b) (hab : a ≤ b)
    (hlen : time b - time a ≤ T) :
    ∃ w, Partition T γ o a b w ∧ w ≤ totalCharge γ := by
  by_cases h : Passive a b
  · obtain ⟨w,hp,hw⟩ := passive_partition ht hg ha hb hab h hlen
    exact ⟨_,hp,by unfold totalCharge; linarith [halfCharge_ge hg]⟩
  obtain ⟨hl,hr⟩ := not_or.mp h
  let x := max a (before 0)
  let y := min b (after 0)
  have hx : IsLayer o x := by
    unfold x
    rcases max_choice a (before 0) with e|e
    · rwa [e]
    · rw [e]; exact before_layer o _
  have hy : IsLayer o y := by
    unfold y
    rcases min_choice b (after 0) with e|e
    · rwa [e]
    · rw [e]; exact after_layer o _
  have hax : a ≤ x := le_max_left _ _
  have hyb : y ≤ b := min_le_left _ _
  have hxy : x ≤ y :=
    max_le (le_min hab (le_of_not_ge hr)) (le_min (le_of_not_ge hl) (before_after 0).le)
  have he : time x = time y := (time_mono hxy).antisymm
    ((time_mono (min_le_right b (after 0))).trans (time_mono (a:=before 0) (le_max_right a (before 0))))
  have l : ∃ w, Partition T γ o a x w ∧ w ≤ halfCharge γ := by
    rcases max_choice a (before 0) with h|h
    · exact ⟨_,.point ha hx hax (congrArg time h.symm),
        (toll_one ht hg (by linarith)).trans (halfCharge_ge hg)⟩
    · exact passive_partition ht hg ha hx hax (.inl h.le)
        (by linarith [time_mono (hxy.trans hyb)])
  have r : ∃ w, Partition T γ o y b w ∧ w ≤ halfCharge γ := by
    rcases min_choice b (after 0) with h|h
    · exact ⟨_,.point hy hb hyb (congrArg time h),
        (toll_one ht hg (by linarith)).trans (halfCharge_ge hg)⟩
    · exact passive_partition ht hg hy hb hyb (.inr h.ge)
        (by linarith [time_mono (hax.trans hxy)])
  obtain ⟨u,hpu,hu⟩ := l
  obtain ⟨w,hpw,hw⟩ := r
  refine ⟨_,.cut hpu (.cut (.point hx hy hxy he) hpw),?_⟩
  unfold totalCharge
  linarith [toll_one ht hg (show (0:ℝ) ≤ T by linarith)]

end TetrominoDeposition.Shells.Variables
