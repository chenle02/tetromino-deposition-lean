/-
Le Chen. A partition into positive-duration shell pieces and equal-time cuts. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.Variables.ZeroPass

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables

/-- Charge one leaf at its own length. The extra factor used for
shrinking durations will be supplied separately. -/
def toll (T γ h : ℝ) := (max 1 h / T)^γ

inductive Partition (T γ : ℝ) (o : ZeroOption) : Layer → Layer → ℝ → Prop
| point {a b} (la : IsLayer o a) (lb : IsLayer o b) (le : a ≤ b)
    (ht : time a = time b) : Partition T γ o a b (toll T γ 0)
| piece {a b} (I : Band) (la : IsLayer o a) (lb : IsLayer o b)
    (passive : Passive a b) (lt : time a < time b)
    (first : left I ≤ time a) (last : time b ≤ right I) :
    Partition T γ o a b (toll T γ (time b - time a))
| cut {a b c w u} (l : Partition T γ o a b w) (r : Partition T γ o b c u) :
    Partition T γ o a c (w+u)

variable {T γ h k w u : ℝ} {o : ZeroOption} {a b c : Layer}

lemma Partition.bounds (p : Partition T γ o a b w) :
    IsLayer o a ∧ IsLayer o b ∧ a ≤ b := by
  induction p with
  | point ha hb le _ => exact ⟨ha,hb,le⟩
  | piece _ ha hb _ lt _ _ => exact ⟨ha,hb,(earlier lt).le⟩
  | cut _ _ l r => exact ⟨l.1,r.2.1,l.2.2.trans r.2.2⟩

lemma Partition.nonneg (p : Partition T γ o a b w) (ht : 0 < T) : 0 ≤ w := by
  induction p with
  | point | piece => unfold toll; positivity
  | cut _ _ l r => exact add_nonneg l r

lemma toll_mono (ht : 0 < T) (hg : 0 < γ) (hh : h ≤ k) :
    toll T γ h ≤ toll T γ k := by
  apply Real.rpow_le_rpow (by positivity) _ hg.le
  exact div_le_div_of_nonneg_right (max_le_max le_rfl hh) ht.le

lemma toll_one (ht : 1 ≤ T) (hg : 0 < γ) (hh : h ≤ T) : toll T γ h ≤ 1 := by
  have ht' : 0 < T := by linarith
  apply Real.rpow_le_one (by positivity) _ hg.le
  exact (div_le_one ht').mpr (max_le ht hh)

def outward (s : Bool) (a : Layer) : ℝ := if s then time a else -time a
def Start (s : Bool) (a : Layer) : Prop := if s then after 0 ≤ a else a ≤ before 0
def Radial (s : Bool) (T γ : ℝ) (o : ZeroOption) (a b : Layer) (w : ℝ) : Prop :=
  if s then Partition T γ o a b w else Partition T γ o b a w

variable {s : Bool}

lemma radial_cut (l : Radial s T γ o a c w) (r : Radial s T γ o c b u) :
    Radial s T γ o a b (w+u) := by
  cases s
  · rw [add_comm]; exact Partition.cut r l
  · exact Partition.cut l r

lemma start_nonneg (h : Start s a) : 0 ≤ outward s a := by
  cases s
  · exact neg_nonneg.mpr (time_mono (show a ≤ before 0 from h))
  · exact time_mono (show after 0 ≤ a from h)

lemma radial_piece (ha : IsLayer o a) (hb : IsLayer o b) (hs : Start s a)
    (hab : outward s a < outward s b) (n : ℕ)
    (hi : inner (s,n) ≤ outward s a) (ho : outward s b ≤ radius n) :
    Radial s T γ o a b (toll T γ (outward s b - outward s a)) := by
  rw [← show outer (s,n) = radius n from outer_eq (s,n)] at ho
  cases s
  · simp only [outward, Bool.false_eq_true, ite_false, neg_sub_neg, neg_lt_neg_iff] at hab ⊢
    exact Partition.piece (false,n) hb ha (.inl hs) hab (neg_le.mp ho) (le_neg.mp hi)
  · exact Partition.piece (true,n) ha hb (.inr hs) hab hi ho

end TetrominoDeposition.Shells.Variables
