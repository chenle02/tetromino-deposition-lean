/- Le Chen. One probability space for all the tilted walks. -/
module

public import TetrominoDeposition.Goe.GeoWalk.Ratios

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Measure
open TetrominoDeposition.Goe.ExpLayer

namespace TetrominoDeposition.Goe.Geo.Tilt

abbrev Row := ℤ → ℝ

/-- Discrete primitive, valid for positive and negative sites. -/
def walk (d : Row) (i : ℤ) : ℝ :=
  (∑ k ∈ Finset.Ico 0 i, d k) - ∑ k ∈ Finset.Ico i 0, d k

@[simp] lemma walk_zero (d : Row) : walk d 0 = 0 := by simp [walk]

lemma walk_step (d : Row) (i : ℤ) : ExpLayer.diff (walk d) i = d i := by
  unfold ExpLayer.diff walk
  by_cases hi : 0 ≤ i
  · have e : Finset.Ico 0 (i+1) = insert i (Finset.Ico 0 i) := by
      ext j; simp only [Finset.mem_insert, Finset.mem_Ico]; omega
    rw [e, Finset.sum_insert (by simp), Finset.Ico_eq_empty_of_le hi,
      Finset.Ico_eq_empty_of_le (show 0 ≤ i + 1 by omega)]
    simp
  · have e : Finset.Ico i 0 = insert i (Finset.Ico (i+1) 0) := by
      ext j; simp only [Finset.mem_insert, Finset.mem_Ico]; omega
    rw [e, Finset.sum_insert (by simp), Finset.Ico_eq_empty_of_le (show i ≤ 0 by omega),
      Finset.Ico_eq_empty_of_le (show i + 1 ≤ 0 by omega)]
    ring

abbrev Sample := ℕ × ℤ → ℝ

def coordLaw (p : ℝ) (i : ℕ × ℤ) := geoStep (a p i.1) (b p i.1)

instance probCoord (p : ℝ) (i : ℕ × ℤ) : IsProbabilityMeasure (coordLaw p i) :=
  geoStep_prob (edges _ _)

def law (p : ℝ) := infinitePi (coordLaw p)

instance probLaw (p : ℝ) : IsProbabilityMeasure (law p) := by unfold law; infer_instance

def H (n : ℕ) (ω : Sample) := walk (fun i => ω (n,i))

lemma H_meas (n : ℕ) : Measurable (H n) := by unfold H walk; fun_prop

@[simp] lemma H_pin (n : ℕ) (ω : Sample) : H n ω 0 = 0 := walk_zero _

@[simp] lemma H_diff (n : ℕ) (ω : Sample) (i : ℤ) :
    H n ω (i+1) - H n ω i = ω (n,i) := walk_step _ _

lemma H_law (p : ℝ) (n : ℕ) (i : ℤ) :
    HasLaw (fun ω => H n ω (i+1) - H n ω i) (geoStep (a p n) (b p n)) (law p) := by
  simp only [H_diff]
  exact ⟨(measurable_pi_apply (n,i)).aemeasurable, infinitePi_map_eval (coordLaw p) (n,i)⟩

lemma H_indep (p : ℝ) (n : ℕ) :
    iIndepFun (fun i ω => H n ω (i+1) - H n ω i) (law p) := by
  simp only [H_diff]
  have joint := (joint_iff (m := coordLaw p) (P := law p)
    (X := fun i (ω : Sample) => ω i)).mp ⟨measurable_id.aemeasurable, Measure.map_id⟩
  exact joint.2.precomp (g := fun i : ℤ => (n,i)) (by intro i j e; exact (Prod.mk.inj e).2)

lemma H_sub (n : ℕ) (ω : Sample) {i j : ℤ} (h : i ≤ j) :
    H n ω j - H n ω i = ∑ k ∈ Finset.Ico i j, ω (n,k) := by
  induction j, h using Int.leInduction with
  | base => simp
  | succ j hj ih =>
    have u : Finset.Ico i (j+1) = insert j (Finset.Ico i j) := by
      ext k; simp only [Finset.mem_insert, Finset.mem_Ico]; omega
    rw [u, Finset.sum_insert (by simp), ← ih, ← H_diff n ω j]
    ring

end TetrominoDeposition.Goe.Geo.Tilt
