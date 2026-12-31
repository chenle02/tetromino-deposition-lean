/-
Le Chen. T:goe-flat by the short route, step 3: one continuous function of two real
variables from consistent functions on the squares. The pattern is that of CandidateExtract.
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.ContinuousMap.Compact

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory Set Filter Function
open scoped Topology

namespace TetrominoDeposition.Goe
namespace Geo

/-- The square of radius R. -/
abbrev Square (R : ℝ) := Icc (-R) R × Icc (-R) R

/-- One continuous function on each of the squares of radius 1, 2, 3, ... -/
abbrev Family := ∀ k : ℕ, C(Square ((k : ℝ) + 1), ℝ)

/-- The smaller square in the larger one. -/
def widen {R R' : ℝ} (h : R ≤ R') : C(Square R, Square R') :=
  ⟨Prod.map (inclusion (Icc_subset_Icc (neg_le_neg h) h))
      (inclusion (Icc_subset_Icc (neg_le_neg h) h)),
    (continuous_inclusion _).prodMap (continuous_inclusion _)⟩

lemma radius_le {k l : ℕ} (h : k ≤ l) : (k : ℝ) + 1 ≤ l + 1 := by
  have : (k : ℝ) ≤ l := by exact_mod_cast h
  linarith

def Consistent : Set Family :=
  {e | ∀ (k : ℕ) (z : Square ((k : ℝ) + 1)), e k z = e (k + 1) (widen (radius_le k.le_succ) z)}

lemma Consistent.closed : IsClosed Consistent := by
  have : Consistent = ⋂ (k : ℕ) (z : Square ((k : ℝ) + 1)),
      {e : Family | e k z = e (k + 1) (widen (radius_le k.le_succ) z)} := by
    ext e; simp [Consistent]
  rw [this]
  exact isClosed_iInter fun k => isClosed_iInter fun z => isClosed_eq
    ((continuous_eval_const z).comp (continuous_apply k))
    ((continuous_eval_const _).comp (continuous_apply (k + 1)))

lemma consistent_family_le {e : Family} (he : e ∈ Consistent) {k l : ℕ} (h : k ≤ l)
    (z : Square ((k : ℝ) + 1)) : e k z = e l (widen (radius_le h) z) := by
  induction l, h using Nat.le_induction with
  | base => rfl
  | succ l h ih => rw [ih]; exact he l _

/-- The first square used at a point. -/
def index (x y : ℝ) : ℕ := ⌈max |x| |y|⌉₊

lemma index_left (x y : ℝ) : x ∈ Icc (-((index x y : ℝ) + 1)) ((index x y : ℝ) + 1) := by
  have h : |x| ≤ index x y := (le_max_left _ _).trans (Nat.le_ceil _)
  have := abs_le.1 h
  constructor <;> linarith

lemma index_right (x y : ℝ) : y ∈ Icc (-((index x y : ℝ) + 1)) ((index x y : ℝ) + 1) := by
  have h : |y| ≤ index x y := (le_max_right _ _).trans (Nat.le_ceil _)
  have := abs_le.1 h
  constructor <;> linarith

open Classical in
/-- The common value of a consistent family, and zero for the others. -/
def join (e : Family) (x y : ℝ) : ℝ :=
  if e ∈ Consistent then e (index x y) (⟨x, index_left x y⟩, ⟨y, index_right x y⟩) else 0

lemma join_eq {e : Family} (he : e ∈ Consistent) (k : ℕ) (z : Square ((k : ℝ) + 1)) :
    join e z.1 z.2 = e k z := by
  rw [join, ite_eq_left he]
  rw [consistent_family_le he (le_max_left (index z.1 z.2) k),
    consistent_family_le he (le_max_right (index z.1 z.2) k) z]
  rfl

lemma join_not {e : Family} (he : e ∉ Consistent) (x y : ℝ) : join e x y = 0 := by
  simp [join, he]

lemma join_continuous (e : Family) : Continuous (uncurry (join e)) := by
  by_cases he : e ∈ Consistent
  · refine continuous_iff_continuousAt.2 fun z => ?_
    obtain ⟨k, hk⟩ := exists_nat_ge (max |z.1| |z.2|)
    have h₁ := abs_le.1 ((le_max_left _ _).trans hk)
    have h₂ := abs_le.1 ((le_max_right _ _).trans hk)
    have hn : Icc (-((k : ℝ) + 1)) (k + 1) ×ˢ Icc (-((k : ℝ) + 1)) (k + 1) ∈ 𝓝 z :=
      prod_mem_nhds (Icc_mem_nhds (by linarith) (by linarith))
        (Icc_mem_nhds (by linarith) (by linarith))
    refine ContinuousOn.continuousAt ?_ hn
    rw [continuousOn_iff_continuous_domRestrict]
    have c : Continuous fun w : ↥(Icc (-((k : ℝ) + 1)) (k + 1) ×ˢ Icc (-((k : ℝ) + 1)) (k + 1)) =>
        e k (⟨w.1.1, w.2.1⟩, ⟨w.1.2, w.2.2⟩) := by
      refine (e k).continuous.comp ?_
      exact ((continuous_fst.comp continuous_subtypeVal).subtype_mk _).prodMk
        ((continuous_snd.comp continuous_subtypeVal).subtype_mk _)
    exact c.congr fun w => (join_eq he k (⟨w.1.1, w.2.1⟩, ⟨w.1.2, w.2.2⟩)).symm
  · have : uncurry (join e) = fun _ => 0 := funext fun z => join_not he _ _
    rw [this]; exact continuous_const

lemma join_measurable : Measurable join := by
  classical
  refine Measurable.of_eval fun x => Measurable.of_eval fun y => ?_
  unfold join
  exact Measurable.ite Consistent.closed.measurableSet
    ((ContinuousMap.measurable_eval _).comp (measurable_pi_apply _)) measurable_const

end Geo
end TetrominoDeposition.Goe
