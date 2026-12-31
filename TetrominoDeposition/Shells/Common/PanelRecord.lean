/-
Le Chen. Consecutive slab tests for a prescribed list of bin increments. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Common.PanelUnion

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Common

open Cell (AxisZ)
open Variables (Scales)

variable {μ : Measure AxisZ} [IsProbabilityMeasure μ] {S : Scales}
  {v rate c C u s : ℝ} {z : ℤ}

def RecordBad (Z : ℕ → ℤ → ℤ → AxisZ → ℝ) (K : ℝ) (k : ℕ) (i : ℤ) : Set AxisZ :=
  {X | ∃ b : ℕ → ℤ, b 0 = i ∧
    K*k + (1/8)*∑ j ∈ Finset.range k, stepSize (b j) (b (j+1)) <
    ∑ j ∈ Finset.range k, Z j (b j) (b (j+1)) X}

lemma record_bound (hc : 0 < c) (hC : 0 < C) (A : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {μ : Measure AxisZ} [IsProbabilityMeasure μ] {S : Scales}
      {v rate u s : ℝ} {z : ℤ}, Diameter.ClockLaw μ → 0 < s →
      ∀ (E : Errors μ S v rate c C u s z) (k : ℕ) (i : ℤ),
        μ.real (RecordBad E.Z K k i) ≤ Real.exp (-A*k)*Real.exp (-(k:ℝ)) := by
  have ht : 0 < 4*c := by positivity
  obtain ⟨K,hK,hw⟩ := penalized_union ht hC A
  refine ⟨K,hK,?_⟩
  intro μ _ S v rate u s z hl hs E k i
  let b (d : Fin k → ℤ) (n : ℕ) := i + ∑ j ∈ Finset.range n, if h : j < k then d ⟨j,h⟩ else 0
  let T (d : Fin k → ℤ) (j : Fin k) := E.Z j (b d j) (b d (j.val+1))
  let F (d : Fin k → ℤ) := {X | K*k + (1/8)*∑ j, |(d j:ℝ)| <
    ∑ j : Fin k, T d j X}
  have hi (d) : iIndepFun (T d) μ := consecutive (u := u) hl hs
    (fun _ => E.meas _ _ _) (fun _ => E.loc _ _ _)
  have hp (d) : μ.real (F d) ≤ ∏ j, Diameter.binWeight (4*c) C K (d j) :=
    Diameter.bin_chernoff ht d (hi d) (fun _ => E.moment _ _ _)
  refine (measureReal_mono ?_).trans (hw k F hp)
  rintro X ⟨a,ha,h⟩
  let d (j : Fin k) := a (j.val+1) - a j
  have hb (n : ℕ) (hn : n ≤ k) : b d n = a n := by
    unfold b
    have he := Finset.sum_congr (s₁ := Finset.range n) rfl
      (f := fun j => if h : j < k then d ⟨j,h⟩ else 0)
      (g := fun j => a (j+1)-a j) (fun j hj =>
        dite_eq_left ((Finset.mem_range.mp hj).trans_le hn))
    rw [he,Finset.sum_range_sub,ha,add_sub_cancel]
  have h₀ (j : Fin k) := hb j j.isLt.le
  have h₁ (j : Fin k) := hb (j.val+1) j.isLt
  refine mem_iUnion.mpr ⟨d,?_⟩
  rw [← Fin.sum_univ_eq_sum_range,← Fin.sum_univ_eq_sum_range] at h
  simpa only [F,T,mem_ofPred_eq,h₀,h₁,d,Int.cast_sub,stepSize] using h

end TetrominoDeposition.Shells.Common
