/-
Le Chen. T:sh-order, I11c. An exponential bound for all lists of changes of bin. Book, Chapter
20. Adapts Shells.Common.PanelRecord.
-/
module

public import TetrominoDeposition.Sh.UprightAddition.Errors
public import TetrominoDeposition.Shells.Common.PanelRecord

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.A3

open Shells
open Cell (AxisZ)
open Shells.Variables (Scales)
open Shells.Common (Segment)

open Common (stepSize RecordBad penalized_union consecutive)
variable {Ω : Type*} [MeasurableSpace Ω]

lemma record_bound (D : Supply Ω) {c C : ℝ} (hc : 0 < c) (hC : 0 < C) (A : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {rate u s : ℝ} {z : ℤ}, 0 < s →
      ∀ (E : Errors D rate c C u s z) (k : ℕ) (i : ℤ),
        D.μ.real (RecordBad E.Z K k i) ≤ Real.exp (-A*k)*Real.exp (-(k:ℝ)) := by
  have ht : 0 < 4*c := by positivity
  obtain ⟨K,hK,hw⟩ := penalized_union ht hC A
  refine ⟨K,hK,?_⟩
  intro rate u s z hs E k i
  let b (d : Fin k → ℤ) (n : ℕ) := i + ∑ j ∈ Finset.range n, if h : j < k then d ⟨j,h⟩ else 0
  let T (d : Fin k → ℤ) (j : Fin k) := E.Z j (b d j) (b d (j.val+1))
  let F (d : Fin k → ℤ) := {X | K*k + (1/8)*∑ j, |(d j:ℝ)| <
    ∑ j : Fin k, T d j X}
  have hi (d) : iIndepFun (T d) D.μ := consecutive (u := u) D.clocks hs
    (fun _ => E.meas _ _ _) (fun _ => E.loc _ _ _)
  have hp (d) : D.μ.real (F d) ≤ ∏ j, Diameter.binWeight (4*c) C K (d j) :=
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

end TetrominoDeposition.Sh.A3
