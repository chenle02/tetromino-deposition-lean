/-
Le Chen. The spatial union with a shift in the dyadic test level. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalArray.CoverWord

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Passages

open Graphical Lift Confined Box Returns

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Cell.Bits} {α : unitInterval} {L : ℕ} [NeZero L]
  {B : ℝ → ℝ} {v K p A D r T t₀ a b R F c : ℝ} {s t : Time} {j : ℕ}

omit [NeZero L] in
lemma cover_risk {W : Ω → List (Letter L)} {m w G : ℝ} {J : ℕ}
    (hw : 0 < w) (ha : w ≤ A) (hA : A^2 = (L:ℝ)) (hD : 1 ≤ D)
    (hG : 0 < G) (hr : Real.log 16 ≤ r)
    (h : ∀ j : ℕ, J ≤ j → ∀ z : ℝ,
      P.real {ω | ¬ controlled z w m (D*w*4^j) (W ω)} ≤ G * Real.exp (-(r*j)))
    (hj : J ≤ j) :
    P.real {ω | ¬ whole (W ω) m (D*A*4^j)} ≤ 96*G * Real.exp (-(r*j)) := by
  obtain ⟨i,hlo,hhi,hcount⟩ := cover_scale hw ha
  rw [hA] at hhi
  let Z := binCentre L 1 L (w^2)
  let bad := fun n => {ω | ¬ controlled (Z n) w m (D*w*4^(j+i)) (W ω)}
  have he : D*w*4^(j+i) ≤ D*A*4^j := by
    rw [pow_add,show D*w*(4^j*4^i) = D*(w*4^i)*4^j by ring]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hlo (zero_le_one.trans hD)) (by positivity)
  refine le_trans (measureReal_mono ?_ (measure_ne_top P _))
    ((union_range_bound (binCount 1 (4*(i+1))) _ bad (fun n _ =>
      h (j+i) (hj.trans (Nat.le_add_right _ _)) (Z n))).trans ?_)
  · intro ω no
    by_contra good
    apply no
    exact whole_of_bins hw hhi he fun n hn =>
      of_not_not fun hn' => good (mem_iUnion₂.mpr ⟨n,Finset.mem_range.mpr hn,hn'⟩)
  · refine (mul_le_mul_of_nonneg_right hcount (by positivity)).trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
      (cover_payment hr j i) (by positivity : 0 ≤ 96*G))
    ring

end TetrominoDeposition.Ring.Passages
