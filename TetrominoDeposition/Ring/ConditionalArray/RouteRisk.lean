/-
Le Chen. The union over all pieces before choosing any paths. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalArray.Nearby

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Passages

open Graphical Lift Confined Box Returns

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Cell.Bits} {α : unitInterval} {L : ℕ} [NeZero L]
  {B : ℝ → ℝ} {v K p A D r T t₀ a b R F c : ℝ} {s t : Time} {j : ℕ}

lemma route_risk (hm : MarkedClocks α P N M) (h : joinThree P N M L B v K p)
    (hK : 1 ≤ K) (hst : s ≤ t) {u w : ℝ} (hu : 1 ≤ u)
    (hl : K*u^p ≤ ((t:ℝ)-s)/2^j) (hw : w = B (((t:ℝ)-s)/2^j))
    (hw' : 0 < w) (hc : (L:ℝ) ≤ 2^(j+1)*w^2) (hi : 2*(K*w^2*u^p) < (L:ℝ))
    (hd : 2*(L:ℝ)/2^j + 1 ≤ 2*w^2) :
    let H := v*(((t:ℝ)-s)/2^j)-K*w*u^p
    P.real {ω | ¬ across (sliceWord L (N ω) (M ω) s t) (2^j*H)} ≤
      12*K * (4^j * Real.exp (-u)) := by
  intro H
  let f := grid s t j
  let E := fun i => {ω | ¬ nearby (sliceWord L (N ω) (M ω) (f i) (f (i+1))) (w^2) H}
  let Z := (binCount 1 (j+1) : ℝ) * (K*Real.exp (-u))
  have ht (i : ℕ) (_ : i < 2^j) : P.real (E i) ≤ Z := by
    have he : ((t:ℝ)-s)/2^j = (f (i+1):ℝ) - f i := (cell_duration hst j i).symm
    unfold E H
    rw [he]
    exact nearby_risk h (grid_mono s t j (Nat.le_succ i)) hu (hl.trans_eq he)
      (hw.trans (congrArg B he)) hw' hc hi
  refine le_trans ?_ ((union_range_bound (2^j) Z E ht).trans ?_)
  · apply ENNReal.toReal_mono (measure_ne_top P _)
    apply measure_mono_ae
    filter_upwards [regular_ae hm.1] with ω hn
    intro bad
    by_contra good
    exact bad (route_pack hn hst hd fun i hi' =>
      of_not_not fun no => good (mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr hi',no⟩))
  · unfold Z
    rw [Nat.cast_pow,Nat.cast_ofNat]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (binCount_le le_rfl (j+1)) (by positivity)) (by positivity)).trans_eq ?_
    rw [pow_succ,show (4:ℝ)^j = 2^j*2^j by rw [← mul_pow]; norm_num]
    ring

end TetrominoDeposition.Ring.Passages
