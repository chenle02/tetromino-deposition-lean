/-
Le Chen. Paying for the time grid and all spatial starting bins. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalReturn.Cell
public import TetrominoDeposition.Ring.ConditionalBox.CellTest

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Returns

open Graphical Lift Confined Box

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Cell.Bits} {α : unitInterval} {L : ℕ} [NeZero L]
  {B : ℝ → ℝ} {v K p b w u t₀ a R A c : ℝ} {s t : Time} {j : ℕ}

/-- The time pieces in one bin have identical duration. The probability
bound uses a union over the time pieces, with no independence assumption. -/
lemma bin_risk (hm : MarkedClocks α P N M) (h : ringJoin P N M L B v K p)
    (hst : s ≤ t) (z : ℝ) (hu : 1 ≤ u) (hL : b^2 ≤ (L:ℝ))
    (hd : K*u^p ≤ ((t:ℝ)-s)/2^j) (hw : w = B (((t:ℝ)-s)/2^j))
    (hs : K*w^2*u^p + w^2 ≤ b^2/16) :
    let l := ((t:ℝ)-s)/2^j
    P.real {ω | ¬ binReturns z w b (2^j*(v*l-K*w*u^p)) (sliceWord L (N ω) (M ω) s t)} ≤
      2^j * (K * Real.exp (-u)) := by
  intro l
  let f := grid s t j
  let E := fun i => {ω | ¬ binReturns z w b (v*l-K*w*u^p)
    (sliceWord L (N ω) (M ω) (f i) (f (i+1)))}
  have ht (i : ℕ) (_ : i < 2^j) : P.real (E i) ≤ K * Real.exp (-u) := by
    have he : l = (f (i+1):ℝ) - f i := (cell_duration hst j i).symm
    have hd' : K*u^p ≤ l := hd
    have hw' : w = B l := hw
    unfold E
    rw [hw',he] at hs ⊢
    exact cell_risk h (grid_mono s t j (Nat.le_succ i)) z hu hL (hd'.trans_eq he) hs
  refine le_trans ?_ ((union_range_bound (2^j) _ E ht).trans_eq (by simp))
  apply ENNReal.toReal_mono (measure_ne_top P _)
  apply measure_mono_ae
  filter_upwards [regular_ae hm.1] with ω hn
  intro bad
  by_contra good
  apply bad
  intro x hx
  refine ⟨_,(confined_greatest _ x (by positivity)).1,?_⟩
  apply concatenate hn hst (by positivity)
  intro i hi
  have ok : binReturns z w b (v*l-K*w*u^p)
      (sliceWord L (N ω) (M ω) (f i) (f (i+1))) :=
    of_not_not fun no => good (mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr hi,no⟩)
  exact ok x hx

/-- Simultaneous return lower bounds across a whole starting interval. -/
lemma grid_risk (hm : MarkedClocks α P N M) (h : ringJoin P N M L B v K p)
    (hst : s ≤ t) (z : ℝ) (hK : 1 ≤ K) (hu : 1 ≤ u) (hL : b^2 ≤ (L:ℝ))
    (hd : K*u^p ≤ ((t:ℝ)-s)/2^j) (hw : w = B (((t:ℝ)-s)/2^j))
    (hw' : 0 < w) (hcmp : b^2 ≤ 2^j*w^2) (hs : K*w^2*u^p + w^2 ≤ b^2/16) :
    let l := ((t:ℝ)-s)/2^j
    P.real {ω | ¬ binReturns z b b (2^j*(v*l-K*w*u^p)) (sliceWord L (N ω) (M ω) s t)} ≤
      6*K * (4^j * Real.exp (-u)) := by
  intro l
  let Z := binCentre z 1 (b^2) (w^2)
  let E := fun i => {ω | ¬ binReturns (Z i) w b (2^j*(v*l-K*w*u^p))
    (sliceWord L (N ω) (M ω) s t)}
  refine le_trans (measureReal_mono ?_ (measure_ne_top P _))
    ((union_range_bound (binCount 1 j) _ E (fun i _ =>
      bin_risk hm h hst (Z i) hu hL hd hw hs)).trans ?_)
  · intro ω bad
    by_contra good
    apply bad
    intro x hx
    obtain ⟨i,hi,hx'⟩ := bin_cover le_rfl (sq_pos_of_pos hw') hcmp
      (show |(x:ℝ)-z| ≤ 1*b^2 by simpa using hx)
    have ok : binReturns (Z i) w b (2^j*(v*l-K*w*u^p)) (sliceWord L (N ω) (M ω) s t) :=
      of_not_not fun no => good (mem_iUnion₂.mpr ⟨i,hi,no⟩)
    exact ok x hx'
  · refine (mul_le_mul_of_nonneg_right (binCount_le le_rfl j) (by positivity)).trans_eq ?_
    rw [show (4:ℝ)^j = 2^j * 2^j by rw [← mul_pow]; norm_num]
    ring

end TetrominoDeposition.Ring.Returns
