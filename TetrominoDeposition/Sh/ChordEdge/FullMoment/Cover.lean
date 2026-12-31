/-
Le Chen. P:sh-chord B5. Covering estimates for the translated upper tails and 80th moments.
Adapted from Cell/Edge/MomentPieces and MomentProb. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.ChordEdge.FullMoment.Box

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.ChordEdge.FullMoment

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark}
  {r T v M C L c q b ε η d δ A H u a s : ℝ} {n k m : ℕ} {t : Time}

open Finset
open Edge (nbox ctr)

/-- Each covering interval may be compared to the same reference centre c. -/
lemma cap_tail (hc : Inputs μ P N B) (t : Time) (L : ℝ) (m n : ℕ) (c : ℤ) (a : ℝ) :
    P.real {ω | a ≤ cap t L m 0 (recordOf N B ω)} ≤
      nbox m n * P.real {ω | a ≤ cap t L n c (recordOf N B ω)} := by
  let Z := fun j => cap t L n (ctr m n j) ∘ recordOf N B
  have hsub : {ω | a ≤ cap t L m 0 (recordOf N B ω)} ⊆
      ⋃ j ∈ Finset.range (nbox m n), {ω | a ≤ Z j ω} := by
    intro ω hω
    have h : a ≤ (Finset.range (nbox m n)).sup' (Edge.nbox_ne m n) (fun j => Z j ω) :=
      le_trans hω (cap_cover t L m n (recordOf N B ω))
    obtain ⟨j,hj,he⟩ := Finset.exists_mem_eq_sup' (Edge.nbox_ne m n) (fun j => Z j ω)
    rw [he] at h
    exact Set.mem_iUnion₂.mpr ⟨j,hj,h⟩
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans ?_)
  have e (j : ℕ) : P.real {ω | a ≤ Z j ω} =
      P.real {ω | a ≤ cap t L n c (recordOf N B ω)} :=
    tail_eq ((cap_shift hc t L n (ctr m n j)).trans (cap_shift hc t L n c).symm) a
  rw [sum_congr rfl fun j _ => e j,sum_const,card_range,nsmul_eq_mul]

lemma cap_power (hc : Inputs μ P N B) (h : Bound80 P (X μ N B v r) A) (m : ℕ) :
    Bound80 P (cap (chordTime μ r) (r*v) m 0 ∘ recordOf N B) (nbox m ⌊r⌋₊ * A) := by
  let n := ⌊r⌋₊
  let f := fun j => cap (chordTime μ r) (r*v) n (ctr m n j) ∘ recordOf N B
  let g := cap (chordTime μ r) (r*v) m 0 ∘ recordOf N B
  have hh : ∀ j, Bound80 P (f j) A := fun j =>
    h.law ((cap_shift hc _ _ n (ctr m n j)).trans (cap_X hc v r)).symm
  have hi : ∀ j ∈ Finset.range (nbox m n), Integrable (fun ω => f j ω ^ 80) P :=
    fun j _ => (hh j).1
  have ht := integrable_finsetSum (Finset.range (nbox m n)) hi
  have hpt (ω : Ω) : g ω ^ 80 ≤ ∑ j ∈ Finset.range (nbox m n), f j ω ^ 80 :=
    Edge.pow_sup'_le_sum (Edge.nbox_ne m n) (F := fun j => f j ω)
      (fun _ _ => cap_pos _ _ _ _ _) (cap_pos _ _ _ _ _) (cap_cover _ _ m n _) 80
  have hm : Measurable g := (cap_meas _ _ _ _).comp (record_meas hc)
  have hg : Integrable (fun ω => g ω ^ 80) P := by
    refine ht.mono' (hm.pow_const (80:ℕ)).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (show 0 ≤ g ω ^ 80 by positivity)]
    exact hpt ω
  refine ⟨hg,(integral_mono hg ht hpt).trans ?_⟩
  rw [integral_finsetSum _ hi]
  refine (sum_le_sum (fun j (_ : j ∈ Finset.range (nbox m n)) => (hh j).2)).trans_eq ?_
  rw [sum_const,card_range,nsmul_eq_mul]

lemma cover_count (hr : 1 ≤ r) (h : 0 ≤ a) :
    (nbox ⌊a*r⌋₊ ⌊r⌋₊ : ℝ) ≤ 2*a+1 := by
  have hr' : 0 < r := zero_lt_one.trans_le hr
  refine (Edge.nbox_le' hr (Nat.sub_one_lt_floor r)
    (Nat.floor_le (by positivity : 0 ≤ a*r))).trans_eq ?_
  field_simp

end TetrominoDeposition.Sh.ChordEdge.FullMoment
