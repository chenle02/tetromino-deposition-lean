/-
Le Chen. The fixed-duration test on one time cell, with a common penalty. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalBox.Cover
public import TetrominoDeposition.Ring.ConditionalBox.Translate
public import TetrominoDeposition.Ring.DyadicBox.Charge

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Box

open Graphical Lift Confined

lemma bound.rate {v b r E : ℝ} {s t : Time} {x y q : ℤ} (hb : 0 < b)
    (hr : b ≤ r) (h : bound v (1/(2*b)) E s t x y q) :
    bound v (1/(2*r)) E s t x y q := by
  have hd : 1/(2*r) ≤ 1/(2*b) :=
    one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hr (by norm_num))
  exact h.trans (sub_le_sub_left (mul_le_mul_of_nonneg_right hd (abs_nonneg _)) _)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Cell.Bits} {v : ℝ} {B : ℝ → ℝ}
  {t₀ a R A c : ℝ} {s t : Time}

omit [IsProbabilityMeasure P] in
lemma union_range_bound (n : ℕ) (Z : ℝ) (F : ℕ → Set Ω)
    (h : ∀ i < n, P.real (F i) ≤ Z) :
    P.real (⋃ i ∈ Finset.range n, F i) ≤ n * Z := by
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using
    (Finset.sum_le_sum (s:=Finset.range n) (g:=fun _ => Z)
      (fun i hi => h i (Finset.mem_range.mp hi)))

/-- At a fixed level j, only the starting site needs to be covered.
The smaller rate 1/(2r) applies on the entire tree. -/
lemma cell_failure (hm : MarkedClocks α P N M) (hp : fullPenalty P N M v B t₀ A c)
    (hst : s ≤ t) (hl : t₀ ≤ (t:ℝ) - s) {r D u : ℝ} (z : ℝ)
    (hd : 1 ≤ D) (hu : 1 ≤ u) {j : ℕ}
    (hb : 0 < B ((t:ℝ) - s)) (hr : B ((t:ℝ) - s) ≤ r)
    (hw : r^2 ≤ 2^j * (B ((t:ℝ) - s))^2) :
    P.real {ω | ¬ paid (N ω) (M ω) {x | |(x:ℝ)-z| ≤ D*r^2} v (1/(2*r)) s t
      (u * B ((t:ℝ) - s))} ≤ (binCount D j : ℝ) * (A * Real.exp (-(c*u))) := by
  let b := B ((t:ℝ)-s)
  let Z := binCentre z D (r^2) (b^2)
  let F := fun i => {ω | ∃ (x y q : ℤ) (cs : List ℤ), |(x : ℝ) - Z i| ≤ b^2 ∧
    Route (N ω) (Cell.marks (M ω)) s x (Ioc s t) cs y q ∧
    ¬ bound v (1/(2*b)) (u*b) s t x y q}
  refine le_trans (measureReal_mono ?_ (measure_ne_top P _)) (union_range_bound (binCount D j) _ F
    (fun i _ => translated_penalty hm hp hst hl (Z i) u hu))
  intro ω bad
  by_contra h
  apply bad
  intro x y q V hV path
  obtain ⟨i,hi,hx⟩ := bin_cover hd (pow_pos hb 2) hw (hV path.mem)
  obtain ⟨cs,route,_⟩ := path
  apply bound.rate hb hr
  exact of_not_not fun fail =>
    h (mem_iUnion₂.mpr ⟨i,hi,x,y,q,cs,hx,route,fail⟩)

end TetrominoDeposition.Ring.Box
