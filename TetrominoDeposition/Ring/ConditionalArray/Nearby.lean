/-
Le Chen. A common small-step event in one time piece. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalArray.RoutePack

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Passages

open Graphical Lift Confined Box Returns

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Cell.Bits} {α : unitInterval} {L : ℕ} [NeZero L]
  {B : ℝ → ℝ} {v K p A D r T t₀ a b R F c : ℝ} {s t : Time} {j : ℕ}

/-- A single bin of radius w² about the first endpoint places both
endpoints inside the tested interval of radius 3w². -/
lemma nearby_risk (h : joinThree P N M L B v K p)
    (hst : s ≤ t) {u w : ℝ} (hu : 1 ≤ u) (hl : K*u^p ≤ (t:ℝ)-s)
    (hw : w = B ((t:ℝ)-s)) (hw' : 0 < w) (hc : (L:ℝ) ≤ 2^(j+1)*w^2)
    (hi : 2*(K*w^2*u^p) < (L:ℝ)) :
    let H := v*((t:ℝ)-s)-K*w*u^p
    P.real {ω | ¬ nearby (sliceWord L (N ω) (M ω) s t) (w^2) H} ≤
      (binCount 1 (j+1) : ℝ) * (K*Real.exp (-u)) := by
  subst w
  intro H
  let w := B ((t:ℝ)-s)
  let Z := binCentre L 1 L (w^2)
  let I := fun z => {x : ℤ | |(x:ℝ)-z| ≤ 3*w^2}
  let J := fun z => {x : ℤ | |(x:ℝ)-z| ≤ K*w^2*u^p}
  let E := fun i => {ω | ¬ joins (I (Z i)) (J (Z i)) H
    (traceRing (sliceWord L (N ω) (M ω) s t))}
  refine le_trans (measureReal_mono ?_ (measure_ne_top P _))
    (union_range_bound (binCount 1 (j+1)) _ E (fun i _ =>
      h s t hst (Z i) u hu hl (inject_band hi)))
  intro ω bad
  by_contra good
  apply bad
  intro x y hx _ hxy
  obtain ⟨i,hi',hx'⟩ := bin_cover le_rfl (sq_pos_of_pos hw') hc
    (show |(x:ℝ)-L| ≤ 1*(L:ℝ) by simpa using hx)
  have hj : joins (I (Z i)) (J (Z i)) H (traceRing (sliceWord L (N ω) (M ω) s t)) :=
    of_not_not fun hj => good (mem_iUnion₂.mpr ⟨i,hi',hj⟩)
  change |(x:ℝ)-Z i| ≤ w^2 at hx'
  have hi₁ : x ∈ I (Z i) :=
    hx'.trans (le_mul_of_one_le_left (sq_nonneg w) (by norm_num))
  have hi₂ : y ∈ I (Z i) := (abs_sub_le _ (x:ℝ) _).trans
    ((add_le_add hxy hx').trans_eq (by ring))
  obtain ⟨q,V,_,hq,path⟩ := hj x hi₁ y hi₂
  exact ⟨q,V,path,hq⟩

end TetrominoDeposition.Ring.Passages
