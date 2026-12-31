/-
Le Chen. Independent moving strips for one interval of marked clocks. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.NullCrossings
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval}
  {T t s d l u h : Time} {i j k n : ℕ}
  {c ν a w x y : ℝ} {r v : Time} {o p q z : ℤ} {e : Mark}

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {f g : Film}
  {F G U V : Film → ℝ}
  {b : Bool} {W L : ℕ} {D : Ω → Counts × Marks}

def crosses (c ν : ℝ) (r : Time) := ∃ z : ℤ, c+ν*r = (z:ℝ)

lemma crossing_list (c : ℝ) (h : ν ≠ 0) (l : Time) :
    ∃ K : Finset Time, ∀ r ∈ Ioo 0 l, crosses c ν r → r ∈ K := by
  obtain ⟨n,hn⟩ := exists_nat_gt (|c| + |ν| * (l:ℝ))
  let K := Finset.Icc (-(n:ℤ)) (n:ℤ)
  refine ⟨K.image fun z : ℤ => (((z:ℝ)-c)/ν).toNNReal,?_⟩
  rintro r hr ⟨z,hz⟩
  have hb : |(z:ℝ)| ≤ n := by
    rw [← hz]
    refine (abs_add_le _ _).trans (le_trans ?_ hn.le)
    rw [abs_mul,abs_of_nonneg r.coe_nonneg]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by exact_mod_cast hr.2.le)
      (abs_nonneg _))
  have hk : z ∈ K := by
    rw [abs_le] at hb
    apply Finset.mem_Icc.mpr
    exact_mod_cast hb
  refine Finset.mem_image.mpr ⟨z,hk,?_⟩
  rw [← hz,add_sub_cancel_left,mul_div_cancel_left₀ _ h,Real.toNNReal_coe]

lemma floor_on_gap (h : ∀ r ∈ Ioo t s, ¬ crosses c ν r)
    (hu : u ∈ Ioo t s) (hr : r ∈ Ioo t s) :
    ⌊c+ν*u⌋ ≤ ⌊c+ν*r⌋ := by
  by_contra! hl
  have hm : Continuous (fun b : Time => c+ν*b) := by fun_prop
  obtain ⟨a,ha,he⟩ := isPreconnected_Ioo.intermediate_value hr hu hm.continuousOn
    (show (⌊c+ν*u⌋:ℝ) ∈ Icc (c+ν*r) (c+ν*u) from
      ⟨(Int.floor_lt.mp hl).le,Int.floor_le _⟩)
  exact h a ha ⟨_,he⟩

end Chord

end TetrominoDeposition.Cell
