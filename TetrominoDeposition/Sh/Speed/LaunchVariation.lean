/-
Le Chen. General jars. Bound a launch by variation over its possible readers.
-/
module

public import TetrominoDeposition.Sh.Speed.LaunchMap

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Speed

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Marks} {μ : Measure Mark} [IsProbabilityMeasure μ]
  {A : Finset ℤ} {F : Profile ℝ → ℝ} {u U θ t : ℝ}

/-- The five bonds joining the six possible readers, from a−1 to a+4. -/
def variation (a : ℤ) (f : Profile ℝ) :=
  ∑ j ∈ Finset.range 5, |f (a-1+j+1) - f (a-1+j)|

lemma variation_ge (a : ℤ) (f : Profile ℝ) : 0 ≤ variation a f :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma variation_bound (f : Profile ℝ) (a i : ℤ) (h : a-1 ≤ i ∧ i ≤ a+4) :
    |f i - f (a-1)| ≤ variation a f := by
  let n := (i - (a-1)).toNat
  have hn : n ≤ 5 := by unfold n; omega
  let d (k : ℕ) := f (a-1+k)
  have hd : f i - f (a-1) = ∑ k ∈ Finset.range n, (d (k+1) - d k) := by
    rw [Finset.sum_range_sub]
    simp only [d, Nat.cast_zero, add_zero, show a-1+(n:ℤ) = i by unfold n; omega]
  rw [hd]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp only [d, Nat.cast_add, Nat.cast_one, ← add_assoc]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn) (fun _ _ _ => abs_nonneg _)

def tilted (u : ℝ) (f : Profile ℝ) (j : ℤ) := f j + u * j

lemma rise_bound (u : ℝ) (p : ℤ × Mark) (f : Profile ℝ) :
    launch u p f ≤ fun i => f i + (4 + 2 * variation p.1 (tilted u f)) := by
  intro i
  have hn := variation_ge p.1 (tilted u f)
  by_cases h : i - p.1 ∈ footprint p.2
  · obtain ⟨c,hc,he⟩ := (launch_max h u f).1
    have hw : (weight p.2 (i-p.1) c : ℝ) ≤ 4 := by
      exact_mod_cast (step_bounds _ _ h).2.2 c hc |>.2.2
    have hi := Finset.mem_Icc.mp (footprint_range _ _ h)
    have hb := reader_bounds hc
    have hx := (abs_le.mp (variation_bound (tilted u f) p.1 (p.1+c) (by omega))).2
    have hy := (abs_le.mp (variation_bound (tilted u f) p.1 i (by omega))).1
    rw [← he]
    unfold tilted at *
    linarith only [hx,hy,hw]
  · rw [launch, ite_eq_right h]
    linarith

lemma gain_range (hf : LocalRead A F) (u : ℝ) (p : ℤ × Mark) (f : Profile ℝ) :
    F (launch u p f) - F f ∈ Icc (0 : ℝ) (4 + 2 * variation p.1 (tilted u f)) := by
  refine ⟨sub_nonneg.mpr (hf.mono (launch_ge u p f)), sub_le_iff_le_add'.mpr ?_⟩
  rw [← hf.add_const]
  exact hf.mono (rise_bound u p f)

lemma zero_variation (u : ℝ) (a : ℤ) : variation a (tilted u 0) = 5 * |u| := by
  have he (i : ℤ) : tilted u 0 (i+1) - tilted u 0 i = u := by
    simp only [tilted,Pi.zero_apply,zero_add,Int.cast_add,Int.cast_one]; ring
  simp [variation,he]

end TetrominoDeposition.Sh.Speed
