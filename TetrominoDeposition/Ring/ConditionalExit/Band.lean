/-
Le Chen. Locating a distant visit in a dyadic band about its centre. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalExit.Cut

import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Escape

open Graphical Lift Confined Box

lemma exitStarts_iff (z W : ℝ) (x : ℤ) :
    x ∈ exitStarts z W ↔ |(x:ℝ) - z| ≤ W := by
  rw [exitStarts,Finset.mem_toList,Finset.mem_Icc,Int.ceil_le,Int.le_floor,abs_le]
  constructor
  · rintro ⟨h,g⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h,g⟩
    exact ⟨by linarith, by linarith⟩

lemma finite_trace {n : Counts} {m : Cell.Bits} {a : Time} {w : Set Time}
    {x y q : ℤ} {V : Set ℤ} (h : traceLine n m a w x y q V) : V.Finite := by
  obtain ⟨cs,_,rfl⟩ := h
  exact (x :: visits x cs).toFinset.finite_toSet.subset (fun _ hx => List.mem_toFinset.mpr hx)

lemma band {V : Set ℤ} {d z W : ℝ} (hd : 0 < d) (hw : 0 < W) (hf : V.Finite)
    (h : ∃ l ∈ V, d*W ≤ |(l:ℝ)-z|) :
    ∃ k : ℕ, V ⊆ {l : ℤ | |(l:ℝ)-z| ≤ (2*(d*2^k)+1)*W} ∧
      ∃ l ∈ V, (d*2^k)*W ≤ |(l:ℝ)-z| := by
  obtain ⟨p,hp,hl⟩ := h
  obtain ⟨l,hm,hmax⟩ := Set.exists_max_image V (fun i : ℤ => |(i:ℝ)-z|) hf ⟨p,hp⟩
  have hpos := mul_pos hd hw
  obtain ⟨k,ha,hb⟩ := exists_nat_pow_near
    ((one_le_div hpos).mpr (hl.trans (hmax p hp))) (show (1:ℝ) < 2 by norm_num)
  have h₁ := (le_div_iff₀ hpos).mp ha
  have h₂ := (div_lt_iff₀ hpos).mp hb
  rw [pow_succ] at h₂
  refine ⟨k,?_,l,hm,by linarith only [h₁]⟩
  intro i hi
  exact (hmax i hi).trans (show |(l:ℝ)-z| ≤ (2*(d*2^k)+1)*W by linarith only [hw,h₂])

end TetrominoDeposition.Ring.Escape
