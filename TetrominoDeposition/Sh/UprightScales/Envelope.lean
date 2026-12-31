/-
Le Chen. T:sh-order, I4a, following SQ1 Q4. The preliminary envelope, Chapter 20. Uses
local boundedness only. Compare Ages/Envelope and EnvelopeBudget. Adapted from
Sh/Scales/Envelope.lean for the upright bar (move reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightScales.Cutoff
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Set
open scoped NNReal

namespace TetrominoDeposition.Sh.UprightScales

open Graphical

variable {g : ℝ → ℝ} {L B h : Time → ℝ} {cap : ℝ} {T t : Time}

def height (L : Time → ℝ) (T : Time) : ℝ :=
  sSup ((fun r : Time => (1 + L r) * ((T : ℝ) / r) ^ (1/8 : ℝ)) '' Icc 1 T)

def slope (g : ℝ → ℝ) (L : Time → ℝ) (cap : ℝ) (T : Time) : ℝ :=
  cutoff g cap T (height L T)

lemma height_lub (hL : BddAbove (L '' Icc 1 T)) (hT : 1 ≤ T) :
    IsLUB ((fun r : Time => (1 + L r) * ((T : ℝ) / r) ^ (1/8 : ℝ)) '' Icc 1 T)
      (height L T) := by
  obtain ⟨K,hK⟩ := hL
  apply isLUB_csSup
  · exact ⟨_, T, ⟨hT, le_rfl⟩, rfl⟩
  refine ⟨(1 + |K|) * (T : ℝ) ^ (1/8 : ℝ), ?_⟩
  rintro _ ⟨r, hr, rfl⟩
  have hl : L r ≤ K := hK (mem_image_of_mem L hr)
  have hr' : 1 ≤ (r : ℝ) := by exact_mod_cast hr.1
  refine mul_le_mul (add_le_add_right (hl.trans (le_abs_self K)) 1) ?_ (by positivity) (by positivity)
  exact Real.rpow_le_rpow (by positivity) (div_le_self T.coe_nonneg hr') (by norm_num)

lemma envelope (hl : ∀ u v, |g u - g v| ≤ |u-v|) (hc : 0 < cap)
    (hn : ∀ r, 0 ≤ L r) (hb : ∀ T, 1 ≤ T → BddAbove (L '' Icc 1 T)) :
    Upright.Scale.Envelope g L (height L) (slope g L cap) cap := by
  intro T hT
  have ht : 0 < (T : ℝ) := zero_lt_one.trans_le (by exact_mod_cast hT)
  have hu := height_lub (hb T hT) hT
  have he := hu.1 (mem_image_of_mem _ (show T ∈ Icc 1 T from ⟨hT, le_rfl⟩))
  simp only [div_self ht.ne', Real.one_rpow, mul_one] at he
  have h1 : 1 ≤ height L T := (le_add_of_nonneg_right (hn T)).trans he
  have hd := zero_lt_one.trans_le h1
  exact ⟨h1, (lt_min hc (div_pos hd ht)).trans_le (cutoff_lower hl hc ht hd),
    hu, greatest hl hc T hd⟩

lemma lower_ratio (he : Upright.Scale.Envelope g L B h cap) (ht : 1 ≤ t) (htT : t ≤ T) :
    ((T : ℝ) / t) ^ (1/8 : ℝ) ≤ B T / B t := by
  have ht' : 0 < (t : ℝ) := zero_lt_one.trans_le (by exact_mod_cast ht)
  have hT' : 0 < (T : ℝ) := ht'.trans_le (by exact_mod_cast htT)
  have hb := zero_lt_one.trans_le (he t ht).1
  have hp : 0 < ((T : ℝ) / t) ^ (1/8 : ℝ) := by positivity
  rw [le_div_iff₀ hb, mul_comm, ← le_div_iff₀ hp]
  apply (he t ht).2.2.1.2
  rintro _ ⟨r, hr, rfl⟩
  rw [le_div_iff₀ hp, mul_assoc, ← Real.mul_rpow (by positivity) (by positivity),
    mul_comm ((t : ℝ) / r), div_mul_div_cancel₀ ht'.ne']
  exact (he T (ht.trans htT)).2.2.1.1 ⟨r, ⟨hr.1, hr.2.trans htT⟩, rfl⟩

end TetrominoDeposition.Sh.UprightScales
