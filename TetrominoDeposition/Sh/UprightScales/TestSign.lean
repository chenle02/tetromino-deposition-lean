/-
Le Chen. I4a, following SQ1 Q4b. The two signed endpoint tests, Chapter 20. Adapted for
the anchor field from this project's Ages modules, QuantilePair, TestDrift and BoxEstimate.
Adapted from Sh/Scales/TestSign.lean for the upright bar (move reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightScales.TestAssociation
public import TetrominoDeposition.Sh.UprightScales.TestBox
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.UprightScales.Path

open Graphical Cell

universe v

namespace Diagram

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω} {r p H l δ K : ℝ}

lemma reflect_zero (X : Diagram Ω) (h : LineInput.{v}) (p l : ℝ) :
    IdentDistrib (X.score 0 p (-l) 0) (X.score 0 p l 0) X.law X.law := by
  have eq := (h.1.2.2.2.2.1 (3/4) (by constructor <;> norm_num) Ω X.law X.N X.clocks).2.2.1
  simpa only [Function.comp_def,reflectField,neg_zero,anchorField] using!
    eq.comp (output_meas 0 (X.slab 0 p) l)

/-- Both signed tails have the same probability. Their product is bounded
by the probability in the third test, by insertion association. -/
lemma upper_sign (h : LineInput.{v}) (ht : X.TestAt (δ^2) 0 r l H)
    (hδ : 0 < δ) (hK : H ≤ 2*K) :
    X.law.real {ω | r*X.speed 0 + K < X.score 0 r l 0 ω} ≤ 3*δ := by
  let t := r*X.speed 0 + K
  have h₁ := X.kernel_assoc h r l (-l) t t
  have he := congrArg ENNReal.toReal
    ((X.reflect_zero h r l).measure_mem_eq (s := Ioi t) measurableSet_Ioi)
  change X.law.real {ω | t < X.score 0 r (-l) 0 ω} =
    X.law.real {ω | t < X.score 0 r l 0 ω} at he
  rw [he] at h₁
  have h₂ : X.law.real {ω | t < X.score 0 r l 0 ω ∧ t < X.score 0 r (-l) 0 ω} ≤ δ^2 := by
    refine (measureReal_mono ?_).trans ht.2.2.2
    rintro ω ⟨h₁',h₂'⟩
    simp only [mem_ofPred_eq,zero_add,zero_sub]
    unfold t at h₁' h₂'
    linarith only [h₁',h₂',hK]
  have h₃ := le_of_sq_le_sq (by simpa only [sq] using h₁.trans h₂ :
    (X.law.real {ω | t < X.score 0 r l 0 ω})^2 ≤ δ^2) hδ.le
  exact h₃.trans (by linarith)

/-- If both signs fail on a prefix, so does the flat run at the same
output. Reflection and the first test leave success probability at least
one third, with no randomization of a selected start. -/
lemma lower_sign (h : LineInput.{v}) (hk : X.KernelInput) (ht : X.TestAt (δ^2) 0 r l H)
    (hp : p ∈ Icc 0 r) (hH : 0 < H) (hK : 6*H ≤ K) :
    X.law.real {ω | X.score 0 p l 0 ω < p*X.speed 0 - K} ≤ 2/3 := by
  let t := p*X.speed 0 - K
  let E := fun w => X.score 0 p w 0 ⁻¹' Iio t
  have he : X.law.real (E (-l)) = X.law.real (E l) := congrArg ENNReal.toReal
    ((X.reflect_zero h p l).measure_mem_eq measurableSet_Iio)
  have hm : NullMeasurableSet (E (-l)) X.law :=
    (X.reflect_zero h p l).aemeasurable_fst.nullMeasurableSet_preimage measurableSet_Iio
  have hi : X.law.real (E l ∩ E (-l)) ≤ 2/12 := by
    refine le_trans ?_ (X.shortfall_tail h ht hH (by norm_num : (0:ℝ) < 12) hp 0 0)
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [hk.1] with ω hω
    rintro ⟨ha,hb⟩
    have hd := score_midpoint hω.1 hω.2 0 p 0 l 0
    rw [zero_add,zero_sub] at hd
    change X.score 0 p l 0 ω < p*X.speed 0 - K at ha
    change X.score 0 p (-l) 0 ω < p*X.speed 0 - K at hb
    change X.score 0 p 0 0 ω < p*X.speed 0 - 12*H/2
    linarith only [ha,hb,hd,hK]
  have hu : X.law.real (E l ∪ E (-l)) ≤ 1 := measureReal_le_one
  have hid := measureReal_union_add_inter₀ (s := E l) hm
  change X.law.real (E l) ≤ 2/3
  linarith only [he,hi,hu,hid]

lemma signs (h : LineInput.{v}) (hk : X.KernelInput) (ht : X.TestAt (δ^2) 0 r l H)
    (hH : 0 < H) (hδ : δ ∈ Ioo (0:ℝ) 1) (w : ℝ) (hw : w = l ∨ w = -l) :
    X.OneSite r w (X.speed 0) (65*(H/δ)) (3*δ) := by
  have law (p a : ℝ) (i : ℤ) :
      IdentDistrib (X.score a p w i) (X.score 0 p l 0) X.law X.law := by
    rcases hw with rfl|rfl
    · exact X.score_law h a p w i
    exact (X.score_law h a p (-l) i).trans (X.reflect_zero h p l)
  have hK : 6*H ≤ 65*(H/δ) := by
    have hd := (le_div_iff₀ hδ.1).mpr (mul_le_of_le_one_right hH.le hδ.2.le)
    linarith only [hd,hH]
  constructor
  · intro a i
    refine le_trans (measureReal_mono ?_) ((congrArg ENNReal.toReal
      ((law r a i).measure_mem_eq (s := Ioi (r*X.speed 0 + 65*(H/δ))) measurableSet_Ioi)).le.trans
      (upper_sign h ht hδ.1 (by linarith only [hK,hH])))
    intro ω hω
    change 65*(H/δ) < X.score a r w i ω - r*X.speed 0 at hω
    change r*X.speed 0 + 65*(H/δ) < X.score a r w i ω
    linarith only [hω]
  intro p hp a i
  refine le_trans (measureReal_mono ?_) ((congrArg ENNReal.toReal
    ((law p a i).measure_mem_eq (s := Iio (p*X.speed 0 - 65*(H/δ))) measurableSet_Iio)).le.trans
    (lower_sign h hk ht hp hH hK))
  intro ω hω
  change X.score a p w i ω - p*X.speed 0 < -(65*(H/δ)) at hω
  change X.score a p w i ω < p*X.speed 0 - 65*(H/δ)
  linarith only [hω]

open Ages.Diagram (crossCost crossSum)

lemma box_estimate (h : LineInput.{v}) (hk : X.KernelInput)
    (ht : X.TestAt (δ^2) 0 r l H) (hr : 0 ≤ r) (hl : l ∈ Ioc 0 1) (hH : 1 ≤ H)
    (hδ : δ ∈ Ioo (0:ℝ) 1) {N : ℕ} (hN : 10 ≤ N) (hs : 65/δ ≤ N)
    (hc : crossCost δ N * Real.exp 7 * (3/2 * crossSum 1) ≤ 1) :
    X.BoxTail 0 r l 0 (N*H) := by
  have hH' := zero_lt_one.trans_le hH
  have hK : 65*(H/δ) ≤ N*H :=
    (show 65*(H/δ) = 65/δ*H by ring).trans_le (mul_le_mul_of_nonneg_right hs hH'.le)
  have hg := grid_pair (ξ := 0) h hk ht hr hl.1 hH' (by omega : 0 < N) hδ.1.le
    (by simpa only [zero_add,mul_zero,add_zero] using signs h hk ht hH' hδ l (.inl rfl))
    (by simpa only [zero_sub,mul_zero,sub_zero] using signs h hk ht hH' hδ (-l) (.inr rfl)) hK
  have hn : 10 ≤ (N:ℝ) := by exact_mod_cast hN
  have hB : 4 ≤ (N:ℝ)*H := by
    linarith only [hn,mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg N : (0:ℝ) ≤ N)]
  refine box_tail h hk hg (by linarith only [hc]) hl.1 hB ?_ ?_ <;>
    rw [abs_le] <;> constructor <;> linarith only [hl.1,hl.2]

end Diagram

end TetrominoDeposition.Sh.UprightScales.Path
