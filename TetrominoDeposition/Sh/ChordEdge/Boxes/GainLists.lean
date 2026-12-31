/-
Le Chen. P:sh-chord B1. List estimates for positive rewards and the excess above a cut. Book,
Chapter 20.
-/
module

public import TetrominoDeposition.Sh.ChordEdge.Boxes.Lists
public import TetrominoDeposition.Sh.ChordEdge.Boxes.Rewards

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.ChordEdge.Boxes

open Graphical Cell

open Link.MarkReplace
open Edge (row rev maxSum listOf signedBall listConst)

variable {μ : Measure Mark} {Q : Measure Film} [IsProbabilityMeasure Q]
  {f : Film} {r T v M D C L c p σ ρ b ε η : ℝ} {k : ℕ} {t : Time} {x y z q : ℤ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {N : Ω → Counts} {B : Ω → Marks} {g : Ω → Film}

variable [IsProbabilityMeasure P] [IsProbabilityMeasure μ]

lemma excess_mono (hM : 0 < M) (v r : ℝ) (i : ℤ) : Monotone (excess v M r i) := by
  intro x y hxy
  unfold excess
  gcongr

omit [IsProbabilityMeasure μ] in
lemma gains (hc : Inputs μ Q frames labels) (hg : MeasurePreserving g P Q)
    (he : ∀ᵐ ω ∂P, tape (g ω) = (N ω,B ω)) (hs : Sizes μ P N B v)
    (hr : 1 ≤ r) (hT : r ≤ T) (D : ℝ) (hk : 1 ≤ k) :
    let M := scale μ P N B v T r
    AtLeast P (31/32) fun ω => ∀ x q, Chain (N ω) (B ω) (chordTime μ r) k x q →
      travel r k x ≤ D * k → (∑ j ∈ Finset.range k, max (gain v M r q j) 0) ≤ cost D * k := by
  let M := scale μ P N B v T r
  have hM : 0 < M := zero_lt_one.trans_le (scale_one hr)
  have hn := (field_norm (F:=excess v M r) hc hg he hs hr hT le_rfl le_rfl
    (fun _ _ => le_rfl) 0).2
  have ha := list_control hc hg he hr D hk (excess_mono hM v r)
    (φ:=fun u => max u 0) (fun _ _ h => max_le_max h le_rfl) (fun _ => le_max_right _ _)
    (by fun_prop) (by norm_num : 2 ≤ (40:ℕ)) (by norm_num : (0:ℝ) < 1)
    (t:=chordTime μ r) (fun _ hu => unit_tail hn hu)
  refine ha.weaken le_rfl ?_
  intro ω h x q hx hd
  simpa only [gain,excess,max_self,max_assoc,mul_one] using h x q hx hd

omit [IsProbabilityMeasure μ] in
theorem gain_excess (hc : Inputs μ Q frames labels) (hg : MeasurePreserving g P Q)
    (he : ∀ᵐ ω ∂P, tape (g ω) = (N ω,B ω)) (hs : Sizes μ P N B v)
    (hr : 1 ≤ r) (hT : r ≤ T) (D : ℝ) (hk : 1 ≤ k) (hL : 0 < L) :
    let M := scale μ P N B v T r
    AtLeast P (31/32) fun ω => ∀ x q, Chain (N ω) (B ω) (chordTime μ r) k x q →
      travel r k x ≤ D * k →
      (∑ j ∈ Finset.range k, max (gain v M r q j - L) 0) ≤ cost D * L⁻¹ * k := by
  let M := scale μ P N B v T r
  have hM : 0 < M := zero_lt_one.trans_le (scale_one hr)
  have hn := (field_norm (F:=excess v M r) hc hg he hs hr hT le_rfl le_rfl
    (fun _ _ => le_rfl) 0).2
  let φ := fun u : ℝ => max (max u 0 - L) 0
  have hm : Monotone φ := fun _ _ h => max_le_max
    (sub_le_sub (max_le_max h le_rfl) le_rfl) le_rfl
  have ha := list_control hc hg he hr D hk (excess_mono hM v r)
    hm (fun _ => le_max_right _ _) (by unfold φ; fun_prop)
    (by norm_num : 2 ≤ (20:ℕ)) (inv_pos.mpr hL)
    (t:=chordTime μ r) (fun _ hu => excess_tail hn hL hu)
  refine ha.weaken le_rfl ?_
  intro ω h x q hx hd
  refine (Finset.sum_le_sum ?_).trans (h x q hx hd)
  intro j _
  exact max_le_max (sub_le_sub ((le_max_left _ _).trans (le_max_left _ _)) le_rfl) le_rfl

end TetrominoDeposition.Sh.ChordEdge.Boxes
