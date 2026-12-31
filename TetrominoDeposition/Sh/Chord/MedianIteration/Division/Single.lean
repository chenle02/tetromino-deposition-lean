/-
Le Chen. P:sh-chord A4c. Charge only the exceptional films for the omitted rows. Book,
Chapters 14 and 20. Adapted from Cell/StripDivisionOmitted and StripDivisionSingle.
-/
module

public import TetrominoDeposition.Sh.Chord.MedianIteration.Division.Read
public import TetrominoDeposition.Sh.Chord.MedianIteration.Replacement
public import TetrominoDeposition.Cell.StripDivisionPairing

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Link

open Graphical Cell
open Cell.Chord (SlideList endsBy kickAt rampTail recordScore shifts pairing retainedRows)

namespace Marked

variable {μ : Measure Mark}

open Cell.StripDivision (omitted pairing_bound)

lemma change_bound [IsProbabilityMeasure μ] {ρ : Measure Film} [IsProbabilityMeasure ρ]
    {T s l : Time} {b : Bool} {m z q m₀ r u ν B R π D S C₀ A S₁ w₁ w₀ : ℝ}
    {j n W K : ℕ} {v : ℝ → ℝ} {p : SlideList}
    (hc : Inputs μ ρ frames flags) (ht : (j:Time)*s = T) (hs : (n:Time)*l = s)
    (i : Fin j) (k : Fin n) (hW : 0 < W)
    (hw : R^4*w₀ + 4 < (K:ℝ)*W) (hw₀ : 0 ≤ w₀)
    {F : Set Film} (hf : MeasurableSet F)
    (hr : ∀ f ∉ F, markControl (frames f) (flags f) v m₀ r u ν C₀ A R S₁ w₁ w₀ T l (j*n)) :
    let a := (i.val:Time)*s + (k.val:Time)*l
    endsBy p l →
    (∃ H : Finset Time, ∀ x ∈ Ioc 0 l, x ∉ H →
      kickAt p x = ⌊-ν*((T:ℝ)-a)+ν*x⌋) →
    childChanges ρ μ T a l (m₀+u) b m z q B R π D S →
    let G := rampReader T (m₀+u) b m z q
    let Δ := change (refreshChild a l p) (retainedRows W K) G
    (∫ e, Δ e ^ 2 ∂ρ.prod (ρ.prod ρ)) ≤
      2 * ρ.real F * B^2 + D*R^(-(8000:ℝ))*S^2*π := by
  intro a hp hx hd G Δ
  let d := i.val*n + k.val
  have hi : d < j*n := by
    have hh := Nat.mul_le_mul_right n (show i.val+1 ≤ j from i.isLt)
    rw [Nat.add_mul,one_mul] at hh
    exact (Nat.add_lt_add_left k.isLt _).trans_le hh
  have hj : ((j*n:ℕ):Time)*l = T := by rw [Nat.cast_mul,mul_assoc,hs,ht]
  have ha : (d:Time)*l = a := by
    unfold d a
    rw [Nat.cast_add,Nat.cast_mul,add_mul,mul_assoc,hs]
  have h := markStripReplacement.2.2 μ ρ hc T a l p hp (StripVisits.end_le ht hs i k)
    (m₀+u) b m z q B R π D S hd
  refine (h.2 _ _ W K ν _ hi hj ha hW (by positivity) hw hx F hf ?_).2
  intro f he x y hxy
  obtain ⟨_,_,hpos⟩ := hr f he x y hxy
  have hh := (hpos d hi).2.1
  rw [Nat.cast_add d 1,Nat.cast_one,add_mul,one_mul,ha] at hh
  exact hh

lemma single [IsProbabilityMeasure μ] {ρ : Measure Film} [IsProbabilityMeasure ρ]
    {T s l : Time} {b : Bool} {m z q m₀ r u ν B R π D S C₀ A S₁ w₁ w₀ : ℝ}
    {j n W K : ℕ} {v : ℝ → ℝ} {p : SlideList}
    {C : ℝ} {L : ℕ} {w I U : Film → ℝ} {Z : Catalogue → ℝ}
    (hC : 1 ≤ C) (hd : D ≤ C) (hR : 1 ≤ R) (hπ : 0 ≤ π)
    (hb : 0 ≤ B) (hB : B ≤ 2*S) (hc : Inputs μ ρ frames flags) (ht : (j:Time)*s = T) (hs : (n:Time)*l = s)
    (i : Fin j) (k : Fin n) (hW : 0 < W)
    (hw : R^4*w₀ + 4 < (K:ℝ)*W) (hw₀ : 0 ≤ w₀)
    {F : Set Film} (hf : MeasurableSet F)
    (hm : ρ.real F ≤ R^(-(12000:ℝ))*π)
    (hr : ∀ f ∉ F, markControl (frames f) (flags f) v m₀ r u ν C₀ A R S₁ w₁ w₀ T l (j*n)) :
    let a := (i.val:Time)*s + (k.val:Time)*l
    endsBy p l →
    (∃ H : Finset Time, ∀ x ∈ Ioc 0 l, x ∉ H →
      kickAt p x = ⌊-ν*((T:ℝ)-a)+ν*x⌋) →
    childChanges ρ μ T a l (m₀+u) b m z q B R π D S →
    Measurable w → (∀ f, w f = 0 ∨ w f = 1) → w =ᵐ[ρ] I →
    (∀ f g, w (refreshChild a l p f g) = w f) →
    Measurable Z → (∀ᵐ f ∂ρ, |Z (tape f)| ≤ 2*B) →
    Centered ρ a l p W L Z U →
    (∫ f, Z (tape f) ^ 2 ∂ρ) ≤ C*π*B^2 →
    let G := rampTail b m z q ∘ recordScore T (m₀+u) ∘ tape
    |pairing ρ G (I * U) - ∑ x ∈ shifts K, pairing ρ G (w * filmDiff ρ a l p W L Z x)| ≤
      omitted C R S π := by
  intro a hp hx hch hwm hwb hi hi' hz hZ hu he G
  have h := read hc T (m₀+u) b m z q K hp hW hb hwm hwb hi hi' hz hZ hu
  exact pairing_bound hC hd hR hπ hb hB hm (integral_nonneg fun _ => sq_nonneg _) h he
    (change_bound hc ht hs i k hW hw hw₀ hf hr hp hx hch)

end Marked

end TetrominoDeposition.Sh.Link
