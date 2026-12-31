/-
Le Chen. The cost of the exterior change on the child grid. Book, Chapter 14 L:power-median.
-/
module

public import TetrominoDeposition.Cell.StripDivisionChange
public import TetrominoDeposition.Cell.StripDivisionPairing

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace StripDivision

lemma change_bound {α : unitInterval} {ρ : Measure Film} [IsProbabilityMeasure ρ]
    {T s l : Time} {b : Bool} {m z q r u ν B R π D S C₀ A S₁ w₁ w₀ : ℝ}
    {j n W K : ℕ} {v : ℝ → ℝ} {p : SlideList}
    (hc : MarkedClocks α ρ frames flags) (ht : (j:Time)*s = T) (hs : (n:Time)*l = s)
    (i : Fin j) (k : Fin n) (hW : 0 < W)
    (hw : R^4*w₀ < (K:ℝ)*W) (hw₀ : 0 ≤ w₀)
    {F : Set Film} (hf : MeasurableSet F)
    (hr : ∀ f ∉ F, partitionControl (frames f) (marks (flags f)) v r u ν C₀ A R S₁ w₁ w₀ T l (j*n)) :
    let a := (i.val:Time)*s + (k.val:Time)*l
    endsBy p l →
    (∃ H : Finset Time, ∀ x ∈ Ioc 0 l, x ∉ H →
      kickAt p x = ⌊-ν*((T:ℝ)-a)+ν*x⌋) →
    childChanges ρ α T a l u b m z q B R π D S →
    let G := StripReplacement.reader T u b m z q
    let Δ := StripTruncation.change (refreshChild a l p) (retainedRows W K) G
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
  have h := stripReplacement α ρ hc T a l p hp (StripVisits.end_le ht hs i k)
    u b m z q B R π D S hd
  refine (h.2 _ _ W K ν _ hi hj ha hW (by positivity) hw hx F hf ?_).2
  intro f he x y hxy
  obtain ⟨_,_,hpos⟩ := hr f he x y hxy
  have hh := (hpos d hi).2.1
  rw [Nat.cast_add d 1,Nat.cast_one,add_mul,one_mul,ha] at hh
  exact hh

end StripDivision

end TetrominoDeposition.Cell
