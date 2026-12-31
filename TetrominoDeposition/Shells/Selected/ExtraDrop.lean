/-
Le Chen. An insertion in the auxiliary record after exchanging whole strips. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.Selected.Extra

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Selected

open Cell (AxisZ)
open Variables (Scales)
open Diameter (slab)

open Cell (AxisZ Tag RecordZ ClockField storeField stored clocksOf insertAt)
open Graphical (Time Counts)
variable {n : ℕ} {D : Fin n → Finset ℤ} {a t L u : ℝ} {z : Tag}
  {X Y : AxisZ} {x y f : RecordZ} {Z : ClockField} {E B : Set AxisZ}

lemma extra_drop (hd : Decreases a L D B) (ha : 0 ≤ a) (hL : 0 ≤ L)
    (h : SafePair x (storeField Z)) (hf : GoodHalf f)
    (hu : 0 < u) (hx : ∀ w, ¬ HalfJump x u.toNNReal w)
    (hy : ∀ w, ¬ HalfJump (storeField Z) u.toNNReal w)
    (hB : ((swapBand a L D (x,storeField (insertAt z u.toNNReal Z))).1,f) ∈ B) :
    ((swapBand a L D (x,storeField Z)).1,f) ∈ B := by
  classical
  obtain ⟨h₁,hj,_⟩ := safe_swapBand h ha hL D
  obtain ⟨h₂,hj',_⟩ := safe_swapBand (extra_safe h hu hx hy z) ha hL D
  obtain ⟨_,he⟩ := quiet_insert h.2.1 (Real.toNNReal_pos.mpr hu) hy z
  refine hd _ _ (h₁.1.axis hf) (h₂.1.axis hf) u z ?_ ?_ hB
  · intro w
    rw [half_launch hu,hj]
    split
    · exact hy w
    · exact hx w
  · apply axis_extra hu
    intro b w
    rw [hj',hj,he]
    by_cases hc : b = u.toNNReal ∧ w = z
    · obtain ⟨rfl,rfl⟩ := hc
      rw [Real.coe_toNNReal _ hu.le]
      split <;> simp_all only [eq_self,and_self,or_true,true_and,or_false]
    · simp only [hc,or_false,← and_assoc]
      simp only [false_and,or_false]

end TetrominoDeposition.Shells.Selected
