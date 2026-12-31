/-
Le Chen. A fresh passing test uses only the positive half. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Selected.TraceOrder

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

variable {v : ℝ} {J : Test}

def PositiveHalf (E : Set AxisZ) : Prop :=
  ∀ x y f : RecordZ, GoodHalf x → GoodHalf y → GoodHalf f → ((x,y) ∈ E ↔ (x,f) ∈ E)

lemma zero_quiet (X : AxisZ) (z : Tag) : ¬ Launch X 0 z := by
  intro h
  have ht := h.1
  simp at ht

lemma passing_positive (ha : 0 ≤ a)
    (hE : Reads (fun X => ∃ p, J.passes v a t X p) E) : PositiveHalf E := by
  intro x y f hx hy hf
  have hs : slab a t (x,y) = slab a t (x,f) := by
    have h (s : ℝ) (hl : before a ≤ before s) (z : Tag) :
        Launch (x,y) s z ↔ Launch (x,f) s z := by
      rcases (ha.trans (show a ≤ s from Prod.Lex.monotone_fst _ _ hl)).eq_or_lt with h|h
      · rw [← h]
        exact iff_of_false (zero_quiet _ _) (zero_quiet _ _)
      · simp only [Launch,ite_eq_left h]
    funext p
    exact propext ⟨fun hp => Diameter.splice_persist hp (fun s hl _ _ => h s hl _),
      fun hp => Diameter.splice_persist hp (fun s hl _ _ => (h s hl _).symm)⟩
  rw [hE.2 _ (hx.axis hy),hE.2 _ (hx.axis hf)]
  simp only [Test.passes,hs]

lemma passing_rises (cut : ∀ X, RegularAxis X → Cutting X) (hj : J.fits a t)
    (hE : Reads (fun X => ∃ p, J.passes v a t X p) E) : Rises E := by
  intro X Y hX hY u z hq he hx
  obtain ⟨p,hp⟩ := (hE.2 X hX).mp hx
  exact (hE.2 Y hY).mpr (passing_insert (cut X hX) (cut Y hY) hq he hj hp)

end TetrominoDeposition.Shells.Selected
