/-
Le Chen. The cost of excluding failures of control. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Diameter.Supply

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Diameter

open Cell (AxisZ)
open Variables (Scales)

universe u

namespace Frame

variable {Ω : Type u} [MeasurableSpace Ω] (D : Data Ω)
  {F : Frame} {f : Price} {floor : Option ℝ} {i : ℕ × ℤ} {j : ℤ}
  {E V Y : Set AxisZ} {p d t₀ : ℝ} {N : ℕ}

/-- Only the ordinary control and the panel estimate enter the bad event. -/
def bad (D : Data Ω) (F : Frame) (f : Price) : Set Ω :=
  {ω | ¬ F.controlled f (D.read ω)} ∪ {ω | ¬ F.usable (D.read ω)}

lemma bad_le (hr : Rare D F) {δ : ℝ}
    (hc : D.law.real {ω | ∃ q, Contender (slab F.a F.T (D.read ω)) f (F.S.B F.s) q ∧
        ¬ RangeCost F.S F.v F.s F.L q} ≤ δ) :
    D.law.real (bad D F f) ≤ δ + (F.boxes.card:ℝ) * Real.exp (-(F.m:ℝ)) := by
  refine (measureReal_union_le _ _).trans (add_le_add (le_trans ?_ hc) hr)
  apply measureReal_mono _ (measure_ne_top _ _)
  intro ω h
  change ¬ F.controlled f (D.read ω) at h
  obtain ⟨q,hq⟩ := not_forall.mp h
  exact ⟨q,not_imp.mp hq⟩

lemma good {ω : Ω} (h : ω ∉ bad D F f) :
    F.controlled f (D.read ω) ∧ F.usable (D.read ω) :=
  ⟨of_not_not (fun hn => h (.inl hn)),of_not_not (fun hn => h (.inr hn))⟩

end Frame

end TetrominoDeposition.Shells.Diameter
