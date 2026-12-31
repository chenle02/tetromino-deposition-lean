/-
Le Chen. In reverse chronological order the new interval precedes the old ones. Book, Chapter
14.
-/
module

public import TetrominoDeposition.Ages.GapBoxExpLaw
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Ages.Diagram.GapSetup

open Graphical Cell

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
  {ν : Measure (Profile ℝ)} {cap t : ℝ} (G : X.GapSetup ν cap)

include G in
lemma box_cut (ht : 0 ≤ t) (n : ℕ) (F : ℕ → Finset ℤ) (hF : ∀ j, (F j).Nonempty)
    {g : ℝ → ℝ} (hg : Measurable g) {m : ℕ} (hm : m < n) :
    let f := fun j ω => g (X.boxMax (((n-1-j:ℕ):ℝ)*t) t (F j) (hF j) ω)
    IndepFun (fun ω => Real.exp (∑ j ∈ Finset.range m, f j ω))
      (fun ω => Real.exp (f m ω)) X.law := by
  intro f
  let a := fun j : ℕ => ((n-1-j:ℕ):ℝ)*t
  have ha (j : ℕ) : 0 ≤ a j := by unfold a; positivity
  have hcut := add_nonneg (ha m) ht
  have hsum (r : ℕ) (hr : r ≤ m) :
      ∃ w : ClockField → ℝ, Measurable w ∧
        (fun ω => ∑ j ∈ Finset.range r, f j ω) =ᵐ[X.law] w ∘ X.future (a m+t) := by
    induction r with
    | zero => exact ⟨fun _ => 0,measurable_const,Eventually.of_forall fun _ => by simp⟩
    | succ j ih =>
      obtain ⟨w,hw,he⟩ := ih (Nat.le_of_succ_le hr)
      have hle : a m + t ≤ a j := by
        unfold a
        rw [← add_one_mul,← Nat.cast_succ]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) ht
      have hs := X.future_sees G.line G.kernel hcut hle t
      obtain ⟨w',hw',he'⟩ := G.box_reader hs (ha j) ht (F j) (hF j)
      refine ⟨fun y => w y + g (w' y),hw.add (hg.comp hw'),?_⟩
      filter_upwards [he,he'] with ω hw₁ hw₂
      rw [Finset.sum_range_succ,hw₁]
      exact congrArg (fun x => w (X.future (a m+t) ω) + g x) hw₂
  obtain ⟨w,hw,he⟩ := hsum m le_rfl
  have hs := X.past_sees G.line (ha m) ht (le_refl (a m+t))
  obtain ⟨w',hw',he'⟩ := G.box_reader hs (ha m) ht (F m) (hF m)
  have hi := (X.clock_cut G.line (a m+t)).2.2.symm.comp hw.exp (hg.comp hw').exp
  refine hi.congr ?_ ?_
  · filter_upwards [he] with ω hω using congrArg Real.exp hω.symm
  · filter_upwards [he'] with ω hω using congrArg (Real.exp ∘ g) hω.symm

end TetrominoDeposition.Ages.Diagram.GapSetup
