/-
Le Chen. Reversed starts joining the outputs zero and N on a prescribed suffix. Book, Chapter
14.
-/
module

public import TetrominoDeposition.Ages.TravelTail
public import TetrominoDeposition.Ages.SpreadLaw
public import TetrominoDeposition.Ages.SteerPass
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

variable {u a r k K D w σ t L m A B : ℝ} {i j : ℤ}

def reversal (X : Diagram Ω) (a r u B : ℝ) (N : ℕ) : Set Ω :=
  {ω | ∃ i j : ℤ, j ≤ i ∧ ω ∈ X.success a r u B i 0 ∧ ω ∈ X.success a r u B j N}

lemma reversal_mono (X : Diagram Ω) (a r u : ℝ) (N : ℕ) {B B' : ℝ} (hb : B ≤ B') :
    X.reversal a r u B N ⊆ X.reversal a r u B' N := by
  rintro ω ⟨i,j,hle,⟨p,hp,hp'⟩,q,hq,hq'⟩
  exact ⟨i,j,hle,⟨p,hp,(sub_le_sub le_rfl hb).trans hp'⟩,q,hq,
    (sub_le_sub le_rfl hb).trans hq'⟩

lemma travel_shift (h : LineInput.{v}) (hk : X.KernelInput) (ha : 0 ≤ a) (hr : 0 ≤ r)
    (u σ A B : ℝ) (i : ℤ) :
    X.law.real (X.travel a r u σ A B i)ᶜ = X.law.real (X.travel 0 r u σ A B i)ᶜ := by
  have hm (z : ℝ) (hz : 0 ≤ z) : NullMeasurableSet (X.travel z r u σ A B i) X.law :=
    ((X.past_sees h hz hr le_rfl).travel hk hz hr u σ A B i).nullSet (X.clock_cut h _).1
  rw [probReal_compl_eq_one_sub₀ (hm a ha),probReal_compl_eq_one_sub₀ (hm 0 le_rfl)]
  congr 1
  simpa only [travel,Finset.mem_singleton,exists_eq_left] using
    spread_law hk ha le_rfl hr u {i} (fun x y q =>
      A ≤ σ*((x:ℝ)-y) ∧ r*X.speed u-B ≤ q)

end Diagram

end TetrominoDeposition.Ages
