/-
Le Chen. Extending the slope interval and controlling one more tracking step. Book, Chapter
14. Physical units.
-/
module

public import TetrominoDeposition.Cell.ShortBandMinimum

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped Classical

variable {v : ℝ → ℝ} {a l V h X θ b g r e x y z p Z d m : ℝ}

def safeTests (v : ℝ → ℝ) (V b l X h θ r : ℝ) :=
  ∃ y ∈ Icc (-V) V, ∃ U : Finset ℝ,
    U.card ≤ 3 ∧ (∀ u ∈ U, |u| ≤ V+1) ∧
    ∀ p Z : ℝ, lowerTest v θ l h y p Z →
      (∀ u ∈ U, upperTest v θ l h u p Z) →
      bestValue v V l X - h ≤ bestValue v V ((1-θ)*l) (X-Z) + p ∧
      |X-Z| ≤ b*((1-θ)*l) + 12*θ*h/r

lemma shifted_tests (hy : y ∈ Icc (-V) V) (hm : |m| ≤ V-1) :
    let U : Finset ℝ := {m,y-1,y+1}
    U.card ≤ 3 ∧ (∀ u ∈ U, |u| ≤ V+1) := by
  intro U
  constructor
  · have h₁ := Finset.card_insert_le (y-1) ({y+1} : Finset ℝ)
    have h₂ := Finset.card_insert_le m ({y-1,y+1} : Finset ℝ)
    rw [Finset.card_singleton] at h₁
    unfold U
    omega
  intro u hu
  simp only [U,Finset.mem_insert,Finset.mem_singleton] at hu
  rcases hu with rfl|rfl|rfl <;> rw [abs_le] <;> constructor <;>
    linarith [hy.1,hy.2,(abs_le.mp hm).1,(abs_le.mp hm).2]

lemma short_tests (hv : ConvexOn ℝ univ v) (hf : ∀ x y, |v x-v y| ≤ |x-y|)
    (hV : 1 < V) (hb : b ≤ 1) (hb' : 4*θ ≤ b)
    (hl : 0 < l) (hX : |X| ≤ b*l) (hh : 0 < h) (hh' : 2*h ≤ l)
    (hθ : 0 < θ) (hu : θ ≤ 1/13) (hr : 0 < r) (hr' : r ≤ 1)
    (hc : 12*θ*l*r ≤ h) (hm : |m| ≤ V-1) (hmin : objective v l X m = bestValue v V l X)
    (hd : sSup (nearSlopes v V l X h)-sInf (nearSlopes v V l X h) ≤ r) :
    safeTests v V b l X h θ r := by
  let y := shiftTowards m r X
  have hy : |y-m| ≤ r := shift_distance hr _ _
  have hi := shifted_inside hm hy hr'
  have h₀ := shifted_tests hi hm
  refine ⟨y,hi,{m,y-1,y+1},h₀.1,h₀.2,?_⟩
  intro p Z h₁ h₂
  have hz := winner_move hf hl hh' hθ h₁ (h₂ (y-1) (by simp)) (h₂ (y+1) (by simp))
  have ht := signed_move hv (by linarith) hθ hi hmin h₁ (h₂ m (by simp))
  exact ⟨short_minimum hv hV hl hh hθ hu hc hm hmin hd hy hi (move_error hl hθ hX hb hz) h₁,
    shifted_velocity hl hh hr hθ hu hb' hX hz ht⟩

end Chord

end TetrominoDeposition.Cell
