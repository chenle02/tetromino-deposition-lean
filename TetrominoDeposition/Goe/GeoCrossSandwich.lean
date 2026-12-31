/-
Le Chen. T5 of the short route: by crossing, an increment of the centred passage in one
endpoint lies between the same increments at two extreme positions of the other endpoint. No
probability.
-/
module

public import TetrominoDeposition.Goe.GeoEstimateTarget

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace TetrominoDeposition.Goe
namespace Geo

variable {w : Weights} {l : ℤ} {L : ℕ}

/-- The increment between two ends, for a start between i₀ and i₁. -/
lemma ends_sandwich (hc : Crossing) {i₀ i i₁ j j' : ℤ} (h₀ : i₀ ≤ i) (h₁ : i ≤ i₁)
    (r₀ : Reach i₀ L j) (r₀' : Reach i₀ L j') (r₁ : Reach i₁ L j) (r₁' : Reach i₁ L j') :
    |centred w i l L j - centred w i l L j'| ≤
      max |centred w i₀ l L j - centred w i₀ l L j'|
        |centred w i₁ l L j - centred w i₁ l L j'| := by
  wlog h : j ≤ j' generalizing j j'
  · have := this r₀' r₀ r₁' r₁ (by omega)
    rwa [abs_sub_comm, abs_sub_comm (centred w i₀ l L j), abs_sub_comm (centred w i₁ l L j)]
  have r : Reach i L j := by unfold Reach at *; omega
  have r' : Reach i L j' := by unfold Reach at *; omega
  have a := hc w i₀ i l j j' L h₀ h r₀ r' r₀' r
  have b := hc w i i₁ l j j' L h₁ h r r₁' r' r₁
  rw [max_comm]
  exact abs_le_max_abs_abs (by linarith) (by linarith)

/-- The increment between two starts, for an end between j₀ and j₁. -/
lemma starts_sandwich (hc : Crossing) {i i' j₀ j j₁ : ℤ} (h₀ : j₀ ≤ j) (h₁ : j ≤ j₁)
    (r₀ : Reach i L j₀) (r₀' : Reach i' L j₀) (r₁ : Reach i L j₁) (r₁' : Reach i' L j₁) :
    |centred w i l L j - centred w i' l L j| ≤
      max |centred w i l L j₀ - centred w i' l L j₀|
        |centred w i l L j₁ - centred w i' l L j₁| := by
  wlog h : i ≤ i' generalizing i i'
  · have := this r₀' r₀ r₁' r₁ (by omega)
    rwa [abs_sub_comm, abs_sub_comm (centred w i l L j₀), abs_sub_comm (centred w i l L j₁)]
  have r : Reach i L j := by unfold Reach at *; omega
  have r' : Reach i' L j := by unfold Reach at *; omega
  have a := hc w i i' l j₀ j L h h₀ r₀ r' r r₀'
  have b := hc w i i' l j j₁ L h h₁ r r₁' r₁ r'
  rw [max_comm]
  exact abs_le_max_abs_abs (by linarith) (by linarith)

end Geo
end TetrominoDeposition.Goe
