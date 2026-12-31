module

public import TetrominoDeposition.Ordered.FrequencyTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped Classical

namespace TetrominoDeposition.Ordered

variable {Ω O X : Type*} [MeasurableSpace Ω] [MeasurableSpace O] [MeasurableSpace X]
  {m : ℕ} {τ : Measure O} {Q : Measure X} {ε η : ℝ}

/-- The first b columns in each complete row of width 2b. -/
lemma slots {m b : ℕ} (hb : 0 < b) (hm : 10*b ≤ m) :
    let J := m / (2*b)
    0 < J ∧ 7 * 4 * m ≤ 100 * (J*b) ∧ ∃ idx : Fin J → Fin b → Fin m,
      (∀ j k, (idx j k).val = 2*b*j.val + k.val) ∧
      (∀ i j, i < j → ∀ a k, (idx i a).val + b ≤ (idx j k).val) ∧
      Injective (uncurry idx) := by
  let J := m / (2*b)
  have hJ : 0 < J := Nat.div_pos (by omega) (by omega)
  have hu : 2*b*J ≤ m := Nat.mul_div_le _ _
  have hl : m < 2*b*(J+1) := Nat.lt_mul_div_succ _ (by omega)
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_assoc, Nat.mul_comm b J] at hl
  have hr (j : Fin J) (k : Fin b) : 2*b*j.val + k.val < m := by
    have hv := Nat.mul_le_mul_left (2*b) j.isLt
    rw [Nat.mul_succ] at hv
    omega
  let idx := fun (j : Fin J) (k : Fin b) => (⟨_, hr j k⟩ : Fin m)
  have hs (i j : Fin J) (hij : i < j) (a k : Fin b) :
      (idx i a).val + b ≤ (idx j k).val := by
    have ht := Nat.mul_le_mul_left (2*b) (show i.val + 1 ≤ j.val from hij)
    rw [Nat.mul_succ] at ht
    dsimp [idx]
    omega
  refine ⟨hJ, ?_, idx, fun j k => rfl, hs, ?_⟩
  · change 7 * 4 * m ≤ 100 * (J*b)
    omega
  · rintro ⟨i,a⟩ ⟨j,k⟩ h
    change idx i a = idx j k at h
    have hi : i = j := by
      rcases lt_trichotomy i j with h' | h' | h'
      · have := hs i j h' a k
        omega
      · exact h'
      · have := hs j i h' k a
        omega
    subst j
    have := congrArg Fin.val h
    dsimp only [idx] at this
    have : a = k := by omega
    exact Prod.ext rfl this

end TetrominoDeposition.Ordered
