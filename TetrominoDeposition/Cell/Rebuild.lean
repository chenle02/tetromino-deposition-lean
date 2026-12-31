module

public import TetrominoDeposition.Cell.InsertBin

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {p q : Tag} {a b t : Time} {x : ClockField}

lemma outside_initial (h₀ : x q 0 = 0) (h : p ≠ q ∨ t ≤ a) :
    exterior p a b x (q,0,t) = x q t := by
  have he : 0 ≤ t ∧ Ioc 0 t ⊆ (oneBin p a b q)ᶜ := by
    refine ⟨bot_le, ?_⟩
    rcases h with hn|ht
    · simp [oneBin,hn]
    · intro u hu
      simp only [Set.mem_compl_iff, oneBin]
      split
      · exact fun hm => hm.1.not_ge (hu.2.trans ht)
      · simp
  simp only [exterior, region, ite_eq_left he, h₀,Nat.sub_zero]

lemma outside_final (ht : b ≤ t) :
    exterior p a b x (p,b,t) = x p t - x p b := by
  have he : b ≤ t ∧ Ioc b t ⊆ (oneBin p a b p)ᶜ := by
    refine ⟨ht, ?_⟩
    intro u hu
    simp only [Set.mem_compl_iff,oneBin,ite_true]
    exact fun hm => hu.1.not_ge hm.2
  simp only [exterior, region, ite_eq_left he]

/-- Replace the missing bin by the specified number of launches at
the right endpoint. Only observations outside the open bin are used. -/
def rebuild (p : Tag) (a b : Time) (z : ℕ × (Observation → ℕ)) : ClockField :=
  fun q t => if p = q ∧ b ≤ t then z.2 (q,0,a) + z.1 + z.2 (q,b,t) else z.2 (q,0,t)

lemma rebuild_meas (p : Tag) (a b : Time) : Measurable (rebuild p a b) := by
  refine Measurable.of_eval fun q => Measurable.of_eval fun u => ?_
  unfold rebuild
  split <;> fun_prop

lemma rebuild_eq (hab : a ≤ b) (ht : t ∉ Ioo a b)
    (hx : ∀ i, x i 0 = 0 ∧ Monotone (x i)) (k : ℕ) :
    rebuild p a b (binCount p a b x + k,exterior p a b x) q t =
      x q t + if p = q ∧ b ≤ t then k else 0 := by
  unfold rebuild
  split
  · rename_i h
    obtain ⟨rfl,hbt⟩ := h
    dsimp only
    rw [outside_initial (hx p).1 (.inr le_rfl),outside_final hbt]
    have h₁ := (hx p).2 hab
    have h₂ := (hx p).2 hbt
    unfold binCount
    omega
  · rename_i h
    rw [Nat.add_zero]
    apply outside_initial (hx q).1
    by_cases hp : p = q
    · exact .inr (le_of_not_gt fun h₁ => ht ⟨h₁,lt_of_not_ge fun h₂ => h ⟨hp,h₂⟩⟩)
    · exact .inl hp

end TetrominoDeposition.Cell
