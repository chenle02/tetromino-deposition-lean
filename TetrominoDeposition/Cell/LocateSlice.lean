/-
Le Chen. Summing the gains over a deterministic time grid. Book, Chapters 13 and 14. For the
comparison of competing sources, Chapter 13 credits the Hexagon preprint contributed by Scott
Armstrong. -/
module

public import TetrominoDeposition.Cell.EqualSlices

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {n : Counts} {α : unitInterval}
  {d : ℤ} {L : ℕ} [NeZero L] {s t T : Time}
  {r m i : ℕ} {y j : ℤ} {u b : ℝ}

/-- Bins of suffix lengths. Empty bins are allowed. -/
lemma bin_exists {K : ℕ → ℕ} (hz : K 0 = 0) {l : ℕ} (h : l < K m) :
    ∃ i : ℕ, i < m ∧ K i ≤ l ∧ l < K (i+1) := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases g : l < K m
    · obtain ⟨i,hi,hl,hr⟩ := ih g
      exact ⟨i,Nat.lt_succ_of_lt hi,hl,hr⟩
    · exact ⟨m,Nat.lt_succ_self _,le_of_not_gt g,h⟩

lemma bin_unique {K : ℕ → ℕ} (hm : Monotone K) {i j l : ℕ}
    (hi : K i ≤ l) (hi' : l < K (i+1)) (hj : K j ≤ l) (hj' : l < K (j+1)) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · exact (hi'.not_ge ((hm h).trans hj)).elim
  · exact h
  · exact (hj'.not_ge ((hm h).trans hi)).elim

lemma window_focus {E : Type} {U X W A D : List E} {z : E}
    (h : U ++ X ++ W = A ++ z::D)
    (hl : W.length ≤ D.length) (hr : D.length < X.length + W.length) :
    ∃ F G, X = F ++ z::G ∧ A = U ++ F ∧ D = G ++ W := by
  rw [List.append_assoc] at h
  have he : ∃ F, A = U ++ F ∧ X ++ W = F ++ z::D := by
    rcases List.append_eq_append_iff.mp h with ⟨F,hf,hx⟩|⟨F,hf,hx⟩
    · exact ⟨F,hf,hx⟩
    · have hq := congrArg List.length hx
      simp only [List.length_append,List.length_cons] at hq
      have h₀ : F = [] := List.length_eq_zero_iff.mp (by omega)
      subst F
      exact ⟨[],by simpa using hf.symm,by simpa using hx.symm⟩
  obtain ⟨F,hf,hx⟩ := he
  rcases List.append_eq_append_iff.mp hx with ⟨B,hb,hw⟩|⟨B,hb,hw⟩
  · have := congrArg List.length hw
    simp only [List.length_append,List.length_cons] at this
    omega
  · cases B with
    | nil =>
      have := congrArg List.length hw
      simp only [List.nil_append,List.length_cons] at this
      omega
    | cons k G =>
      rw [List.cons_append] at hw
      obtain ⟨rfl,hd⟩ := List.cons.inj hw
      exact ⟨F,G,hb,hf,hd⟩

end Competition

end TetrominoDeposition.Cell
