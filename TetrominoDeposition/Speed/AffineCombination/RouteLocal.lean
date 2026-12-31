/-
Le Chen. Unit A3 AffineCombination: deterministic `Route` list and cut lemmas
for assembling strip witnesses from time blocks. Prefix positions are
`tracedSites`; two routes on the same window and initial site with the same
concatenated list have the same endpoint and weight; routes on consecutive
time blocks join and cut at a point of one block.
-/

module

public import TetrominoDeposition.Speed.AffineCombination.StripPieces
public import TetrominoDeposition.Cell.VisitWord

@[expose] public section
noncomputable section

open MeasureTheory Set
open TetrominoDeposition.Graphical TetrominoDeposition.Cell
open TetrominoDeposition.Ages

namespace TetrominoDeposition.Speed
namespace Rays
namespace A3

lemma tracedSites_stable {cs : List ℤ} {y : ℤ} {j : ℕ} (hj : cs.length ≤ j) :
    tracedSites cs y j = tracedSites cs y cs.length := by
  induction cs generalizing y j with
  | nil => simp [tracedSites]
  | cons c l ih =>
    cases j with
    | zero => simp at hj
    | succ k =>
      simp only [tracedSites, List.length_cons] at hj ⊢
      rw [ih (y := y + c) (j := k) (by omega)]

lemma tracedSites_add_const (cs : List ℤ) (y d : ℤ) (j : ℕ) :
    tracedSites cs (y + d) j = tracedSites cs y j + d := by
  induction cs generalizing y j with
  | nil => simp [tracedSites]
  | cons c l ih =>
    cases j with
    | zero => simp [tracedSites]
    | succ k =>
      simp only [tracedSites]
      have h := ih (y := y + c) (j := k)
      have e : y + c + d = (y + d) + c := by ring
      rw [e] at h
      exact h

lemma tracedSites_zero (cs : List ℤ) (y : ℤ) : tracedSites cs y 0 = y := by
  cases cs <;> simp [tracedSites]

lemma tracedSites_of_append (later earlier : List ℤ) (y : ℤ) :
    tracedSites later y later.length =
      tracedSites (later ++ earlier) y later.length := by
  induction later generalizing y with
  | nil =>
    simp only [List.nil_append, List.length_nil, tracedSites_zero]
  | cons c l ih =>
    rw [List.length_cons, List.cons_append]
    simp only [tracedSites]
    exact ih (y := y + c)

lemma route_input_traced {n : Counts} {b : Bits} {s : Time} {w : Set Time}
    {cs : List ℤ} {y x q : ℤ} (h : Route n (marks b) s y w cs x q) :
    x = tracedSites cs y cs.length := by
  induction h with
  | stop no => simp [tracedSites]
  | @step x w u a g c rest y z hu fire hit last read tail ih =>
    have hxa : x = a := by
      have hfit := (fits_launch (cell_fit b) fire hit read).1
      exact sub_eq_zero.mp (Finset.mem_singleton.mp hfit)
    simp only [List.length_cons]
    rw [ih, tracedSites, hxa]

lemma route_prefix_unique {n : Counts} {B : Bits} :
    ∀ {l₁ l₂ e₁ e₂ : List ℤ} {s : Time} {w : Set Time} {y x₁ x₂ q₁ q₂ : ℤ},
    Route n (marks B) s y w l₁ x₁ q₁ →
    Route n (marks B) s y w l₂ x₂ q₂ →
    l₁ ++ e₁ = l₂ ++ e₂ → x₁ = x₂ ∧ q₁ = q₂ := by
  intro l₁ l₂ e₁ e₂ s w y x₁ x₂ q₁ q₂ h₁ h₂ hcat
  induction l₁ generalizing l₂ e₁ e₂ s w y x₁ x₂ q₁ q₂ with
  | nil =>
    cases h₁ with
    | stop no₁ =>
      cases l₂ with
      | nil =>
        cases h₂ with
        | stop no₂ => exact ⟨rfl, rfl⟩
      | cons c₂ r₂ =>
        cases h₂ with
        | @step xw ww u₂ a₂ g₂ cc rest₂ yy zz hu₂ fire₂ hit₂ last₂ read₂ tail₂ =>
          have hfit := (fits_launch (cell_fit B) fire₂ hit₂ read₂).1
          have hy₂ := sub_eq_zero.mp (Finset.mem_singleton.mp hfit)
          have hring2 : ring n y u₂ := by rw [hy₂]; exact fire₂.1
          exfalso
          exact no₁ _ hu₂ (cover_iff.mpr hring2)
  | cons c₁ r₁ ih =>
    cases h₁ with
    | @step xw₁ ww₁ u₁ a₁ g₁ cc₁ rest₁ yy₁ zz₁ hu₁ fire₁ hit₁ last₁ read₁ tail₁ =>
      cases l₂ with
      | nil =>
        cases h₂ with
        | stop no₂ =>
          have hfit := (fits_launch (cell_fit B) fire₁ hit₁ read₁).1
          have hy₁ := sub_eq_zero.mp (Finset.mem_singleton.mp hfit)
          have hring1 : ring n y u₁ := by rw [hy₁]; exact fire₁.1
          exfalso
          exact no₂ _ hu₁ (cover_iff.mpr hring1)
      | cons c₂ r₂ =>
        cases h₂ with
        | @step xw₂ ww₂ u₂ a₂ g₂ cc₂ rest₂ yy₂ zz₂ hu₂ fire₂ hit₂ last₂ read₂ tail₂ =>
          have hfit₁ := (fits_launch (cell_fit B) fire₁ hit₁ read₁).1
          have hfit₂ := (fits_launch (cell_fit B) fire₂ hit₂ read₂).1
          have hy₁ := sub_eq_zero.mp (Finset.mem_singleton.mp hfit₁)
          have hy₂ := sub_eq_zero.mp (Finset.mem_singleton.mp hfit₂)
          have hring1 : ring n y u₁ := by rw [hy₁]; exact fire₁.1
          have hring2 : ring n y u₂ := by rw [hy₂]; exact fire₂.1
          have huv : u₁ = u₂ :=
            le_antisymm (last₂ _ hu₁ (cover_iff.mpr hring1))
              (last₁ _ hu₂ (cover_iff.mpr hring2))
          have hcat' : c₁ :: (r₁ ++ e₁) = c₂ :: (r₂ ++ e₂) := by
            simpa only [List.cons_append] using hcat
          obtain ⟨hc, hre⟩ := List.cons.inj hcat'
          subst c₂
          subst u₂
          subst a₂
          subst a₁
          have hstep := ih tail₁ tail₂ hre
          obtain ⟨hpx, hpq⟩ := hstep
          refine ⟨hpx, ?_⟩
          have hg : g₁ = g₂ := fire₁.2.symm.trans fire₂.2
          rw [← hg, hpq]

end A3
end Rays
end TetrominoDeposition.Speed
