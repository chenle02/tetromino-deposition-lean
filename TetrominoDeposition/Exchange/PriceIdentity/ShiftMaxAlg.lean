/-
Le Chen. Pure WithBot algebra of launchArr, stay-up and shiftArr, and the transpose identities
between a continuation update at a and launchArr on the shifted array.
-/

module
public import TetrominoDeposition.Exchange.PriceIdentity.LaunchArrJump

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Exchange.PriceIdentity

open Graphical Cell PriceTable

lemma wb_add_max_left (a b c : WithBot ℝ) : a + max b c = max (a + b) (a + c) := by
  rw [add_comm a (max b c), wb_max_add]
  congr 1 <;> ac_rfl

lemma launchArr_at (a : ℤ) (F : ℤ → WithBot ℝ) :
    PriceSample.launchArr a F a = F a + 1 := by
  simp [PriceSample.launchArr]

lemma launchArr_left (a : ℤ) (F : ℤ → WithBot ℝ) :
    PriceSample.launchArr a F (a - 1) = max (F (a - 1)) (F a) := by
  have h1 : a - 1 ≠ a := by omega
  have h2 : a - 1 = a - 1 ∨ a - 1 = a + 1 := Or.inl rfl
  simp [PriceSample.launchArr, h1, h2]

lemma launchArr_right (a : ℤ) (F : ℤ → WithBot ℝ) :
    PriceSample.launchArr a F (a + 1) = max (F (a + 1)) (F a) := by
  have h1 : a + 1 ≠ a := by omega
  have h2 : a + 1 = a - 1 ∨ a + 1 = a + 1 := Or.inr rfl
  simp [PriceSample.launchArr, h1, h2]

lemma launchArr_far {a y : ℤ} (h1 : y ≠ a) (h2 : y ≠ a - 1) (h3 : y ≠ a + 1)
    (F : ℤ → WithBot ℝ) : PriceSample.launchArr a F y = F y := by
  simp [PriceSample.launchArr, h1, h2, h3]

lemma launchArr_ne_of_ne {a y : ℤ} (h1 : y ≠ a)
    (h2 : y = a - 1 ∨ y = a + 1) (F : ℤ → WithBot ℝ) :
    PriceSample.launchArr a F y = max (F y) (F a) := by
  simp [PriceSample.launchArr, h1, h2]

lemma launchArr_max (a : ℤ) (F G : ℤ → WithBot ℝ) (y : ℤ) :
    PriceSample.launchArr a (fun z => max (F z) (G z)) y =
      max (PriceSample.launchArr a F y) (PriceSample.launchArr a G y) := by
  simp only [PriceSample.launchArr]
  split_ifs
  · exact wb_max_add _ _ _
  · ac_rfl
  · rfl

lemma launchArr_add_right (a : ℤ) (F : ℤ → WithBot ℝ) (c : WithBot ℝ) (y : ℤ) :
    PriceSample.launchArr a (fun z => F z + c) y =
      PriceSample.launchArr a F y + c := by
  simp only [PriceSample.launchArr]
  split_ifs
  · rw [add_right_comm]
  · exact (wb_max_add _ _ _).symm
  · rfl

lemma le_launchArr_self (a y : ℤ) (P : ℤ → WithBot ℝ) :
    P y ≤ PriceSample.launchArr a P y := by
  by_cases h1 : y = a
  · subst y
    rw [launchArr_at, add_comm]
    exact le_one_add_self _
  · by_cases h2 : y = a - 1
    · subst y
      rw [launchArr_left]
      exact le_max_left _ _
    · by_cases h3 : y = a + 1
      · subst y
        rw [launchArr_right]
        exact le_max_left _ _
      · rw [launchArr_far h1 h2 h3]

/-- Continuation update at an S launch (adds one at site `a` only). -/
def stayUp (a : ℤ) (F : ℤ → WithBot ℝ) (y : ℤ) : WithBot ℝ :=
  if y = a then F a + 1 else F y

/-- Continuation E-update value at the ring site from `H0` neighbours. -/
def eHnew (a : ℤ) (H0 : ℤ → WithBot ℝ) (y : ℤ) : WithBot ℝ :=
  if y = a then max (H0 a + 1) (max (H0 (a - 1)) (H0 (a + 1))) else H0 y

lemma eHnew_at (a : ℤ) (H0 : ℤ → WithBot ℝ) :
    eHnew a H0 a = max (H0 a + 1) (max (H0 (a - 1)) (H0 (a + 1))) := by
  simp [eHnew]

lemma eHnew_ne {a y : ℤ} (hy : y ≠ a) (H0 : ℤ → WithBot ℝ) :
    eHnew a H0 y = H0 y := by
  simp [eHnew, hy]

lemma sSup_stayUp_transpose {P H0 : ℤ → WithBot ℝ} (a : ℤ) :
    sSup (Set.range (fun y => P y + stayUp a H0 y)) =
      sSup (Set.range (fun y => stayUp a P y + H0 y)) := by
  have hfun : (fun y => P y + stayUp a H0 y) = (fun y => stayUp a P y + H0 y) := by
    funext y
    by_cases hy : y = a <;> simp [stayUp, hy] <;> ac_rfl
  rw [hfun]

lemma sSup_eHnew_transpose {P H0 : ℤ → WithBot ℝ} (a : ℤ)
    (hP : BddAbove (Set.range (fun y => P y + eHnew a H0 y)))
    (hL : BddAbove (Set.range (fun y => PriceSample.launchArr a P y + H0 y))) :
    sSup (Set.range (fun y => P y + eHnew a H0 y)) =
      sSup (Set.range (fun y => PriceSample.launchArr a P y + H0 y)) := by
  apply le_antisymm
  · apply csSup_le (Set.range_nonempty _)
    rintro z ⟨y, rfl⟩
    dsimp only
    by_cases hya : y = a
    · subst y
      rw [eHnew_at, wb_add_max_left, wb_add_max_left]
      apply max_le
      · refine le_csSup hL ⟨a, ?_⟩
        simp only [launchArr_at]
        ac_rfl
      · apply max_le
        · refine le_trans ?_ (le_csSup hL ⟨a - 1, rfl⟩)
          simp only [launchArr_left]
          exact add_le_add (le_max_right _ _) le_rfl
        · refine le_trans ?_ (le_csSup hL ⟨a + 1, rfl⟩)
          simp only [launchArr_right]
          exact add_le_add (le_max_right _ _) le_rfl
    · rw [eHnew_ne hya]
      refine le_trans ?_ (le_csSup hL ⟨y, rfl⟩)
      dsimp only
      exact add_le_add (le_launchArr_self a y P) le_rfl
  · apply csSup_le (Set.range_nonempty _)
    rintro z ⟨y, rfl⟩
    dsimp only
    by_cases hy1 : y = a
    · subst y
      have h_inner : PriceSample.launchArr a P a + H0 a ≤ P a + eHnew a H0 a := by
        rw [launchArr_at, eHnew_at]
        have h1 : (P a + 1) + H0 a = P a + (H0 a + 1) := by ac_rfl
        rw [h1]
        exact add_le_add le_rfl (le_max_left _ _)
      exact h_inner.trans (le_csSup hP ⟨a, rfl⟩)
    · by_cases hy2 : y = a - 1
      · rw [launchArr_ne_of_ne hy1 (Or.inl hy2), wb_max_add]
        apply max_le
        · have hi : P y + H0 y ≤ P y + eHnew a H0 y := by
            rw [eHnew_ne hy1]
          exact hi.trans (le_csSup hP ⟨y, rfl⟩)
        · have hi : P a + H0 y ≤ P a + eHnew a H0 a := by
            rw [eHnew_at, hy2]
            exact add_le_add le_rfl (le_trans (le_max_left (H0 (a - 1)) (H0 (a + 1)))
              (le_max_right (H0 a + 1) _))
          exact hi.trans (le_csSup hP ⟨a, rfl⟩)
      · by_cases hy3 : y = a + 1
        · rw [launchArr_ne_of_ne hy1 (Or.inr hy3), wb_max_add]
          apply max_le
          · have hi : P y + H0 y ≤ P y + eHnew a H0 y := by
              rw [eHnew_ne hy1]
            exact hi.trans (le_csSup hP ⟨y, rfl⟩)
          · have hi : P a + H0 y ≤ P a + eHnew a H0 a := by
              rw [eHnew_at, hy3]
              exact add_le_add le_rfl (le_trans (le_max_right (H0 (a - 1)) (H0 (a + 1)))
                (le_max_right (H0 a + 1) _))
            exact hi.trans (le_csSup hP ⟨a, rfl⟩)
        · rw [launchArr_far hy1 hy2 hy3]
          have hi : P y + H0 y ≤ P y + eHnew a H0 y := by
            rw [eHnew_ne hy1]
          exact hi.trans (le_csSup hP ⟨y, rfl⟩)

end TetrominoDeposition.Exchange.PriceIdentity
