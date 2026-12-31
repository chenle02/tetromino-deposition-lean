/-
Le Chen. T:sh-order, I12e. Locality of the two capped summands. Uses the threshold
argument of Exchange.WindowsPrice. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightWindowsProofVacancy

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Classical

namespace TetrominoDeposition.Sh.Upright.Windows

open Shells
open Exchange (System sixOptions)

open Exchange.Windows (entry)

variable {a j a' j' : ℤ → WithBot ℝ} {h h' : ℤ → ℝ} {t fl : ℝ} {l : ℤ}

lemma term_half (b : Bool) {L β : ℝ} (hL : 0 < L) (ht : t < -L)
    (na : Near t a a' h h') (nj : Near t j j' h h')
    (fa : {i | a i ≠ ⊥}.Finite) (fj : {i | j i ≠ ⊥}.Finite)
    (fa' : {i | a' i ≠ ⊥}.Finite) (fj' : {i | j' i ≠ ⊥}.Finite)
    (hc : term b L β a j h ≠ 0) : term b L β a' j' h' = term b L β a j h := by
  have hfl : t ≤ max 0 β - L := by linarith [le_max_left 0 β]
  set fl := max 0 β - L
  set u := (entry a j 0).unbotD 0
  set w := (entry a j 1).unbotD 0
  have cond : j 0 < a 0 ∧ a 1 < j 1 ∧ u + 3/4 ≠ w ∧ w + 3/4 ≠ u := by
    by_contra hh
    exact hc (by simp only [term]; rw [ite_eq_right hh])
  have c1 := cond.1
  have c2 := cond.2.1
  have hu : a 0 = (u:WithBot ℝ) := by
    obtain ⟨v,hv⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_gt c1)
    unfold u
    rw [entry,max_eq_left c1.le,← hv]; rfl
  have hw : j 1 = (w:WithBot ℝ) := by
    obtain ⟨v,hv⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_gt c2)
    unfold w
    rw [entry,max_eq_right c2.le,← hv]; rfl
  set y := site b u w
  have hp : fl < min (u + leftBonus b) (w + rightBonus b) + h y := by
    by_contra! hh
    refine hc ?_
    simp only [term]
    rw [ite_eq_left cond,max_eq_right (by
      linarith [le_max_right (gain (if b then 1 else 0) a j h) fl]),min_eq_right hL.le]
  obtain ⟨s0,s1⟩ := vacancy_steps b u w
  have p0 : t < u + (leftBonus b + h y) := by
    linarith [min_le_left (u + leftBonus b) (w + rightBonus b)]
  have p1 : t < w + (rightBonus b + h y) := by
    linarith [min_le_right (u + leftBonus b) (w + rightBonus b)]
  obtain ⟨u',hu',e0⟩ := near_cut na s0 hu p0
  obtain ⟨w',hw',e1⟩ := near_cut nj s1 hw p1
  have c1' := near_rival na nj s0 hu p0 c1
  have c2' := near_rival nj na s1 hw p1 c2
  have eu' : WithBot.unbotD 0 (entry a' j' 0) = u' := by
    rw [entry,max_eq_left c1'.le,hu']; rfl
  have ew' : WithBot.unbotD 0 (entry a' j' 1) = w' := by
    rw [entry,max_eq_right c2'.le,hw']; rfl
  -- Both discrepancies are read with the same continuation.
  have hd : u' - w' = u - w := by linarith
  have c3' : u' + 3/4 ≠ w' := fun _ => cond.2.2.1 (by linarith)
  have c4' : w' + 3/4 ≠ u' := fun _ => cond.2.2.2 (by linarith)
  have hy : site b u' w' = y := by
    have gt0 : (u' + 3/4 > w') ↔ u + 3/4 > w := by constructor <;> intro <;> linarith
    have gt1 : (w' + 3/4 > u') ↔ w + 3/4 > u := by constructor <;> intro <;> linarith
    simp only [y,site,gt0,gt1]
  have hv : min (u' + leftBonus b) (w' + rightBonus b) + h' y =
      min (u + leftBonus b) (w + rightBonus b) + h y := by
    rw [← min_add_add_right,← min_add_add_right]
    exact congrArg₂ min (by linarith) (by linarith)
  have hg := gain_near (l := if b then 1 else 0) (by cases b <;> simp)
    na nj fa fj fa' fj' (ne_bot_of_gt c1) (ne_bot_of_gt c1') hfl
  simp only [term]
  rw [eu',ew',ite_eq_left ⟨c1',c2',c3',c4'⟩,ite_eq_left cond,hy,hv,← hg]

/-- Each summand reads the option scores above t < −L only. -/
theorem term_near (b : Bool) {L β : ℝ} (hL : 0 < L) (ht : t < -L)
    (na : Near t a a' h h') (nj : Near t j j' h h')
    (fa : {i | a i ≠ ⊥}.Finite) (fj : {i | j i ≠ ⊥}.Finite)
    (fa' : {i | a' i ≠ ⊥}.Finite) (fj' : {i | j' i ≠ ⊥}.Finite) :
    term b L β a' j' h' = term b L β a j h := by
  by_cases k : term b L β a j h = 0
  · by_cases k' : term b L β a' j' h' = 0
    · rw [k,k']
    · exact (term_half b hL ht na.symm nj.symm fa' fj' fa fj k').symm
  · exact term_half b hL ht na nj fa fj fa' fj' k

/-- The capped integrand reads the option scores above t < −L only. -/
theorem core_near {L β : ℝ} (hL : 0 < L) (ht : t < -L)
    (na : Near t a a' h h') (nj : Near t j j' h h')
    (fa : {i | a i ≠ ⊥}.Finite) (fj : {i | j i ≠ ⊥}.Finite)
    (fa' : {i | a' i ≠ ⊥}.Finite) (fj' : {i | j' i ≠ ⊥}.Finite) :
    core L β a' j' h' = core L β a j h := by
  exact congrArg₂ (· + ·) (term_near false hL ht na nj fa fj fa' fj')
    (term_near true hL ht na nj fa fj fa' fj')

end TetrominoDeposition.Sh.Upright.Windows
