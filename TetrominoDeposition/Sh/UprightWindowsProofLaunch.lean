/-
Le Chen. T:sh-order, I12e. The strict takeover test at the two neighbours. Adapted from
Exchange.WindowsPrice. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightWindowsProofNear
public import TetrominoDeposition.Exchange.WindowsPrice

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Classical

namespace TetrominoDeposition.Sh.Upright.Windows

open Shells
open Exchange (System sixOptions)

open Exchange.Windows (entry label own own_near own_add own_le own_label pick_two add_lt_iff)
open Exchange.PriceSample (shiftArr)
open Bar (launchLab launchArr)

variable {a j a' j' : ℤ → WithBot ℝ} {h h' : ℤ → ℝ} {t fl : ℝ} {l : ℤ}

/-- The arrival after the launch at l and the displacement of the entries labelled A. -/
def updated (l : ℤ) (a j : ℤ → WithBot ℝ) : ℤ → WithBot ℝ :=
  shiftArr (launchArr 1 (3/4) l (entry a j)) (launchLab (3/4) l (entry a j) (label a j))

/-- The part of the launched array with label A, or with another label. -/
def part (e : Bool) (l : ℤ) (a j : ℤ → WithBot ℝ) (x : ℤ) : WithBot ℝ :=
  if (launchLab (3/4) l (entry a j) (label a j) x = some true) ↔ e = true
    then launchArr 1 (3/4) l (entry a j) x else ⊥

lemma updated_part (y : ℤ) : updated l a j y = max (part false l a j y) (part true l a j (y+1)) := by
  simp only [updated,shiftArr,part]
  congr 1
  · by_cases k : launchLab (3/4) l (entry a j) (label a j) y = some true <;> simp [k]
  · by_cases k : launchLab (3/4) l (entry a j) (label a j) (y+1) = some true <;> simp [k]

lemma part_site (e : Bool) : part e l a j l = own e (a l) (j l) + ((1:ℝ):WithBot ℝ) := by
  have h1 : ¬ (l = l-1 ∨ l = l+1) := by omega
  rw [← own_label]
  simp only [part,launchLab,launchArr,ite_eq_right h1,ite_true]
  split_ifs <;> simp

lemma part_next (e : Bool) {x : ℤ} (hx : x = l-1 ∨ x = l+1) :
    part e l a j x = if entry a j x < entry a j l + ((3/4:ℝ):WithBot ℝ)
      then own e (a l) (j l) + ((3/4:ℝ):WithBot ℝ) else own e (a x) (j x) := by
  have h1 : x ≠ l := by omega
  rw [← own_label,← own_label]
  simp only [part,launchLab,launchArr,ite_eq_left hx,ite_eq_right h1]
  by_cases k : entry a j x < entry a j l + ((3/4:ℝ):WithBot ℝ)
  · simp only [ite_eq_left k,max_eq_right k.le]
    split_ifs <;> simp
  · simp only [ite_eq_right k,max_eq_left (not_lt.mp k)]

lemma part_far (e : Bool) {x : ℤ} (h1 : x ≠ l) (hx : ¬ (x = l-1 ∨ x = l+1)) :
    part e l a j x = own e (a x) (j x) := by
  rw [← own_label]
  simp only [part,launchLab,launchArr,ite_eq_right hx,ite_eq_right h1]

/-- One part of the launched array, continued from y, above the threshold. -/
lemma part_near (hl : l = 0 ∨ l = 1) (ha : Near t a a' h h') (hj : Near t j j' h h')
    (e : Bool) {x y : ℤ} (hy : y = x ∨ y = x-1) :
    max (part e l a j x + (h y:WithBot ℝ)) (t:WithBot ℝ) =
      max (part e l a' j' x + (h' y:WithBot ℝ)) (t:WithBot ℝ) := by
  by_cases h1 : x = l
  · subst h1
    have hs : Step x y 1 := ⟨x,hy,.inr ⟨x,hl,.inl ⟨rfl,by simp⟩⟩⟩
    have e1 (g : ℤ → ℝ) (r : WithBot ℝ) : r + ((1:ℝ):WithBot ℝ) + (g y:WithBot ℝ) =
        r + ((1+g y:ℝ):WithBot ℝ) := by rw [add_assoc,WithBot.coe_add]
    rw [part_site,part_site,e1,e1,own_add,own_add]
    exact own_near e (ha _ _ _ hs) (hj _ _ _ hs)
  have hs : Step x y 0 := ⟨x,hy,.inl ⟨rfl,rfl⟩⟩
  have a1 := ha _ _ _ hs
  have j1 := hj _ _ _ hs
  simp only [zero_add] at a1 j1
  by_cases hx : x = l-1 ∨ x = l+1
  · have hs2 : Step l y (3/4) := ⟨x,hy,.inr ⟨l,hl,.inr ⟨rfl,hx,rfl⟩⟩⟩
    have a2 := ha _ _ _ hs2
    have j2 := hj _ _ _ hs2
    have m (g : ℤ → ℝ) (a j : ℤ → WithBot ℝ) : part e l a j x + (g y:WithBot ℝ) =
        if max (a x + (g y:WithBot ℝ)) (j x + (g y:WithBot ℝ)) <
          max (a l + ((3/4+g y:ℝ):WithBot ℝ)) (j l + ((3/4+g y:ℝ):WithBot ℝ))
        then own e (a l + ((3/4+g y:ℝ):WithBot ℝ)) (j l + ((3/4+g y:ℝ):WithBot ℝ))
        else own e (a x + (g y:WithBot ℝ)) (j x + (g y:WithBot ℝ)) := by
      rw [part_next e hx,← own_add,← own_add,max_add_add_right,max_add_add_right]
      rw [WithBot.coe_add,← add_assoc,← add_assoc]
      by_cases k : entry a j x < entry a j l + ((3/4:ℝ):WithBot ℝ)
      · rw [ite_eq_left k]; exact (ite_eq_left ((add_lt_iff (g y)).mpr k)).symm
      · rw [ite_eq_right k]; exact (ite_eq_right (mt (add_lt_iff (g y)).mp k)).symm
    have w {p q p' q' t : WithBot ℝ} (hp : max p t = max p' t) (hq : max q t = max q' t) :
        max (max p q) t = max (max p' q') t := by grind
    rw [m h a j,m h' a' j']
    exact pick_two (w a1 j1) (w a2 j2) (own_near e a1 j1) (own_near e a2 j2)
      (own_le ..) (own_le ..) (own_le ..)
  · rw [part_far e h1 hx,part_far e h1 hx,own_add,own_add]
    exact own_near e a1 j1

lemma updated_near (hl : l = 0 ∨ l = 1) (ha : Near t a a' h h') (hj : Near t j j' h h') (y : ℤ) :
    max (updated l a j y + (h y:WithBot ℝ)) (t:WithBot ℝ) =
      max (updated l a' j' y + (h' y:WithBot ℝ)) (t:WithBot ℝ) := by
  have p1 := part_near hl ha hj false (x := y) (y := y) (.inl rfl)
  have p2 := part_near hl ha hj true (x := y+1) (y := y) (.inr (by ring))
  rw [updated_part,updated_part,← max_add_add_right,← max_add_add_right]
  grind

/-- The gain of the launch at l. -/
def gain (l : ℤ) (a j : ℤ → WithBot ℝ) (h : ℤ → ℝ) : ℝ :=
  WithBot.unbotD 0 (sSup (range fun y => updated l a j y + (h y:WithBot ℝ)))

end TetrominoDeposition.Sh.Upright.Windows
