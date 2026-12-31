/- Le Chen. X1a. Specialization of Bar/{Launch,Transpose} to both rewards one. -/
module

public import TetrominoDeposition.Sh.VacancyTarget
public import TetrominoDeposition.Exchange.PriceIdentity.KBot

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped Classical

namespace TetrominoDeposition.Sh.Vacancy
open Graphical Shells Anchor

namespace Pair
attribute [-simp] WithBot.coe_one in
section
open Exchange.PriceSample (shiftArr)
def Vacant (F : Scores) (lab : ℤ → Option Bool) : Prop := ∀ x, lab x = none → F x = ⊥
def launchLab (z : ℤ) (F : Scores) (lab : ℤ → Option Bool) (y : ℤ) : Option Bool :=
  if y = z - 1 ∨ y = z + 1 then
    (if F y < F z + (↑(1 : ℝ) : WithBot ℝ) then lab z else lab y) else lab y
variable {F G H : ℤ → WithBot ℝ} {lab : ℤ → Option Bool} {x y z : ℤ}

/-! ### One launch -/

lemma launch_max :
    launch z (fun x => max (F x) (G x)) =
      fun x => max (launch z F x) (launch z G x) := by
  funext x
  unfold launch
  split_ifs
  · exact max_add_add_right _ _ _ |>.symm
  · rw [← max_add_add_right]; exact max_max_max_comm _ _ _ _
  · rfl

/-- A launch at a vacant site changes nothing. -/
lemma launch_vacant (h : F z = ⊥) : launch z F = F := by
  funext x
  unfold launch
  split_ifs with h1 h2
  · subst h1; rw [h, WithBot.bot_add]
  · rw [h, WithBot.bot_add, max_bot_right]
  · rfl

lemma launch_succ : launch z F (x+1) = launch (z-1) (fun y => F (y+1)) x := by
  unfold launch
  simp only [sub_add_cancel, show (x+1 = z) = (x = z-1) from propext (by omega),
    show (x+1 = z-1 ∨ x+1 = z+1) = (x = z-1-1 ∨ x = z-1+1) from propext (by omega)]

lemma launch_add (c : WithBot ℝ) :
    launch z (fun x => F x + c) = fun x => launch z F x + c := by
  funext x
  unfold launch
  split_ifs
  · exact add_right_comm _ _ _
  · rw [← max_add_add_right, add_right_comm]
  · rfl

/-! ### The two parts -/

/-- The entries that belong to the list. -/
def left (F : ℤ → WithBot ℝ) (lab : ℤ → Option Bool) (x : ℤ) : WithBot ℝ :=
  if lab x = some true then F x else ⊥

/-- The other entries. -/
def right (F : ℤ → WithBot ℝ) (lab : ℤ → Option Bool) (x : ℤ) : WithBot ℝ :=
  if lab x = some true then ⊥ else F x

lemma shiftArr_parts : shiftArr F lab = fun x => max (right F lab x) (left F lab (x+1)) := rfl

/-- Shifting first: the launch acts on both parts. -/
lemma launch_shift :
    launch z (shiftArr F lab) =
      fun x => max (launch z (right F lab) x) (launch (z+1) (left F lab) (x+1)) := by
  rw [shiftArr_parts, launch_max]
  funext x
  rw [launch_succ, add_sub_cancel_right]

lemma left_eq_bot (h : lab x ≠ some true) : left F lab x = ⊥ := ite_eq_right h

lemma right_eq_bot (hV : Vacant F lab) (h : lab x ≠ some false) : right F lab x = ⊥ := by
  unfold right
  split_ifs with h1
  · rfl
  · refine hV x ?_
    rcases h2 : lab x with _ | _ | _
    · rfl
    · exact absurd h2 h
    · exact absurd h2 h1

/-- A launch of the list, at a site `t` that is not of the singleton or loses to the offer. -/
lemma launch_left_at {t : ℤ} (hV : Vacant F lab) (hz : lab z = some true)
    (ht : t = z-1 ∨ t = z+1 → lab t = some false → F t < F z + (↑(1 : ℝ) : WithBot ℝ)) :
    left (launch z F) (launchLab z F lab) t = launch z (left F lab) t := by
  have h0 : left F lab z = F z := ite_eq_left hz
  by_cases h1 : t = z
  · subst h1; simp [left, launch, launchLab, hz]
  by_cases h2 : t = z-1 ∨ t = z+1
  · by_cases h3 : F t < F z + (↑(1 : ℝ) : WithBot ℝ)
    · have h4 : left F lab t ≤ F z + (↑(1 : ℝ) : WithBot ℝ) := by
        unfold left; split_ifs
        · exact h3.le
        · exact bot_le
      simp only [left, launch, launchLab, h1, h2, h3, hz, ite_true, ite_false] at h4 ⊢
      rw [max_eq_right h3.le, max_eq_right h4]
    · have h5 : lab t = some true ∨ F t = ⊥ := by
        rcases h6 : lab t with _ | _ | _
        · exact Or.inr (hV t h6)
        · exact absurd (ht h2 h6) h3
        · exact Or.inl rfl
      simp only [left, launch, launchLab, h1, h2, h3, hz, ite_true, ite_false]
      rcases h5 with h5 | h5
      · simp [h5]
      · have h7 : F z + (↑(1 : ℝ) : WithBot ℝ) = ⊥ := by
          rw [h5, not_lt] at h3; exact le_bot_iff.mp h3
        simp [h5, h7]
  · simp [left, launch, launchLab, h1, h2]

/-- The singleton's part keeps every site where the offer of the list does not win. -/
lemma launch_left_right {t : ℤ} (hV : Vacant F lab) (hz : lab z = some true)
    (ht : t = z-1 ∨ t = z+1 → lab t = some false → ¬ F t < F z + (↑(1 : ℝ) : WithBot ℝ)) :
    right (launch z F) (launchLab z F lab) t = right F lab t := by
  by_cases h1 : t = z
  · subst h1; simp [right, launchLab, hz]
  by_cases h2 : t = z-1 ∨ t = z+1
  · by_cases h3 : F t < F z + (↑(1 : ℝ) : WithBot ℝ)
    · rw [right_eq_bot hV fun h => ht h2 h h3]
      simp [right, launchLab, h2, h3, hz]
    · simp only [right, launch, launchLab, h1, h2, h3, ite_true, ite_false,
        max_eq_left (not_lt.mp h3)]
  · simp [right, launch, launchLab, h1, h2]

/-- A launch of the singleton: its part. -/
lemma launch_right_at {t : ℤ} (hz : lab z = some false)
    (ht : t = z-1 ∨ t = z+1 → lab t = some true → F t < F z + (↑(1 : ℝ) : WithBot ℝ)) :
    right (launch z F) (launchLab z F lab) t = launch z (right F lab) t := by
  have h0 : lab z ≠ some true := by rw [hz]; simp
  by_cases h1 : t = z
  · subst h1; simp [right, launch, launchLab, hz]
  by_cases h2 : t = z-1 ∨ t = z+1
  · by_cases h3 : F t < F z + (↑(1 : ℝ) : WithBot ℝ)
    · have h4 : right F lab t ≤ F z + (↑(1 : ℝ) : WithBot ℝ) := by
        unfold right; split_ifs
        · exact bot_le
        · exact h3.le
      simp only [right, launch, launchLab, h1, h2, h3, h0, ite_true, ite_false] at h4 ⊢
      rw [max_eq_right h3.le, max_eq_right h4]
    · have h5 : lab t ≠ some true := fun h => h3 (ht h2 h)
      simp only [right, launch, launchLab, h1, h2, h3, h0, h5, ite_true, ite_false]
  · simp [right, launch, launchLab, h1, h2]

/-- A launch of the singleton: the part of the list. -/
lemma launch_right_left {t : ℤ} (hz : lab z = some false)
    (ht : t = z-1 ∨ t = z+1 → lab t = some true → ¬ F t < F z + (↑(1 : ℝ) : WithBot ℝ)) :
    left (launch z F) (launchLab z F lab) t = left F lab t := by
  have h0 : lab z ≠ some true := by rw [hz]; simp
  by_cases h1 : t = z
  · subst h1; simp [left, launchLab, hz]
  by_cases h2 : t = z-1 ∨ t = z+1
  · by_cases h3 : F t < F z + (↑(1 : ℝ) : WithBot ℝ)
    · rw [left_eq_bot fun h => ht h2 h h3]
      simp [left, launchLab, h2, h3, hz]
    · simp only [left, launch, launchLab, h1, h2, h3, ite_true, ite_false,
        max_eq_left (not_lt.mp h3)]
  · simp [left, launch, launchLab, h1, h2]

/-! ### Away from the boundary launch and shift commute -/

/-- A launch of the list at `z`, no singleton next to it. One-cell version: `E_pair_out_true`. -/
theorem shift_launch_left (hV : Vacant F lab) (hz : lab z = some true)
    (hl : lab (z-1) ≠ some false) (hr : lab (z+1) ≠ some false) :
    launch (z-1) (shiftArr F lab) =
      shiftArr (launch z F) (launchLab z F lab) := by
  have hn : ∀ t, t = z-1 ∨ t = z+1 → lab t ≠ some false := by rintro t (rfl | rfl) <;> assumption
  rw [launch_shift, shiftArr_parts, sub_add_cancel, launch_vacant (right_eq_bot hV hl)]
  funext x
  rw [launch_left_right hV hz fun h h' => absurd h' (hn _ h),
    launch_left_at hV hz fun h h' => absurd h' (hn _ h)]

/-- A launch of the singleton at `z`, no list entry next to it.
One-cell version: `E_pair_out_false`. -/
theorem shift_launch_right (hz : lab z = some false)
    (hl : lab (z-1) ≠ some true) (hr : lab (z+1) ≠ some true) :
    launch z (shiftArr F lab) =
      shiftArr (launch z F) (launchLab z F lab) := by
  have hn : ∀ t, t = z-1 ∨ t = z+1 → lab t ≠ some true := by rintro t (rfl | rfl) <;> assumption
  rw [launch_shift, shiftArr_parts, launch_vacant (left_eq_bot hr)]
  funext x
  rw [launch_right_at hz fun h h' => absurd h' (hn _ h),
    launch_right_left hz fun h h' => absurd h' (hn _ h)]

/-! ### At the boundary one entry is missing -/

/-- One entry `q` at `c`, nothing elsewhere. -/
def single (c : ℤ) (q : WithBot ℝ) (x : ℤ) : WithBot ℝ := if x = c then q else ⊥

variable {u w : ℝ}

/-- First row of the table: the launch at `z`. -/
theorem boundary_left (hV : Vacant F lab) (hz : lab z = some true) (hz1 : lab (z+1) = some false)
    (hl : lab (z-1) ≠ some false) (hu : F z = u) (hw : F (z+1) = w) :
    launch (z-1) (shiftArr F lab) = fun x =>
      max (shiftArr (launch z F) (launchLab z F lab) x)
        (single (if u + 1 > w then z+1 else z) ((min (u+1) w : ℝ) : WithBot ℝ) x) := by
  have hlt : F (z+1) < F z + (↑(1 : ℝ) : WithBot ℝ) ↔ u + 1 > w := by
    rw [hu, hw, ← WithBot.coe_add, WithBot.coe_lt_coe]
  have hn : ∀ t, t = z-1 ∨ t = z+1 → t ≠ z+1 → lab t ≠ some false := by
    rintro t (rfl | rfl) h
    · exact hl
    · exact absurd rfl h
  rw [launch_shift, shiftArr_parts, sub_add_cancel, launch_vacant (right_eq_bot hV hl)]
  funext x
  beta_reduce
  by_cases h : u + 1 > w
  · -- the offer wins at `z+1`; the old entry `w` is lost there
    rw [ite_eq_left h, min_eq_right h.le,
      launch_left_at (t := x+1) hV hz fun h1 h2 => by
        by_cases h3 : x+1 = z+1
        · rw [h3]; exact hlt.mpr h
        · exact absurd h2 (hn _ h1 h3)]
    by_cases hx : x = z+1
    · subst hx
      have h1 : right F lab (z+1) = w := by simp [right, hz1, hw]
      have h2 : right (launch z F) (launchLab z F lab) (z+1) = ⊥ := by
        simp [right, launchLab, hlt.mpr h, hz]
      rw [h1, h2, single, ite_eq_left rfl, max_bot_left, max_comm]
    · rw [launch_left_right hV hz fun h1 h2 => absurd h2 (hn _ h1 hx), single, ite_eq_right hx,
        max_bot_right]
  · -- the offer loses at `z+1`; after the shift it would have been at `z`
    rw [ite_eq_right h, min_eq_left (not_lt.mp h),
      launch_left_right (t := x) hV hz fun h1 h2 => by
        by_cases h3 : x = z+1
        · rw [h3]; exact fun h4 => h (hlt.mp h4)
        · exact absurd h2 (hn _ h1 h3)]
    by_cases hx : x = z
    · subst hx
      have h1 : launch x (left F lab) (x+1) = ((u+1 : ℝ) : WithBot ℝ) := by
        simp [launch, left, hz, hz1, hu]
      have h2 : left (launch x F) (launchLab x F lab) (x+1) = ⊥ := by
        have h4 := mt hlt.mp h
        simp only [left, launchLab, h4, hz1, or_true, ite_true, ite_false]
        simp
      rw [h1, h2, single, ite_eq_left rfl, max_bot_right]
    · rw [launch_left_at hV hz fun h1 h2 => absurd h2 (hn _ h1 (by omega)), single,
        ite_eq_right hx, max_bot_right]

/-- Second row of the table: the launch at `z + 1`. -/
theorem boundary_right (hz : lab z = some true) (hz1 : lab (z+1) = some false)
    (hr : lab (z+2) ≠ some true) (hu : F z = u) (hw : F (z+1) = w) :
    launch (z+1) (shiftArr F lab) = fun x =>
      max (shiftArr (launch (z+1) F) (launchLab (z+1) F lab) x)
        (single (if w + 1 > u then z-1 else z) ((min u (w+1) : ℝ) : WithBot ℝ) x) := by
  have hlt : F z < F (z+1) + (↑(1 : ℝ) : WithBot ℝ) ↔ w + 1 > u := by
    rw [hu, hw, ← WithBot.coe_add, WithBot.coe_lt_coe]
  have hn : ∀ t, t = z+1-1 ∨ t = z+1+1 → t ≠ z → lab t ≠ some true := by
    rintro t (rfl | rfl) h
    · exact absurd (by ring) h
    · rwa [show z+1+1 = z+2 by ring]
  rw [launch_shift, shiftArr_parts,
    launch_vacant (F := left F lab) (left_eq_bot (by rwa [show z+1+1 = z+2 by ring]))]
  funext x
  beta_reduce
  by_cases h : w + 1 > u
  · -- the offer wins at `z`; the old entry `u` is lost, after the shift at `z-1`
    rw [ite_eq_left h, min_eq_left h.le,
      launch_right_at (t := x) hz1 fun h1 h2 => by
        by_cases h3 : x = z
        · rw [h3]; exact hlt.mpr h
        · exact absurd h2 (hn _ h1 h3)]
    by_cases hx : x = z-1
    · subst hx
      have h1 : left F lab (z-1+1) = u := by simp [left, hz, hu]
      have h2 : left (launch (z+1) F) (launchLab (z+1) F lab) (z-1+1) = ⊥ := by
        simp [left, launchLab, hlt.mpr h, hz1]
      rw [h1, h2, single, ite_eq_left rfl, max_bot_right]
    · rw [launch_right_left hz1 fun h1 h2 => absurd h2 (hn _ h1 (by omega)), single,
        ite_eq_right hx, max_bot_right]
  · -- the offer loses at `z`
    rw [ite_eq_right h, min_eq_right (not_lt.mp h),
      launch_right_left (t := x+1) hz1 fun h1 h2 => by
        by_cases h3 : x+1 = z
        · rw [h3]; exact fun h4 => h (hlt.mp h4)
        · exact absurd h2 (hn _ h1 h3)]
    by_cases hx : x = z
    · subst hx
      have h1 : launch (x+1) (right F lab) x = ((w+1 : ℝ) : WithBot ℝ) := by
        simp [launch, right, hz, hz1, hw]
      have h2 : right (launch (x+1) F) (launchLab (x+1) F lab) x = ⊥ := by
        have h4 := mt hlt.mp h
        simp only [right, launchLab, add_sub_cancel_right, true_or, h4, hz, ite_true, ite_false]
      rw [h1, h2, single, ite_eq_left rfl, max_bot_left, max_comm]
    · rw [launch_right_at hz1 fun h1 h2 => absurd h2 (hn _ h1 hx), single, ite_eq_right hx,
        max_bot_right]

/-! ### Best totals -/

lemma value_single {c : ℤ} {q : WithBot ℝ} (hb : BddAbove (range fun x => F x + H x)) :
    value (fun x => max (F x) (single c q x)) H = max (value F H) (q + H c) := by
  have h1 : ∀ x, max (F x) (single c q x) + H x ≤ max (value F H) (q + H c) := by
    intro x
    rw [← max_add_add_right]
    refine max_le_max (le_csSup hb ⟨x, rfl⟩) ?_
    unfold single
    split_ifs with h
    · rw [h]
    · rw [WithBot.bot_add]; exact bot_le
  have hb' : BddAbove (range fun x => max (F x) (single c q x) + H x) :=
    ⟨_, forall_mem_range.mpr h1⟩
  refine le_antisymm (csSup_le (range_nonempty _) (forall_mem_range.mpr h1)) (max_le ?_ ?_)
  · refine csSup_le (range_nonempty _) (forall_mem_range.mpr fun x => ?_)
    exact (add_le_add_left (le_max_left _ _) _).trans (le_csSup hb' ⟨x, rfl⟩)
  · refine le_trans ?_ (le_csSup hb' ⟨c, rfl⟩)
    exact add_le_add_left (by simp [single]) _

lemma transpose (a : ℤ) (P H : Scores)
    (h1 : BddAbove (range fun y => P y + backward a H y))
    (h2 : BddAbove (range fun y => launch a P y + H y)) :
    value P (backward a H) = value (launch a P) H := by
  have k1 (y : ℤ) : P y + backward a H y ≤ value P (backward a H) :=
    le_csSup h1 ⟨y, rfl⟩
  have k2 (y : ℤ) : launch a P y + H y ≤
      value (launch a P) H := le_csSup h2 ⟨y, rfl⟩
  refine le_antisymm (csSup_le (range_nonempty _) ?_) (csSup_le (range_nonempty _) ?_)
  · rintro _ ⟨y, rfl⟩
    dsimp only
    by_cases hy : y = a
    · subst hy
      have move (z : ℤ) (hz : z = y-1 ∨ z = y+1) : P y + (H z + (↑(1 : ℝ) : WithBot ℝ)) ≤
          value (launch y P) H := by
        refine le_trans ?_ (k2 z)
        have h : launch y P z = max (P z) (P y + (↑(1 : ℝ) : WithBot ℝ)) := by
          unfold launch
          rw [ite_eq_right (by omega), ite_eq_left hz]
        rw [h, add_comm (H z), ← add_assoc]
        exact add_le_add_left (le_max_right _ _) _
      rw [backward, ite_eq_left rfl, ← max_add_add_left, ← max_add_add_left]
      refine max_le ?_ (max_le (move _ (.inl rfl)) (move _ (.inr rfl)))
      have h := k2 y
      rwa [launch, ite_eq_left rfl, add_right_comm, add_assoc] at h
    · rw [backward, ite_eq_right hy]
      refine (add_le_add_left ?_ _).trans (k2 y)
      unfold launch
      rw [ite_eq_right hy]
      split_ifs
      · exact le_max_left _ _
      · exact le_rfl
  · rintro _ ⟨y, rfl⟩
    dsimp only
    have ka := k1 a
    rw [backward, ite_eq_left rfl, ← max_add_add_left, ← max_add_add_left, max_le_iff,
      max_le_iff] at ka
    have stayed (hy : y ≠ a) : P y + H y ≤
        value P (backward a H) := by
      have h := k1 y
      rwa [backward, ite_eq_right hy] at h
    unfold launch
    split_ifs with h3 h4
    · subst h3
      rw [add_right_comm, add_assoc]
      exact ka.1
    · rw [← max_add_add_right]
      refine max_le (stayed h3) ?_
      rw [add_right_comm, add_assoc]
      rcases h4 with rfl | rfl
      · exact ka.2.1
      · exact ka.2.2
    · exact stayed h3

end
end Pair
end TetrominoDeposition.Sh.Vacancy
