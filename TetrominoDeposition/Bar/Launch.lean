/-
Le Chen. Launch and shift of a labelled array, for any stay reward `σ` and move reward `ρ`.
Split the array in the entries of the list, `left`, and the others, `right`. A launch at a
site of one class acts on that part alone as long as it meets no entry of the other class, and
the shift moves `left` by one site. So launch and shift commute, except at the boundary `z,
z+1`, where shifting first leaves exactly one entry more: `q` at the site `c` of
E:sh-bar-price-I7a (Book, Chapter 20). No tie has to be excluded here. At
`σ = 1`, `ρ = 0` this is the one-cell rule.
-/
module

public import TetrominoDeposition.Bar.PriceBound
public import TetrominoDeposition.Bar.LaunchTarget

@[expose] public section
noncomputable section

open Set
open scoped Classical

namespace TetrominoDeposition.Bar

open Exchange.PriceSample (shiftArr)
open Exchange.PriceIdentity (gSup)

variable {σ ρ : ℝ} {F G H : ℤ → WithBot ℝ} {lab : ℤ → Option Bool} {x y z : ℤ}

/-! ### One launch -/

lemma launchArr_max :
    launchArr σ ρ z (fun x => max (F x) (G x)) =
      fun x => max (launchArr σ ρ z F x) (launchArr σ ρ z G x) := by
  funext x
  unfold launchArr
  split_ifs
  · exact max_add_add_right _ _ _ |>.symm
  · rw [← max_add_add_right]; exact max_max_max_comm _ _ _ _
  · rfl

/-- A launch at a vacant site changes nothing. -/
lemma launchArr_vacant (h : F z = ⊥) : launchArr σ ρ z F = F := by
  funext x
  unfold launchArr
  split_ifs with h1 h2
  · subst h1; rw [h, WithBot.bot_add]
  · rw [h, WithBot.bot_add, max_bot_right]
  · rfl

lemma launchArr_succ : launchArr σ ρ z F (x+1) = launchArr σ ρ (z-1) (fun y => F (y+1)) x := by
  unfold launchArr
  simp only [sub_add_cancel, show (x+1 = z) = (x = z-1) from propext (by omega),
    show (x+1 = z-1 ∨ x+1 = z+1) = (x = z-1-1 ∨ x = z-1+1) from propext (by omega)]

lemma launchArr_add (c : WithBot ℝ) :
    launchArr σ ρ z (fun x => F x + c) = fun x => launchArr σ ρ z F x + c := by
  funext x
  unfold launchArr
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
    launchArr σ ρ z (shiftArr F lab) =
      fun x => max (launchArr σ ρ z (right F lab) x) (launchArr σ ρ (z+1) (left F lab) (x+1)) := by
  rw [shiftArr_parts, launchArr_max]
  funext x
  rw [launchArr_succ, add_sub_cancel_right]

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
    (ht : t = z-1 ∨ t = z+1 → lab t = some false → F t < F z + (ρ : WithBot ℝ)) :
    left (launchArr σ ρ z F) (launchLab ρ z F lab) t = launchArr σ ρ z (left F lab) t := by
  have h0 : left F lab z = F z := ite_eq_left hz
  by_cases h1 : t = z
  · subst h1; simp [left, launchArr, launchLab, hz]
  by_cases h2 : t = z-1 ∨ t = z+1
  · by_cases h3 : F t < F z + (ρ : WithBot ℝ)
    · have h4 : left F lab t ≤ F z + (ρ : WithBot ℝ) := by
        unfold left; split_ifs
        · exact h3.le
        · exact bot_le
      simp only [left, launchArr, launchLab, h1, h2, h3, hz, ite_true, ite_false] at h4 ⊢
      rw [max_eq_right h3.le, max_eq_right h4]
    · have h5 : lab t = some true ∨ F t = ⊥ := by
        rcases h6 : lab t with _ | _ | _
        · exact Or.inr (hV t h6)
        · exact absurd (ht h2 h6) h3
        · exact Or.inl rfl
      simp only [left, launchArr, launchLab, h1, h2, h3, hz, ite_true, ite_false]
      rcases h5 with h5 | h5
      · simp [h5]
      · have h7 : F z + (ρ : WithBot ℝ) = ⊥ := by
          rw [h5, not_lt] at h3; exact le_bot_iff.mp h3
        simp [h5, h7]
  · simp [left, launchArr, launchLab, h1, h2]

/-- The singleton's part keeps every site where the offer of the list does not win. -/
lemma launch_left_right {t : ℤ} (hV : Vacant F lab) (hz : lab z = some true)
    (ht : t = z-1 ∨ t = z+1 → lab t = some false → ¬ F t < F z + (ρ : WithBot ℝ)) :
    right (launchArr σ ρ z F) (launchLab ρ z F lab) t = right F lab t := by
  by_cases h1 : t = z
  · subst h1; simp [right, launchLab, hz]
  by_cases h2 : t = z-1 ∨ t = z+1
  · by_cases h3 : F t < F z + (ρ : WithBot ℝ)
    · rw [right_eq_bot hV fun h => ht h2 h h3]
      simp [right, launchLab, h2, h3, hz]
    · simp only [right, launchArr, launchLab, h1, h2, h3, ite_true, ite_false,
        max_eq_left (not_lt.mp h3)]
  · simp [right, launchArr, launchLab, h1, h2]

/-- A launch of the singleton: its part. -/
lemma launch_right_at {t : ℤ} (hz : lab z = some false)
    (ht : t = z-1 ∨ t = z+1 → lab t = some true → F t < F z + (ρ : WithBot ℝ)) :
    right (launchArr σ ρ z F) (launchLab ρ z F lab) t = launchArr σ ρ z (right F lab) t := by
  have h0 : lab z ≠ some true := by rw [hz]; simp
  by_cases h1 : t = z
  · subst h1; simp [right, launchArr, launchLab, hz]
  by_cases h2 : t = z-1 ∨ t = z+1
  · by_cases h3 : F t < F z + (ρ : WithBot ℝ)
    · have h4 : right F lab t ≤ F z + (ρ : WithBot ℝ) := by
        unfold right; split_ifs
        · exact bot_le
        · exact h3.le
      simp only [right, launchArr, launchLab, h1, h2, h3, h0, ite_true, ite_false] at h4 ⊢
      rw [max_eq_right h3.le, max_eq_right h4]
    · have h5 : lab t ≠ some true := fun h => h3 (ht h2 h)
      simp only [right, launchArr, launchLab, h1, h2, h3, h0, h5, ite_true, ite_false]
  · simp [right, launchArr, launchLab, h1, h2]

/-- A launch of the singleton: the part of the list. -/
lemma launch_right_left {t : ℤ} (hz : lab z = some false)
    (ht : t = z-1 ∨ t = z+1 → lab t = some true → ¬ F t < F z + (ρ : WithBot ℝ)) :
    left (launchArr σ ρ z F) (launchLab ρ z F lab) t = left F lab t := by
  have h0 : lab z ≠ some true := by rw [hz]; simp
  by_cases h1 : t = z
  · subst h1; simp [left, launchLab, hz]
  by_cases h2 : t = z-1 ∨ t = z+1
  · by_cases h3 : F t < F z + (ρ : WithBot ℝ)
    · rw [left_eq_bot fun h => ht h2 h h3]
      simp [left, launchLab, h2, h3, hz]
    · simp only [left, launchArr, launchLab, h1, h2, h3, ite_true, ite_false,
        max_eq_left (not_lt.mp h3)]
  · simp [left, launchArr, launchLab, h1, h2]

/-! ### Away from the boundary launch and shift commute -/

/-- A launch of the list at `z`, no singleton next to it. One-cell version: `E_pair_out_true`. -/
theorem shift_launch_left (hV : Vacant F lab) (hz : lab z = some true)
    (hl : lab (z-1) ≠ some false) (hr : lab (z+1) ≠ some false) :
    launchArr σ ρ (z-1) (shiftArr F lab) =
      shiftArr (launchArr σ ρ z F) (launchLab ρ z F lab) := by
  have hn : ∀ t, t = z-1 ∨ t = z+1 → lab t ≠ some false := by rintro t (rfl | rfl) <;> assumption
  rw [launch_shift, shiftArr_parts, sub_add_cancel, launchArr_vacant (right_eq_bot hV hl)]
  funext x
  rw [launch_left_right hV hz fun h h' => absurd h' (hn _ h),
    launch_left_at hV hz fun h h' => absurd h' (hn _ h)]

/-- A launch of the singleton at `z`, no list entry next to it.
One-cell version: `E_pair_out_false`. -/
theorem shift_launch_right (hz : lab z = some false)
    (hl : lab (z-1) ≠ some true) (hr : lab (z+1) ≠ some true) :
    launchArr σ ρ z (shiftArr F lab) =
      shiftArr (launchArr σ ρ z F) (launchLab ρ z F lab) := by
  have hn : ∀ t, t = z-1 ∨ t = z+1 → lab t ≠ some true := by rintro t (rfl | rfl) <;> assumption
  rw [launch_shift, shiftArr_parts, launchArr_vacant (left_eq_bot hr)]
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
    launchArr σ ρ (z-1) (shiftArr F lab) = fun x =>
      max (shiftArr (launchArr σ ρ z F) (launchLab ρ z F lab) x)
        (single (if u + ρ > w then z+1 else z) ((min (u+ρ) w : ℝ) : WithBot ℝ) x) := by
  have hlt : F (z+1) < F z + (ρ : WithBot ℝ) ↔ u + ρ > w := by
    rw [hu, hw, ← WithBot.coe_add, WithBot.coe_lt_coe]
  have hn : ∀ t, t = z-1 ∨ t = z+1 → t ≠ z+1 → lab t ≠ some false := by
    rintro t (rfl | rfl) h
    · exact hl
    · exact absurd rfl h
  rw [launch_shift, shiftArr_parts, sub_add_cancel, launchArr_vacant (right_eq_bot hV hl)]
  funext x
  beta_reduce
  by_cases h : u + ρ > w
  · -- the offer wins at `z+1`; the old entry `w` is lost there
    rw [ite_eq_left h, min_eq_right h.le,
      launch_left_at (t := x+1) hV hz fun h1 h2 => by
        by_cases h3 : x+1 = z+1
        · rw [h3]; exact hlt.mpr h
        · exact absurd h2 (hn _ h1 h3)]
    by_cases hx : x = z+1
    · subst hx
      have h1 : right F lab (z+1) = w := by simp [right, hz1, hw]
      have h2 : right (launchArr σ ρ z F) (launchLab ρ z F lab) (z+1) = ⊥ := by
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
      have h1 : launchArr σ ρ x (left F lab) (x+1) = ((u+ρ : ℝ) : WithBot ℝ) := by
        simp [launchArr, left, hz, hz1, hu]
      have h2 : left (launchArr σ ρ x F) (launchLab ρ x F lab) (x+1) = ⊥ := by
        have h4 := mt hlt.mp h
        simp only [left, launchLab, h4, hz1, or_true, ite_true, ite_false]
        simp
      rw [h1, h2, single, ite_eq_left rfl, max_bot_right]
    · rw [launch_left_at hV hz fun h1 h2 => absurd h2 (hn _ h1 (by omega)), single,
        ite_eq_right hx, max_bot_right]

/-- Second row of the table: the launch at `z + 1`. -/
theorem boundary_right (hz : lab z = some true) (hz1 : lab (z+1) = some false)
    (hr : lab (z+2) ≠ some true) (hu : F z = u) (hw : F (z+1) = w) :
    launchArr σ ρ (z+1) (shiftArr F lab) = fun x =>
      max (shiftArr (launchArr σ ρ (z+1) F) (launchLab ρ (z+1) F lab) x)
        (single (if w + ρ > u then z-1 else z) ((min u (w+ρ) : ℝ) : WithBot ℝ) x) := by
  have hlt : F z < F (z+1) + (ρ : WithBot ℝ) ↔ w + ρ > u := by
    rw [hu, hw, ← WithBot.coe_add, WithBot.coe_lt_coe]
  have hn : ∀ t, t = z+1-1 ∨ t = z+1+1 → t ≠ z → lab t ≠ some true := by
    rintro t (rfl | rfl) h
    · exact absurd (by ring) h
    · rwa [show z+1+1 = z+2 by ring]
  rw [launch_shift, shiftArr_parts,
    launchArr_vacant (F := left F lab) (left_eq_bot (by rwa [show z+1+1 = z+2 by ring]))]
  funext x
  beta_reduce
  by_cases h : w + ρ > u
  · -- the offer wins at `z`; the old entry `u` is lost, after the shift at `z-1`
    rw [ite_eq_left h, min_eq_left h.le,
      launch_right_at (t := x) hz1 fun h1 h2 => by
        by_cases h3 : x = z
        · rw [h3]; exact hlt.mpr h
        · exact absurd h2 (hn _ h1 h3)]
    by_cases hx : x = z-1
    · subst hx
      have h1 : left F lab (z-1+1) = u := by simp [left, hz, hu]
      have h2 : left (launchArr σ ρ (z+1) F) (launchLab ρ (z+1) F lab) (z-1+1) = ⊥ := by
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
      have h1 : launchArr σ ρ (x+1) (right F lab) x = ((w+ρ : ℝ) : WithBot ℝ) := by
        simp [launchArr, right, hz, hz1, hw]
      have h2 : right (launchArr σ ρ (x+1) F) (launchLab ρ (x+1) F lab) x = ⊥ := by
        have h4 := mt hlt.mp h
        simp only [right, launchLab, add_sub_cancel_right, true_or, h4, hz, ite_true, ite_false]
      rw [h1, h2, single, ite_eq_left rfl, max_bot_left, max_comm]
    · rw [launch_right_at hz1 fun h1 h2 => absurd h2 (hn _ h1 hx), single, ite_eq_right hx,
        max_bot_right]

/-! ### Best totals -/

lemma gSup_single {c : ℤ} {q : WithBot ℝ} (hb : BddAbove (range fun x => F x + H x)) :
    gSup (fun x => max (F x) (single c q x)) H = max (gSup F H) (q + H c) := by
  have h1 : ∀ x, max (F x) (single c q x) + H x ≤ max (gSup F H) (q + H c) := by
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

/-- One-cell version: `K1_max_identity`. -/
theorem total_left (hV : Vacant F lab) (hz : lab z = some true) (hz1 : lab (z+1) = some false)
    (hl : lab (z-1) ≠ some false) (hu : F z = u) (hw : F (z+1) = w)
    (hb : BddAbove (range fun x =>
      shiftArr (launchArr σ ρ z F) (launchLab ρ z F lab) x + H x)) :
    gSup (launchArr σ ρ (z-1) (shiftArr F lab)) H =
      max (gSup (shiftArr (launchArr σ ρ z F) (launchLab ρ z F lab)) H)
        (((min (u+ρ) w : ℝ) : WithBot ℝ) + H (if u + ρ > w then z+1 else z)) := by
  rw [boundary_left hV hz hz1 hl hu hw, gSup_single hb]

/-- One-cell version: `K2_max_identity`. -/
theorem total_right (hz : lab z = some true) (hz1 : lab (z+1) = some false)
    (hr : lab (z+2) ≠ some true) (hu : F z = u) (hw : F (z+1) = w)
    (hb : BddAbove (range fun x =>
      shiftArr (launchArr σ ρ (z+1) F) (launchLab ρ (z+1) F lab) x + H x)) :
    gSup (launchArr σ ρ (z+1) (shiftArr F lab)) H =
      max (gSup (shiftArr (launchArr σ ρ (z+1) F) (launchLab ρ (z+1) F lab)) H)
        (((min u (w+ρ) : ℝ) : WithBot ℝ) + H (if w + ρ > u then z-1 else z)) := by
  rw [boundary_right hz hz1 hr hu hw, gSup_single hb]

/-! ### The four targets -/

theorem shiftLaunchLeft : ShiftLaunchLeft := fun _ _ _ _ _ => shift_launch_left

theorem shiftLaunchRight : ShiftLaunchRight := fun _ _ _ _ _ => shift_launch_right

theorem totalLeft : TotalLeft := fun _ _ _ _ _ _ _ _ => total_left

theorem totalRight : TotalRight := fun _ _ _ _ _ _ _ _ => total_right

end TetrominoDeposition.Bar
