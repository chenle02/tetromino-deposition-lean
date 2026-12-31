/-
Le Chen. The gain with endpoint prices (row 4, unit 4G): the priced maximum `top` is the
largest path value, and it is 1-Lipschitz in each price in the supremum norm.
-/
module

public import TetrominoDeposition.Ring.ArcGain.Target
public import TetrominoDeposition.Ring.Cut

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Ring

open Graphical

namespace ArcGain

variable {L : ℕ}

/-- The values f x + R + g y of all paths of the word u, from every start x. -/
def pathValues (f g : Surface (2*L)) (u : List (Letter (2*L))) : Set ℝ :=
  {v | ∃ (x : ℤ) (p : List ℤ × ℤ × ℤ), p ∈ Paths u x ∧ v = f x + (p.2.2 : ℝ) + g p.2.1}

/-- Every start has a walk through every word (the walk that stays). -/
lemma walk_exists {M : ℕ} (w : List (Letter M)) (x : ℤ) :
    ∃ (v : List ℤ) (y q : ℤ), Walk w x v y q := by
  induction w generalizing x with
  | nil => exact ⟨[], x, 0, rfl, rfl, rfl⟩
  | cons a w ih =>
    obtain ⟨r, hr, -⟩ := stay_edge a x
    obtain ⟨v, y, q, hw⟩ := ih x
    exact ⟨x :: v, y, q + r, x, r, v, rfl, hr, by rwa [add_sub_cancel_right]⟩

lemma pathValues_nonempty (f g : Surface (2*L)) (u : List (Letter (2*L))) :
    (pathValues f g u).Nonempty := by
  obtain ⟨v, y, q, hw⟩ := walk_exists u.reverse 0
  exact ⟨_, 0, (v, y, q), hw, rfl⟩

/-- The values are finitely many: the start matters only modulo 2L. -/
lemma pathValues_finite [NeZero L] (f g : Surface (2*L)) (u : List (Letter (2*L))) :
    (pathValues f g u).Finite := by
  have : NeZero (2*L) := ⟨by have := NeZero.ne L; omega⟩
  let F : ZMod (2*L) → Set ℝ := fun z =>
    (fun p : List ℤ × ℤ × ℤ => f ((z.val : ℤ) : ZMod (2*L)) + (p.2.2 : ℝ) + g p.2.1) ''
      Paths u (z.val : ℤ)
  have hF : (⋃ z, F z).Finite := finite_iUnion fun z => (paths_finite u _).image _
  refine hF.subset ?_
  rintro _ ⟨x, ⟨v, y, q⟩, hp, rfl⟩
  have hx : (((x : ZMod (2*L)).val : ℤ) : ZMod (2*L)) = (x : ZMod (2*L)) := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  obtain ⟨v', y', hw, hy⟩ := Walk.rebase (L := 2*L) hp hx
  refine mem_iUnion.mpr ⟨(x : ZMod (2*L)), (v', y', q), hw, ?_⟩
  simp only [hx, hy]

/-- A level is not won exactly when it bounds every path value. -/
lemma not_wins_iff (f g : Surface (2*L)) (u : List (Letter (2*L))) (s : ℝ) :
    ¬ wins none f g s u ↔ s ∈ upperBounds (pathValues f g u) := by
  constructor
  · rintro h _ ⟨x, p, hp, rfl⟩
    by_contra hlt
    exact h ⟨x, p, hp, trivial, lt_of_not_ge hlt⟩
  · rintro h ⟨x, p, hp, -, hlt⟩
    exact absurd (h ⟨x, p, hp, rfl⟩) (not_le_of_gt hlt)

/-- `top f g u` is the largest path value (set form). -/
theorem top_isGreatest [NeZero L] (f g : Surface (2*L)) (u : List (Letter (2*L))) :
    IsGreatest (pathValues f g u) (top f g u) := by
  have hne := pathValues_nonempty f g u
  have hfin := pathValues_finite f g u
  have he : top f g u = sSup (pathValues f g u) := by
    have hs : {s : ℝ | ¬ wins none f g s u} = upperBounds (pathValues f g u) :=
      Set.ext fun s => not_wins_iff f g u s
    rw [top, hs, csInf_upperBounds_eq_csSup hfin.bddAbove hne]
  rw [he]
  exact ⟨hne.csSup_mem hfin, fun _ hv => le_csSup hfin.bddAbove hv⟩

/-- `top f g u` is the maximum over the paths: (i) every path value is at
most `top f g u`, (ii) some path attains it. -/
theorem top_eq_max [NeZero L] (f g : Surface (2*L)) (u : List (Letter (2*L))) :
    (∀ (x : ℤ) (p : List ℤ × ℤ × ℤ), p ∈ Paths u x →
      f x + (p.2.2 : ℝ) + g p.2.1 ≤ top f g u) ∧
    ∃ (x : ℤ) (p : List ℤ × ℤ × ℤ), p ∈ Paths u x ∧
      top f g u = f x + (p.2.2 : ℝ) + g p.2.1 := by
  obtain ⟨⟨x, p, hp, he⟩, hb⟩ := top_isGreatest f g u
  exact ⟨fun x p hp => hb ⟨x, p, hp, rfl⟩, x, p, hp, he⟩

lemma top_le_add [NeZero L] (f g f' g' : Surface (2*L)) (w : List (Letter (2*L))) :
    top f g w ≤ top f' g' w + ((⨆ z, |f z - f' z|) + ⨆ z, |g z - g' z|) := by
  have : NeZero (2*L) := ⟨by have := NeZero.ne L; omega⟩
  obtain ⟨-, x, p, hp, he⟩ := top_eq_max f g w
  have hb := (top_eq_max f' g' w).1 x p hp
  have hf : f x - f' x ≤ ⨆ z, |f z - f' z| :=
    (le_abs_self _).trans
      (le_ciSup (f := fun z => |f z - f' z|) (Set.finite_range _).bddAbove (x : ZMod (2*L)))
  have hg : g p.2.1 - g' p.2.1 ≤ ⨆ z, |g z - g' z| :=
    (le_abs_self _).trans
      (le_ciSup (f := fun z => |g z - g' z|) (Set.finite_range _).bddAbove (p.2.1 : ZMod (2*L)))
  rw [he]
  linarith

/-- `top` is 1-Lipschitz in each price in the supremum norm. -/
theorem top_lipschitz {L : ℕ} [NeZero L] (f g f' g' : Surface (2*L))
    (w : List (Letter (2*L))) :
    |top f g w - top f' g' w| ≤ (⨆ z, |f z - f' z|) + ⨆ z, |g z - g' z| := by
  have h₁ := top_le_add f g f' g' w
  have h₂ := top_le_add f' g' f g w
  have ef : (⨆ z, |f' z - f z|) = ⨆ z, |f z - f' z| := by simp_rw [abs_sub_comm]
  have eg : (⨆ z, |g' z - g z|) = ⨆ z, |g z - g' z| := by simp_rw [abs_sub_comm]
  rw [ef, eg] at h₂
  rw [abs_sub_le_iff]
  constructor <;> linarith

end ArcGain

end TetrominoDeposition.Ring
