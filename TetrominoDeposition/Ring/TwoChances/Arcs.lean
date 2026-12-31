/-
Le Chen. Two chances (row 4, unit 4F): the residues of the two arcs, their twin symmetry, and
the relabelling that matches duplication with splitting on the letters missing I₁. Book,
Chapter 17.
-/
module

public import TetrominoDeposition.Ring.TwoChances.Words
public import TetrominoDeposition.Ring.Crossing.Arcs
public import TetrominoDeposition.Ring.Prize
public import TetrominoDeposition.Ring.Lift.Residues

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Ring

open Graphical Confined Lift Crossing Exterior

namespace TwoChances

variable {L : ℕ}

lemma two_ne (L : ℕ) [NeZero L] : NeZero (2*L) := ⟨by have := NeZero.ne L; omega⟩

/-- The residues of I₀ and of I₁. -/
def I0 (L : ℕ) : Set (ZMod (2*L)) := {i | ((i.val : ℕ) : ℤ) ∈ arc L 0}
def I1 (L : ℕ) : Set (ZMod (2*L)) := {i | ((i.val : ℕ) : ℤ) ∈ arc L 1}

lemma arc_congr {x y : ℤ} (k : ℤ) (h : (x : ZMod (2*L)) = (y : ZMod (2*L))) :
    x ∈ arc L k ↔ y ∈ arc L k := by
  simp only [arc, mem_ofPred_eq, Int.cast_sub, Int.cast_mul, h]

lemma val_cast [NeZero L] (i : ZMod (2*L)) : (((i.val : ℕ) : ℤ) : ZMod (2*L)) = i := by
  have := two_ne L
  rw [Int.cast_natCast, ZMod.natCast_zmod_val]

lemma mem_I0 [NeZero L] (x : ℤ) : (x : ZMod (2*L)) ∈ I0 L ↔ x ∈ arc L 0 :=
  arc_congr 0 (by rw [val_cast])

lemma mem_I1 [NeZero L] (x : ℤ) : (x : ZMod (2*L)) ∈ I1 L ↔ x ∈ arc L 1 :=
  arc_congr 1 (by rw [val_cast])

lemma two_L_zero : ((2 * L : ℤ) : ZMod (2*L)) = 0 := by
  exact_mod_cast ZMod.natCast_self (2*L)

lemma arc_add_one (x : ℤ) : x ∈ arc L 0 ↔ x + L ∈ arc L 1 := by
  simp only [arc, mem_ofPred_eq]
  congr! 3
  push_cast; ring

lemma arc_add_zero (x : ℤ) : x ∈ arc L 1 ↔ x + L ∈ arc L 0 := by
  simp only [arc, mem_ofPred_eq]
  congr! 3
  have h := two_L_zero (L := L)
  push_cast at h ⊢
  linear_combination -h

lemma twin_cast [NeZero L] (i : ZMod (2*L)) :
    twin i = ((((i.val : ℕ) : ℤ) + L : ℤ) : ZMod (2*L)) := by
  rw [twin_add, Int.cast_add, val_cast]; simp

lemma twin_I0 [NeZero L] (i : ZMod (2*L)) : twin i ∈ I0 L ↔ i ∈ I1 L := by
  rw [twin_cast, mem_I0, ← arc_add_zero]; rfl

lemma twin_I1 [NeZero L] (i : ZMod (2*L)) : twin i ∈ I1 L ↔ i ∈ I0 L := by
  rw [twin_cast, mem_I1, ← arc_add_one]; rfl

lemma I0_I1 [NeZero L] {i : ZMod (2*L)} (h0 : i ∈ I0 L) (h1 : i ∈ I1 L) : False :=
  arcs_disjoint (NeZero.pos L) h0 h1

lemma mem_arcs (i : ZMod (2*L)) : i ∈ arcs L ↔ i ∈ I0 L ∨ i ∈ I1 L := by
  simp only [arcs, exterior, I0, I1, mem_ofPred_eq, not_and_or, not_not]

/-- The arcs are twin-symmetric. -/
lemma arcs_twin [NeZero L] (i : ZMod (2*L)) : twin i ∈ arcs L ↔ i ∈ arcs L := by
  rw [mem_arcs, mem_arcs, twin_I0, twin_I1, or_comm]

lemma zero_I0 [NeZero L] : (0 : ZMod (2*L)) ∈ I0 L := by
  have := mem_I0 (L := L) 0
  rw [Int.cast_zero] at this
  rw [this]
  simp [arc]
  omega

lemma val_ne [NeZero L] (i : ZMod (2*L)) : i.val ≠ (twin i).val := by
  have := two_ne L
  intro h
  exact twin_ne i (ZMod.val_injective _ h).symm

open scoped Classical in
/-- Swap the twins whose lower representative and arc disagree: then the
lower representatives of the arcs go to I₀, and the upper ones of I₀ to I₁. -/
def tau (L : ℕ) (i : ZMod (2*L)) : ZMod (2*L) :=
  if i ∈ arcs L ∧ (i ∈ I0 L ↔ ¬ i.val < (twin i).val) then twin i else i

lemma tau_cond_twin [NeZero L] (i : ZMod (2*L)) :
    (twin i ∈ arcs L ∧ (twin i ∈ I0 L ↔ ¬ (twin i).val < (twin (twin i)).val)) ↔
      (i ∈ arcs L ∧ (i ∈ I0 L ↔ ¬ i.val < (twin i).val)) := by
  rw [arcs_twin, twin_twin, twin_I0]
  constructor
  · rintro ⟨ha, h⟩
    refine ⟨ha, ?_⟩
    have hv := val_ne i
    rcases (mem_arcs i).mp ha with h0 | h1
    · have : ¬ i ∈ I1 L := fun h1 => I0_I1 h0 h1
      constructor
      · intro _ hlt; exact this (h.mpr (by omega))
      · intro h'; exact h0
    · have : ¬ i ∈ I0 L := fun h0 => I0_I1 h0 h1
      have hh := h.mp h1
      constructor
      · intro h0; exact (this h0).elim
      · intro hlt; exact (hlt (by omega)).elim
  · rintro ⟨ha, h⟩
    refine ⟨ha, ?_⟩
    have hv := val_ne i
    rcases (mem_arcs i).mp ha with h0 | h1
    · have hn : ¬ i ∈ I1 L := fun h1 => I0_I1 h0 h1
      have := h.mp h0
      constructor
      · intro h1; exact (hn h1).elim
      · intro h'; exact (h' (by omega)).elim
    · have hn : ¬ i ∈ I0 L := fun h0 => I0_I1 h0 h1
      constructor
      · intro _ h'
        exact hn (h.mpr (by omega))
      · intro _; exact h1

lemma tau_tau [NeZero L] (i : ZMod (2*L)) : tau L (tau L i) = i := by
  unfold tau
  by_cases hc : i ∈ arcs L ∧ (i ∈ I0 L ↔ ¬ i.val < (twin i).val)
  · rw [ite_eq_left hc, ite_eq_left ((tau_cond_twin i).mpr hc), twin_twin]
  · rw [ite_eq_right hc, ite_eq_right hc]

/-- The relabelling as a permutation. -/
def tauPerm (L : ℕ) [NeZero L] : Equiv.Perm (ZMod (2*L)) :=
  Function.Involutive.toPerm (tau L) tau_tau

lemma tau_zero [NeZero L] : tau L 0 = 0 := by
  unfold tau
  have := two_ne L
  rw [ite_eq_right]
  rintro ⟨-, h⟩
  apply h.mp zero_I0
  have := val_ne (L := L) 0
  rw [ZMod.val_zero] at this ⊢
  omega

open scoped Classical

/-- The filter keeping the letters at residues outside a set. -/
def keepOut (I : Set (ZMod (2*L))) (a : Letter (2*L)) : Bool := decide (a.1 ∉ I)

lemma emit_true [NeZero L] (s : ZMod (2*L)) (μ : Mark) :
    (emit (arcs L) ((s,true),μ)).filter (keepOut (I1 L)) = if s ∈ I0 L then [(s,μ)] else [] := by
  have := two_ne L
  by_cases h0 : s ∈ I0 L
  · have ha : s ∈ arcs L := (mem_arcs s).mpr (Or.inl h0)
    have h1 : s ∉ I1 L := fun h1 => I0_I1 h0 h1
    simp [emit, ha, h0, h1, keepOut]
  · by_cases ha : s ∈ arcs L
    · have h1 : s ∈ I1 L := ((mem_arcs s).mp ha).resolve_left h0
      simp [emit, ha, h0, h1, keepOut]
    · simp [emit, ha, h0]

lemma emit_true_zero [NeZero L] (s : ZMod (2*L)) (μ : Mark) :
    (emit (arcs L) ((s,true),μ)).filter (keepOut (I0 L)) = if s ∈ I1 L then [(s,μ)] else [] := by
  have := two_ne L
  by_cases h1 : s ∈ I1 L
  · have ha : s ∈ arcs L := (mem_arcs s).mpr (Or.inr h1)
    have h0 : s ∉ I0 L := fun h0 => I0_I1 h0 h1
    simp [emit, ha, h0, h1, keepOut]
  · by_cases ha : s ∈ arcs L
    · have h0 : s ∈ I0 L := ((mem_arcs s).mp ha).resolve_right h1
      simp [emit, ha, h0, h1, keepOut]
    · simp [emit, ha, h1]

/-- Under duplication the letters missing I₁ are those of splitting after the
relabelling `tau` (equal in law, not pathwise). -/
lemma emit_false [NeZero L] (s : ZMod (2*L)) (μ : Mark) :
    (emit (arcs L) ((s,false),μ)).filter (keepOut (I1 L)) =
      (emit (arcs L) ((tau L s,true),μ)).filter (keepOut (I1 L)) := by
  have := two_ne L
  rw [emit_true]
  have hv := val_ne s
  unfold tau
  by_cases ha : s ∈ arcs L
  · by_cases hlow : s.val < (twin s).val
    · by_cases h0 : s ∈ I0 L
      · have hc : ¬ (s ∈ arcs L ∧ (s ∈ I0 L ↔ ¬ s.val < (twin s).val)) := by tauto
        have h1t : twin s ∈ I1 L := (twin_I1 s).mpr h0
        have h1 : s ∉ I1 L := fun h1 => I0_I1 h0 h1
        simp [emit, ha, hlow, h0, h1, h1t, keepOut]
      · have h1 : s ∈ I1 L := ((mem_arcs s).mp ha).resolve_left h0
        have hc : s ∈ arcs L ∧ (s ∈ I0 L ↔ ¬ s.val < (twin s).val) := by tauto
        have h0t : twin s ∈ I0 L := (twin_I0 s).mpr h1
        have h1t : twin s ∉ I1 L := fun h => I0_I1 h0t h
        simp [emit, ha, hlow, hc, h1, h0t, h1t, keepOut]
    · by_cases h0 : s ∈ I0 L
      · have hc : s ∈ arcs L ∧ (s ∈ I0 L ↔ ¬ s.val < (twin s).val) := by tauto
        have h1t : twin s ∈ I1 L := (twin_I1 s).mpr h0
        have h0t : twin s ∉ I0 L := fun h => I0_I1 h h1t
        simp [emit, ha, hlow, hc, h0t]
      · have hc : ¬ (s ∈ arcs L ∧ (s ∈ I0 L ↔ ¬ s.val < (twin s).val)) := by tauto
        simp [emit, ha, hlow, h0]
  · have hc : ¬ (s ∈ arcs L ∧ (s ∈ I0 L ↔ ¬ s.val < (twin s).val)) := by tauto
    have h0 : s ∉ I0 L := fun h0 => ha ((mem_arcs s).mpr (Or.inl h0))
    simp [emit, ha, h0]

/-- Proposals outside the arcs emit nothing. -/
lemma emit_out [NeZero L] (s : ZMod (2*L)) (e : Bool) (μ : Mark) (hs : s ∉ arcs L) :
    emit (arcs L) ((s,e),μ) = [] := by
  simp [emit, hs]

/-- A letter and its duplicate are never within one step. -/
lemma far_shift [NeZero L] (hL : 2 ≤ L) {x z : ℤ} (hxz : |x - z| ≤ 1)
    (h : (z : ZMod (2*L)) = (x : ZMod (2*L)) + L) : False := by
  have e : ((z - x - L : ℤ) : ZMod (2*L)) = 0 := by
    push_cast; rw [h]; ring
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at e
  have h0 := Int.eq_zero_of_abs_lt_dvd e (by
    rw [abs_lt] at *; rw [abs_le] at hxz; push_cast; constructor <;> omega)
  rw [abs_le] at hxz
  omega

lemma far_dup [NeZero L] (hL : 2 ≤ L) (a : Letter (2*L)) :
    Far a (duplicate a) ∧ Far (duplicate a) a := by
  constructor
  · intro x z hxz hx hz
    refine far_shift hL hxz ?_
    rw [← hz, ← hx]; exact twin_add _
  · intro x z hxz hx hz
    refine far_shift hL (x := z) (z := x) (by rwa [abs_sub_comm]) ?_
    rw [← hx, ← hz]; exact twin_add _

end TwoChances

end TetrominoDeposition.Ring
