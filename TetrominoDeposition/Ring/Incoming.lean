/-
Le Chen. Incoming passage from the flat profile. Book, Chapters 4 and 17.
-/
module

public import TetrominoDeposition.Ring.Cut

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Ring

variable {L : ℕ} {w : List (Letter L)}

/-- A stay consumes a letter even when it earns no reward. -/
lemma stay_walk (w : List (Letter L)) (x : ℤ) : ∃ v q, Walk w x v x q ∧ 0 ≤ q := by
  induction w with
  | nil => exact ⟨[],0,by simp [Walk],le_rfl⟩
  | cons a w ih =>
    obtain ⟨v,q,hv,hq⟩ := ih
    obtain ⟨r,he,hr⟩ := stay_edge a x
    refine ⟨x :: v,q + r,?_,add_nonneg hq hr⟩
    rw [Walk]
    exact ⟨x,r,v,rfl,he,by rwa [add_sub_cancel_right]⟩

variable [NeZero L]

lemma passage_stay (w : List (Letter L)) (y : ZMod L) :
    (0 : WithBot ℤ) ≤ passage w y y := by
  obtain ⟨v,q,hv,hq⟩ := stay_walk w.reverse y.val
  have hm : q ∈ weightsAt w y y :=
    ⟨v,y.val,hv,by rw [Int.cast_natCast,ZMod.natCast_zmod_val]⟩
  rw [← WithBot.coe_zero]
  exact (WithBot.coe_le_coe.mpr hq).trans (best_weight hm)

/-- A globally maximizing walk also maximizes over its own input residue. -/
lemma flat_incoming (hw : Fits w) (y : ZMod L) :
    IsGreatest {q : ℝ | ∃ x, ∃ r : ℤ, passage w x y = ↑r ∧ q = r} (run w 0 y) := by
  have ht : IsGreatest ((fun p : List ℤ × ℤ × ℤ => (p.2.2 : ℝ)) '' Paths w y.val)
      (run w 0 y) := by
    simpa only [Pi.zero_apply, zero_add, Int.cast_natCast, ZMod.natCast_zmod_val] using
      paths_top hw 0 y.val
  have hle {x : ZMod L} {q : ℤ} (hq : q ∈ weightsAt w x y) : (q : ℝ) ≤ run w 0 y := by
    obtain ⟨v,z,hv,_⟩ := hq
    exact ht.2 ⟨(v,z,q),hv,rfl⟩
  constructor
  · obtain ⟨⟨v,z,q⟩,hv,he⟩ := ht.1
    change (q : ℝ) = run w 0 y at he
    refine ⟨(z : ZMod L),q,(passage_coe_iff _ _ _ _).mpr ⟨⟨v,z,hv,rfl⟩,?_⟩,he.symm⟩
    intro r hr
    exact_mod_cast (hle hr).trans_eq he.symm
  · rintro _ ⟨x,q,hq,rfl⟩
    exact hle ((passage_coe_iff w x y q).mp hq).1

theorem composition (L : ℕ) [NeZero L] : Composition L := by
  intro w y
  exact ⟨passage_stay w y,fun hw => flat_incoming hw y,fun x =>
    ⟨passage_bot_iff w x y,passage_coe_iff w x y,passage_nil x y,
      fun u => through_cut w u x y⟩⟩

end TetrominoDeposition.Ring
