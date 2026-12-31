/-
Le Chen. Passage weights on a ring and composition at a cut. Book, Chapters 4 and 17.
-/
module

public import TetrominoDeposition.Ring.SearchTarget
public import TetrominoDeposition.Ring.Walk
public import Mathlib.Order.ConditionallyCompleteLattice.Finset

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Ring

variable {L : ℕ} {w : List (Letter L)} {x y q : ℤ} {v : List ℤ}

/-- A change of representative preserves the offset choices at a seam. -/
lemma Edge.shift_lift {b : Letter L} (h : Edge b y x q) (d : ℤ)
    (hd : (d : ZMod L) = 0) : Edge b (y + d) (x + d) q := by
  rcases h with ⟨j,hj,hy,c,hc,rfl,rfl⟩ | ⟨hn,rfl,rfl⟩
  · refine .inl ⟨j,hj,?_,c,hc,by omega,rfl⟩
    rw [Int.cast_add, hd, add_zero, hy]
  · refine .inr ⟨?_,rfl,rfl⟩
    rwa [Int.cast_add, hd, add_zero]

lemma Walk.shift_lift (h : Walk w y v x q) (d : ℤ) (hd : (d : ZMod L) = 0) :
    Walk w (y + d) (v.map (· + d)) (x + d) q := by
  induction w generalizing y v q with
  | nil =>
    rw [Walk] at h ⊢
    obtain ⟨rfl,rfl,rfl⟩ := h
    exact ⟨rfl,rfl,rfl⟩
  | cons b w ih =>
    rw [Walk] at h ⊢
    obtain ⟨z,r,l,rfl,he,hp⟩ := h
    refine ⟨z + d,r,l.map (· + d),rfl,he.shift_lift d hd,?_⟩
    apply ih
    exact hp

lemma Walk.rebase (h : Walk w y v x q) {y' : ℤ} (hy : (y' : ZMod L) = y) :
    ∃ v' x', Walk w y' v' x' q ∧ (x' : ZMod L) = x := by
  have hd : ((y' - y : ℤ) : ZMod L) = 0 := by rw [Int.cast_sub, hy, sub_self]
  have hs := h.shift_lift (y' - y) hd
  rw [show y + (y' - y) = y' by omega] at hs
  exact ⟨_,_,hs,by rw [Int.cast_add, hd, add_zero]⟩

/-- In backward order, read the later block u first and keep the actual
integer lift z at the cut. Both subwalks use this same lift. -/
lemma walk_append_iff (u w : List (Letter L)) (y : ℤ) (v : List ℤ) (x q : ℤ) :
    Walk (u ++ w) y v x q ↔
      ∃ z l e a d, Walk u y l z d ∧ Walk w z e x a ∧ v = l ++ e ∧ q = a + d := by
  induction u generalizing y v q with
  | nil =>
    rw [List.nil_append]
    constructor
    · intro h
      exact ⟨y,[],v,q,0,by simp [Walk],h,rfl,(add_zero _).symm⟩
    · rintro ⟨z,l,e,a,d,hl,he,rfl,rfl⟩
      rw [Walk] at hl
      obtain ⟨rfl,rfl,rfl⟩ := hl
      simpa using he
  | cons b u ih =>
    rw [List.cons_append, Walk]
    constructor
    · rintro ⟨i,r,vs,rfl,hb,ht⟩
      obtain ⟨z,l,e,a,d,hl,he,rfl,hq⟩ := (ih _ _ _).mp ht
      refine ⟨z,i :: l,e,a,d + r,?_,he,rfl,by omega⟩
      rw [Walk]
      exact ⟨i,r,l,rfl,hb,by rwa [add_sub_cancel_right]⟩
    · rintro ⟨z,l,e,a,d,hl,he,rfl,rfl⟩
      rw [Walk] at hl
      obtain ⟨i,r,vs,rfl,hb,ht⟩ := hl
      exact ⟨i,r,vs ++ e,rfl,hb,(ih _ _ _).mpr ⟨z,vs,e,a,d-r,ht,he,rfl,by omega⟩⟩

variable [NeZero L]

/-- The passage argument fixes the input x and observes y. At a cut the
earlier block can be read from any lift of the shared residue. -/
lemma weights_append_iff (w u : List (Letter L)) (x y : ZMod L) (q : ℤ) :
    q ∈ weightsAt (w ++ u) x y ↔
      ∃ z a d, a ∈ weightsAt w x z ∧ d ∈ weightsAt u z y ∧ q = a + d := by
  constructor
  · rintro ⟨v,r,hv,hr⟩
    rw [List.reverse_append, walk_append_iff] at hv
    obtain ⟨z,l,e,a,d,hl,he,_,hq⟩ := hv
    obtain ⟨e',r',he',hr'⟩ := he.rebase (y' := ((z : ZMod L).val : ℤ))
      (by rw [Int.cast_natCast, ZMod.natCast_zmod_val])
    exact ⟨(z : ZMod L),a,d,⟨e',r',he',hr'.trans hr⟩,⟨l,z,hl,rfl⟩,hq⟩
  · rintro ⟨z,a,d,⟨e,r,he,hr⟩,⟨l,i,hl,hi⟩,rfl⟩
    obtain ⟨e',r',he',hr'⟩ := he.rebase (y' := i)
      (by rw [Int.cast_natCast, ZMod.natCast_zmod_val, hi])
    refine ⟨l ++ e',r',?_,hr'.trans hr⟩
    rw [List.reverse_append, walk_append_iff]
    exact ⟨i,l,e',a,d,hl,he',rfl,rfl⟩

omit [NeZero L] in
lemma weights_finite (w : List (Letter L)) (x y : ZMod L) : (weightsAt w x y).Finite := by
  apply ((paths_finite w y.val).image fun p => p.2.2).subset
  rintro q ⟨v,z,h,_⟩
  exact ⟨(v,z,q),h,rfl⟩

omit [NeZero L] in
lemma passage_bot_iff (w : List (Letter L)) (x y : ZMod L) :
    passage w x y = ⊥ ↔ weightsAt w x y = ∅ := by
  unfold passage
  split
  · next h => simp [h.ne_empty]
  · next h => simp [not_nonempty_iff_eq_empty.mp h]

omit [NeZero L] in
lemma passage_coe_iff (w : List (Letter L)) (x y : ZMod L) (q : ℤ) :
    passage w x y = ↑q ↔ IsGreatest (weightsAt w x y) q := by
  unfold passage
  constructor
  · split
    · next h =>
      intro he
      rw [← WithBot.coe_inj.mp he]
      exact h.isGreatest_csSup (weights_finite w x y)
    · simp
  · intro h
    rw [ite_eq_left (show (weightsAt w x y).Nonempty from ⟨q,h.1⟩), h.csSup_eq]

omit [NeZero L] in
lemma optimal_weight {x y : ZMod L} (h : passage w x y ≠ ⊥) :
    ∃ a : ℤ, passage w x y = ↑a ∧ a ∈ weightsAt w x y := by
  obtain ⟨a,ha⟩ := WithBot.ne_bot_iff_exists.mp h
  exact ⟨a,ha.symm,((passage_coe_iff w x y a).mp ha.symm).1⟩

omit [NeZero L] in
lemma best_weight {x y : ZMod L} (h : q ∈ weightsAt w x y) :
    (q : WithBot ℤ) ≤ passage w x y := by
  have hn : (weightsAt w x y).Nonempty := ⟨q,h⟩
  rw [passage, ite_eq_left hn, WithBot.coe_le_coe]
  exact (hn.isGreatest_csSup (weights_finite w x y)).2 h

lemma passage_nil (x y : ZMod L) : passage [] x y = if x = y then 0 else ⊥ := by
  have hnil {q : ℤ} (h : q ∈ weightsAt [] x y) : q = 0 ∧ y = x := by
    obtain ⟨v,z,hv,hz⟩ := h
    rw [List.reverse_nil, Walk] at hv
    obtain ⟨_,rfl,rfl⟩ := hv
    exact ⟨rfl, by simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using hz⟩
  split
  · next hxy =>
    rw [← WithBot.coe_zero, passage_coe_iff]
    refine ⟨⟨[],y.val,?_,?_⟩, fun _ h => (hnil h).1.le⟩
    · simp [Walk]
    · rw [Int.cast_natCast, ZMod.natCast_zmod_val, hxy]
  · next hxy =>
    rw [passage_bot_iff]
    exact Set.eq_empty_of_forall_notMem fun _ h => hxy (hnil h).2.symm

lemma join_bound (w u : List (Letter L)) (x y z : ZMod L) :
    passage w x z + passage u z y ≤ passage (w ++ u) x y := by
  by_cases hw : passage w x z = ⊥
  · simp [hw]
  by_cases hu : passage u z y = ⊥
  · simp [hu]
  obtain ⟨a,ea,ha⟩ := optimal_weight hw
  obtain ⟨d,ed,hd⟩ := optimal_weight hu
  rw [ea, ed, ← WithBot.coe_add]
  exact best_weight ((weights_append_iff w u x y _).mpr ⟨z,a,d,ha,hd,rfl⟩)

lemma through_cut (w u : List (Letter L)) (x y : ZMod L) :
    IsGreatest (range fun z => passage w x z + passage u z y) (passage (w ++ u) x y) := by
  constructor
  · by_cases h : passage (w ++ u) x y = ⊥
    · exact ⟨y, le_antisymm (join_bound w u x y y) (by rw [h]; exact bot_le)⟩
    obtain ⟨q,eq,hq⟩ := optimal_weight h
    obtain ⟨z,a,d,ha,hd,rfl⟩ := (weights_append_iff w u x y q).mp hq
    refine ⟨z, le_antisymm (join_bound w u x y z) ?_⟩
    rw [eq, WithBot.coe_add]
    exact add_le_add (best_weight ha) (best_weight hd)
  · rintro _ ⟨z,rfl⟩
    exact join_bound w u x y z

end TetrominoDeposition.Ring
