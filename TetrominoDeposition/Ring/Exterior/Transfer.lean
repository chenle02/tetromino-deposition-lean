/-
Le Chen. Exterior traces depend only on the exterior letters: interior one-cell letters are
identities on exterior lifts, and cuts of a family with the same exterior letters correspond
to cuts of the duplicated word. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.Exterior.Target
public import TetrominoDeposition.Ring.FourCover.Cuts

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Ring.Exterior

open Graphical Confined Lift FourCover Crossing Returns

section Lists

variable {α : Type*} (p : α → Bool)

lemma filter_take_succ (l : List α) (k : ℕ) :
    ((l.take (k+1)).filter p).length ≤ ((l.take k).filter p).length + 1 := by
  rw [List.take_add_one, List.filter_append, List.length_append]
  have : ((l[k]?.toList).filter p).length ≤ 1 :=
    (List.length_filter_le _ _).trans (by cases l[k]? <;> simp)
  omega

/-- The largest cut of l with at most n letters of p before it. -/
def idx (l : List α) (n : ℕ) : ℕ :=
  Nat.findGreatest (fun k => ((l.take k).filter p).length ≤ n) l.length

lemma idx_le (l : List α) (n : ℕ) : idx p l n ≤ l.length := Nat.findGreatest_le _

lemma le_idx {l : List α} {n k : ℕ} (hk : k ≤ l.length) (h : ((l.take k).filter p).length ≤ n) :
    k ≤ idx p l n := Nat.le_findGreatest hk h

lemma idx_eq {l : List α} {n : ℕ} (hn : n ≤ (l.filter p).length) :
    ((l.take (idx p l n)).filter p).length = n := by
  have hspec : ((l.take (idx p l n)).filter p).length ≤ n :=
    Nat.findGreatest_spec (P := fun k => ((l.take k).filter p).length ≤ n) (Nat.zero_le _)
      (by simp)
  refine le_antisymm hspec ?_
  rcases lt_or_eq_of_le (idx_le p l n) with hlt | heq
  · have hnot : ¬ ((l.take (idx p l n + 1)).filter p).length ≤ n :=
      Nat.findGreatest_is_greatest (P := fun k => ((l.take k).filter p).length ≤ n)
        (Nat.lt_succ_self _) hlt
    have := filter_take_succ p l (idx p l n)
    omega
  · rw [heq, List.take_length]
    exact hn

lemma take_of_prefix {l₁ l₂ : List α} (h : l₁ <+: l₂) {k : ℕ} (hk : k ≤ l₁.length) :
    l₂.take k = l₁.take k := by
  obtain ⟨t, rfl⟩ := h
  exact List.take_append_of_le_length hk

lemma piece_filter (X : List α) {i j : ℕ} (hij : i ≤ j) :
    ((X.take j).drop i).filter p = ((X.take j).filter p).drop ((X.take i).filter p).length := by
  have e : X.take j = X.take i ++ (X.take j).drop i := by
    conv_lhs => rw [← List.take_append_drop i (X.take j)]
    rw [List.take_take, Nat.min_eq_left hij]
  conv_rhs => rw [e, List.filter_append]
  rw [List.drop_left' rfl]

lemma piece_split (X : List α) {i l j : ℕ} (h1 : i ≤ l) (h2 : l ≤ j) (h3 : l ≤ X.length) :
    (X.take j).drop i = (X.take l).drop i ++ (X.take j).drop l := by
  have e : X.take j = (X.take j).take l ++ (X.take j).drop l := (List.take_append_drop _ _).symm
  have e2 : (X.take j).take l = X.take l := by rw [List.take_take, Nat.min_eq_left h2]
  conv_lhs => rw [e]
  rw [List.drop_append_of_le_length (by rw [e2, List.length_take]; omega), e2]

end Lists

/-- Same residue modulo 2L, same membership in the exterior. -/
lemma ext_congr {L : ℕ} {x y : ℤ} (h : (x : ZMod (2*L)) = (y : ZMod (2*L))) :
    x ∈ exterior L ↔ y ∈ exterior L := by
  simp only [exterior, arc, mem_ofPred_eq, Int.cast_sub, Int.cast_mul, h]

/-- An interior one-cell letter never sits at an exterior lift. -/
lemma interior_miss {L : ℕ} [NeZero L] {a : Letter (2*L)}
    (ha : ((a.1.val : ℕ) : ℤ) ∉ exterior L) {x : ℤ} (hx : x ∈ exterior L) :
    a.1 ≠ (x : ZMod (2*L)) := by
  have : NeZero (2*L) := ⟨by have := NeZero.ne L; omega⟩
  intro he
  apply ha
  refine (ext_congr ?_).mpr hx
  rw [Int.cast_natCast, ZMod.natCast_zmod_val, he]

/-- Traces in the exterior read the exterior letters only. -/
lemma part_trace {L : ℕ} [NeZero L] (u : List (Letter (2*L))) (hc : ∀ a ∈ u, isCell a.2)
    {x y q : ℤ} {V : Set ℤ} (hV : V ⊆ exterior L) :
    traceRing u x y q V ↔ traceRing (part L u) x y q V := by
  classical
  induction u using List.reverseRecOn generalizing x y q V with
  | nil => simp [part]
  | append_singleton u a ih =>
    have hcu : ∀ b ∈ u, isCell b.2 := fun b hb => hc b (List.mem_append_left _ hb)
    rcases a with ⟨i, g⟩
    obtain ⟨e, rfl⟩ := hc (i, g) (by simp)
    by_cases ha : ((i.val : ℕ) : ℤ) ∈ exterior L
    · have hp : part L (u ++ [(i, Cell.cell e)]) = part L u ++ [(i, Cell.cell e)] := by
        simp only [part, List.filter_append, List.filter_cons, List.filter_nil,
          decide_eq_true ha, ↓reduceIte]
      rw [hp, trace_append, trace_append]
      constructor
      · rintro ⟨z, r, U, hE, ht, rfl⟩
        exact ⟨z, r, U, hE, (ih hcu (fun l hl => hV (mem_insert_of_mem _ hl))).mp ht, rfl⟩
      · rintro ⟨z, r, U, hE, ht, rfl⟩
        exact ⟨z, r, U, hE, (ih hcu (fun l hl => hV (mem_insert_of_mem _ hl))).mpr ht, rfl⟩
    · have hp : part L (u ++ [(i, Cell.cell e)]) = part L u := by
        simp only [part, List.filter_append, List.filter_cons, List.filter_nil,
          decide_eq_false ha, Bool.false_eq_true, ↓reduceIte, List.append_nil]
      rw [hp]
      constructor
      · intro h
        have hne := interior_miss (a := (i, Cell.cell e)) ha (hV h.mem)
        exact (ih hcu hV).mp ((trace_skip hne e).mp h)
      · intro h
        have hne := interior_miss (a := (i, Cell.cell e)) ha (hV h.mem)
        exact (trace_skip hne e).mpr ((ih hcu hV).mpr h)

/-- Cuts of w correspond to cuts of d when the two families have the same
letters of p at every time up to r; the pieces have the same letters of p. -/
lemma cut_match {M : ℕ} (p : Letter M → Bool) {w d : Time → List (Letter M)} {r : Time}
    (hw : ∀ s t, s ≤ t → t ≤ r → w s <+: w t) (hd : ∀ s t, s ≤ t → d s <+: d t)
    (hpart : ∀ T, T ≤ r → (w T).filter p = (d T).filter p)
    {a b : Time} (hab : a ≤ b) (hbr : b ≤ r) {i j : ℕ} (hij : i ≤ j)
    (hi : cut w a i) (hj : cut w b j) :
    ∃ i' j', i' ≤ j' ∧ cut d a i' ∧ cut d b j' ∧
      (((w b).take j).drop i).filter p = (((d b).take j').drop i').filter p := by
  have har : a ≤ r := hab.trans hbr
  -- matching one cut
  have one : ∀ c : Time, c ≤ r → ∀ k : ℕ, cut w c k →
      cut d c (idx p (d c) (((w c).take k).filter p).length) ∧
      ((d c).take (idx p (d c) (((w c).take k).filter p).length)).filter p =
        ((w c).take k).filter p := by
    intro c hc k hk
    set n := (((w c).take k).filter p).length with hn
    have hpre : ((w c).take k).filter p <+: (d c).filter p := by
      rw [← hpart c hc]
      exact (List.take_prefix k (w c)).filter p
    have hlen : n ≤ ((d c).filter p).length := hpre.length_le
    have heq := idx_eq p hlen
    refine ⟨⟨idx_le p _ _, fun r' hr' => ?_⟩, ?_⟩
    · have hdr := hd r' c hr'.le
      refine le_idx p hdr.length_le ?_
      rw [← List.prefix_iff_eq_take.mp hdr, ← hpart r' (hr'.le.trans hc)]
      have hwr := hw r' c hr'.le hc
      have hwk : w r' <+: (w c).take k := by
        refine List.prefix_of_prefix_length_le hwr (List.take_prefix k (w c)) ?_
        rw [List.length_take]
        exact le_min (hk.2 r' hr') hwr.length_le
      exact (hwk.filter p).length_le
    · refine List.IsPrefix.eq_of_length ?_ (by rw [heq])
      exact List.prefix_of_prefix_length_le ((List.take_prefix _ _).filter p) hpre
        (by rw [heq])
  obtain ⟨hci, hfi⟩ := one a har i hi
  obtain ⟨hcj, hfj⟩ := one b hbr j hj
  set i' := idx p (d a) (((w a).take i).filter p).length
  set j' := idx p (d b) (((w b).take j).filter p).length
  have hdab := hd a b hab
  have hwab := hw a b hab hbr
  have htd : (d b).take i' = (d a).take i' := take_of_prefix hdab hci.1
  have htw : (w b).take i = (w a).take i := take_of_prefix hwab hi.1
  have hij' : i' ≤ j' := by
    refine le_idx p (hci.1.trans hdab.length_le) ?_
    rw [htd, hfi, ← htw]
    have hp : (w b).take i <+: (w b).take j :=
      List.prefix_of_prefix_length_le (List.take_prefix i (w b)) (List.take_prefix j (w b))
        (by simp only [List.length_take]; omega)
    exact (hp.filter p).length_le
  refine ⟨i', j', hij', hci, hcj, ?_⟩
  rw [piece_filter p _ hij, piece_filter p _ hij', hfj, htd, hfi, htw]

end TetrominoDeposition.Ring.Exterior
