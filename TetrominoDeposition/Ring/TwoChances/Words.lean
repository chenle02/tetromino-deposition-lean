/-
Le Chen. Two chances (row 4, unit 4F): words assembled from programs, and traces under
filtering, shifting and swapping duplicated pairs. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.TwoChances.Target
public import TetrominoDeposition.Ring.Cut
public import TetrominoDeposition.Ring.Crossing.Visits

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Ring

open Graphical Confined Lift Crossing Exterior

namespace TwoChances

variable {M : ℕ}

/-! ### Programs filled with arbitrary emissions -/

/-- `fill` with an arbitrary emission for proposals and map for fixed groups. -/
def fillE (E : Slot M → List (Letter M)) (F : List (Letter M) → List (Letter M)) :
    Program M → (ℕ → Slot M) → List (Letter M)
  | [], _ => []
  | some w :: ps, z => F w ++ fillE E F ps z
  | none :: ps, z => E (z 0) ++ fillE E F ps (fun k => z (k+1))

lemma fill_eq [NeZero M] (A : Set (ZMod M)) (p : Program M) (z : ℕ → Slot M) :
    fill A p z = fillE (emit A) id p z := by
  induction p generalizing z with
  | nil => rfl
  | cons o p ih => cases o <;> simp [fill, fillE, ih]

lemma filter_fillE (q : Letter M → Bool) (E : Slot M → List (Letter M))
    (F : List (Letter M) → List (Letter M)) (p : Program M) (z : ℕ → Slot M) :
    (fillE E F p z).filter q = fillE (fun s => (E s).filter q) (fun w => (F w).filter q) p z := by
  induction p generalizing z with
  | nil => rfl
  | cons o p ih => cases o <;> simp [fillE, ih]

lemma fillE_congr (E E' : Slot M → List (Letter M)) (F : List (Letter M) → List (Letter M))
    (p : Program M) (z z' : ℕ → Slot M) (h : ∀ k, E (z k) = E' (z' k)) :
    fillE E F p z = fillE E' F p z' := by
  induction p generalizing z z' with
  | nil => rfl
  | cons o p ih =>
    cases o with
    | none => simp only [fillE, h 0, ih _ _ (fun k => h (k+1))]
    | some w => simp only [fillE, ih _ _ h]

lemma fillE_replicate (E : Slot M → List (Letter M)) (F : List (Letter M) → List (Letter M))
    (m : ℕ) (rest : Program M) (z : ℕ → Slot M) :
    fillE E F (List.replicate m none ++ rest) z =
      (List.range m).flatMap (fun k => E (z k)) ++ fillE E F rest (fun k => z (m + k)) := by
  induction m generalizing z with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append, fillE, ih, List.range_succ_eq_map]
    simp only [List.flatMap_cons, List.flatMap_map, List.append_assoc]
    congr 3
    funext k
    congr 1
    omega

/-- With no emission, only the fixed groups remain. -/
lemma fillE_nil_emit (F : List (Letter M) → List (Letter M)) (K : Time → ℕ) (T : Time) (j : ℕ)
    (D : List (Background M)) (z : ℕ → Slot M) :
    fillE (fun _ => []) F (program K T j D) z = D.flatMap (fun d => F (fixedGroup d)) := by
  induction D generalizing j z with
  | nil =>
    rw [program, ← List.append_nil (List.replicate _ none), fillE_replicate]
    simp [fillE]
  | cons d D ih =>
    rw [program, fillE_replicate, fillE, ih]
    simp

/-- Ignoring the fixed groups, the proposals are emitted in order. -/
lemma fillE_nil_fixed (E : Slot M → List (Letter M)) (p : Program M) (z : ℕ → Slot M) :
    fillE E (fun _ => []) p z = (List.range (p.countP Option.isNone)).flatMap (fun k => E (z k)) := by
  induction p generalizing z with
  | nil => simp [fillE]
  | cons o p ih =>
    cases o with
    | none =>
      rw [fillE, ih, List.countP_cons_of_pos (by rfl), List.range_succ_eq_map]
      simp [List.flatMap_map]
    | some w =>
      rw [fillE, ih, List.countP_cons_of_neg (by simp)]
      simp

/-! ### Assembling a word from its proposal prefixes -/

/-- The proposals emitted by time t form `P t`; the fixed groups are inserted
after the proposals counted at their times. -/
def asm {α : Type*} (P : Time → List α) (G : Background M → List α) (T : Time) :
    List (Background M) → ℕ → List α
  | [], k => (P T).drop k
  | d :: D, k => (P d.1).drop k ++ G d ++ asm P G T D (P d.1).length

lemma flatMap_range_add {α : Type*} (f : ℕ → List α) (j m : ℕ) :
    (List.range (j + m)).flatMap f =
      (List.range j).flatMap f ++ (List.range m).flatMap (fun k => f (j + k)) := by
  rw [List.range_add, List.flatMap_append, List.flatMap_map]

lemma fillE_program (E : Slot M → List (Letter M)) (F : List (Letter M) → List (Letter M))
    (K : Time → ℕ) (hK : Monotone K) (T : Time) (z : ℕ → Slot M) :
    ∀ (D : List (Background M)) (j : ℕ), D.Pairwise (fun d e => d.1 < e.1) →
      (∀ d ∈ D, d.1 ≤ T) → (∀ d ∈ D, j ≤ K d.1) → j ≤ K T →
      fillE E F (program K T j D) (fun k => z (j + k)) =
        asm (fun t => (List.range (K t)).flatMap (fun k => E (z k))) (fun d => F (fixedGroup d))
          T D ((List.range j).flatMap (fun k => E (z k))).length := by
  intro D
  induction D with
  | nil =>
    intro j _ _ _ hj
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hj
    simp only [program, asm, hm, Nat.add_sub_cancel_left]
    rw [← List.append_nil (List.replicate m none), fillE_replicate, flatMap_range_add]
    simp [fillE]
  | cons d D ih =>
    intro j ho ht hj hjT
    obtain ⟨h₁, h₂⟩ := List.pairwise_cons.mp ho
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (hj d List.mem_cons_self)
    simp only [program, asm]
    rw [fillE_replicate, hm, Nat.add_sub_cancel_left, fillE]
    have e : (fun k => z (j + (m + k))) = fun k => z (j + m + k) := by
      funext k; congr 1; omega
    rw [e, ih (j + m) h₂ (fun e he => ht e (List.mem_cons_of_mem _ he))
      (fun e he => hm ▸ hK (h₁ e he).le) (hm ▸ hK (ht d List.mem_cons_self)),
      flatMap_range_add]
    simp [List.append_assoc]

/-! ### Traces -/

/-- Two words with the same traces. -/
def TrEq (u u' : List (Letter M)) : Prop :=
  ∀ x y q V, traceRing u x y q V ↔ traceRing u' x y q V

lemma TrEq.refl (u : List (Letter M)) : TrEq u u := fun _ _ _ _ => Iff.rfl

lemma TrEq.symm {u u' : List (Letter M)} (h : TrEq u u') : TrEq u' u :=
  fun x y q V => (h x y q V).symm

lemma TrEq.trans {u u' u'' : List (Letter M)} (h : TrEq u u') (h' : TrEq u' u'') : TrEq u u'' :=
  fun x y q V => (h x y q V).trans (h' x y q V)

lemma walk_last {u : List (Letter M)} {x y q : ℤ} {zs : List ℤ} (h : Walk u x zs y q) :
    y ∈ x :: zs := by
  induction u generalizing x zs q with
  | nil => rw [Walk] at h; obtain ⟨rfl, rfl, -⟩ := h; simp
  | cons a u ih =>
    rw [Walk] at h
    obtain ⟨z, r, v, rfl, -, hp⟩ := h
    exact List.mem_cons_of_mem _ (ih hp)

/-- A trace on u ++ w reads w first and then u, from the lift at the cut. -/
lemma trace_append_iff (u w : List (Letter M)) (x y q : ℤ) (V : Set ℤ) :
    traceRing (u ++ w) x y q V ↔
      ∃ z q₁ q₂ U W, traceRing w x z q₂ U ∧ traceRing u z y q₁ W ∧ q = q₁ + q₂ ∧ V = U ∪ W := by
  simp only [traceRing, List.reverse_append]
  constructor
  · rintro ⟨zs, hw, rfl⟩
    obtain ⟨z, l, e, a, d, h1, h2, rfl, rfl⟩ := (walk_append_iff _ _ _ _ _ _).mp hw
    refine ⟨z, a, d, _, _, ⟨l, h1, rfl⟩, ⟨e, h2, rfl⟩, by ring, ?_⟩
    have hz := walk_last h1
    ext t
    simp only [seen, mem_ofPred_eq, mem_union, List.mem_cons, List.mem_append]
    constructor
    · rintro (h | h | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr h)
    · rintro ((h | h) | (h | h))
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · have : t = x ∨ t ∈ l := by simpa [h] using hz
        exact this.elim Or.inl (fun h => Or.inr (Or.inl h))
      · exact Or.inr (Or.inr h)
  · rintro ⟨z, q₁, q₂, U, W, ⟨l, h1, rfl⟩, ⟨e, h2, rfl⟩, rfl, rfl⟩
    refine ⟨l ++ e, (walk_append_iff _ _ _ _ _ _).mpr ⟨z, l, e, q₁, q₂, h1, h2, rfl, by ring⟩, ?_⟩
    have hz := walk_last h1
    ext t
    simp only [seen, mem_ofPred_eq, mem_union, List.mem_cons, List.mem_append]
    constructor
    · rintro ((h | h) | (h | h))
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · have : t = x ∨ t ∈ l := by simpa [h] using hz
        exact this.elim Or.inl (fun h => Or.inr (Or.inl h))
      · exact Or.inr (Or.inr h)
    · rintro (h | h | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr h)

lemma TrEq.append {u u' w w' : List (Letter M)} (hu : TrEq u u') (hw : TrEq w w') :
    TrEq (u ++ w) (u' ++ w') := by
  intro x y q V
  rw [trace_append_iff, trace_append_iff]
  constructor
  · rintro ⟨z, q₁, q₂, U, W, h1, h2, h3, h4⟩
    exact ⟨z, q₁, q₂, U, W, (hw _ _ _ _).mp h1, (hu _ _ _ _).mp h2, h3, h4⟩
  · rintro ⟨z, q₁, q₂, U, W, h1, h2, h3, h4⟩
    exact ⟨z, q₁, q₂, U, W, (hw _ _ _ _).mpr h1, (hu _ _ _ _).mpr h2, h3, h4⟩

lemma TrEq.flatMap {β : Type*} (l : List β) (f g : β → List (Letter M))
    (h : ∀ b ∈ l, TrEq (f b) (g b)) : TrEq (l.flatMap f) (l.flatMap g) := by
  induction l with
  | nil => exact TrEq.refl _
  | cons b l ih =>
    simp only [List.flatMap_cons]
    exact (h b List.mem_cons_self).append (ih fun c hc => h c (List.mem_cons_of_mem _ hc))

/-- A one-cell letter away from the lift leaves the lift and reward unchanged. -/
lemma edge_miss {a : Letter M} (hc : isCell a.2) {x z r : ℤ} (h : a.1 ≠ (x : ZMod M)) :
    Edge a x z r ↔ z = x ∧ r = 0 := by
  obtain ⟨e, he⟩ := hc
  rcases a with ⟨i, g⟩
  dsimp only at he h
  subst he
  constructor
  · rintro (⟨j, hj, hj', -⟩ | ⟨-, h1, h2⟩)
    · rw [(Cell.cell_data e).1, Finset.mem_singleton] at hj
      subst hj
      exact (h (by simpa using hj')).elim
    · exact ⟨h1, h2⟩
  · rintro ⟨rfl, rfl⟩
    refine Or.inr ⟨fun j hj => ?_, rfl, rfl⟩
    rw [(Cell.cell_data e).1, Finset.mem_singleton] at hj
    subst hj
    simpa using h

lemma trace_two (a b : Letter M) (x y q : ℤ) (V : Set ℤ) :
    traceRing [a, b] x y q V ↔
      ∃ z r r', Edge b x z r ∧ Edge a z y r' ∧ q = r + r' ∧ V = {x, z, y} := by
  simp only [traceRing, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, Walk]
  constructor
  · rintro ⟨_, ⟨z, r, _, rfl, hb, z', r', _, rfl, ha, rfl, rfl, hq⟩, rfl⟩
    refine ⟨z, r, r', hb, ha, by omega, ?_⟩
    ext t; simp [seen]
  · rintro ⟨z, r, r', hb, ha, rfl, rfl⟩
    refine ⟨[z, y], ⟨z, r, [y], rfl, hb, y, r', [], rfl, ha, rfl, rfl, by omega⟩, ?_⟩
    ext t; simp [seen]

/-- Two one-cell letters whose sites are never within one step commute. -/
def Far (a b : Letter M) : Prop :=
  ∀ x z : ℤ, |x - z| ≤ 1 → a.1 = (x : ZMod M) → b.1 = (z : ZMod M) → False

lemma trace_two_swap {a b : Letter M} (ha : isCell a.2) (hb : isCell b.2) (hab : Far a b)
    (hba : Far b a) {x y q : ℤ} {V : Set ℤ} (h : traceRing [a, b] x y q V) :
    traceRing [b, a] x y q V := by
  rw [trace_two] at h ⊢
  obtain ⟨z, r, r', hbe, hae, rfl, rfl⟩ := h
  by_cases hx : b.1 = (x : ZMod M)
  · have hs := Crossing.edge_step hb hbe
    have hz : a.1 ≠ (z : ZMod M) := fun h => hba x z hs hx h
    obtain ⟨rfl, rfl⟩ := (edge_miss ha hz).mp hae
    have hx' : a.1 ≠ (x : ZMod M) := fun h => hab x x (by simp) h hx
    refine ⟨x, 0, r, (edge_miss ha hx').mpr ⟨rfl, rfl⟩, hbe, by ring, ?_⟩
    ext t; simp
  · obtain ⟨hzx, rfl⟩ := (edge_miss hb hx).mp hbe
    subst z
    by_cases hxa : a.1 = (x : ZMod M)
    · have hs := Crossing.edge_step ha hae
      have hy : b.1 ≠ (y : ZMod M) := fun h => hab x y hs hxa h
      refine ⟨y, r', 0, hae, (edge_miss hb hy).mpr ⟨rfl, rfl⟩, by ring, ?_⟩
      ext t; simp
    · obtain ⟨hyx, rfl⟩ := (edge_miss ha hxa).mp hae
      subst y
      exact ⟨x, 0, 0, (edge_miss ha hxa).mpr ⟨rfl, rfl⟩, (edge_miss hb hx).mpr ⟨rfl, rfl⟩,
        by ring, rfl⟩

lemma TrEq.swap {a b : Letter M} (ha : isCell a.2) (hb : isCell b.2) (hab : Far a b)
    (hba : Far b a) : TrEq [a, b] [b, a] :=
  fun _ _ _ _ => ⟨trace_two_swap ha hb hab hba, trace_two_swap hb ha hba hab⟩

/-! ### Filtering letters away from the visited residues -/

open scoped Classical in
/-- Letters at residues that a trace never visits may be removed. -/
lemma trace_filter (R : ZMod M → Prop) (u : List (Letter M))
    (hc : ∀ a ∈ u, ¬ R a.1 → isCell a.2) {x y q : ℤ} {V : Set ℤ}
    (hV : ∀ z ∈ V, R (z : ZMod M)) :
    traceRing u x y q V ↔ traceRing (u.filter fun a => decide (R a.1)) x y q V := by
  induction u using List.reverseRecOn generalizing x y q V with
  | nil => simp
  | append_singleton u a ih =>
    have hcu : ∀ b ∈ u, ¬ R b.1 → isCell b.2 := fun b hb => hc b (List.mem_append_left _ hb)
    by_cases ha : R a.1
    · have hp : (u ++ [a]).filter (fun a => decide (R a.1)) =
          u.filter (fun a => decide (R a.1)) ++ [a] := by
        simp [List.filter_append, ha]
      rw [hp, trace_append, trace_append]
      constructor
      · rintro ⟨z, r, U, hE, ht, rfl⟩
        exact ⟨z, r, U, hE, (ih hcu (fun l hl => hV l (mem_insert_of_mem _ hl))).mp ht, rfl⟩
      · rintro ⟨z, r, U, hE, ht, rfl⟩
        exact ⟨z, r, U, hE, (ih hcu (fun l hl => hV l (mem_insert_of_mem _ hl))).mpr ht, rfl⟩
    · have hp : (u ++ [a]).filter (fun a => decide (R a.1)) = u.filter (fun a => decide (R a.1)) := by
        simp [List.filter_append, ha]
      rw [hp]
      obtain ⟨e, he⟩ := hc a (by simp) ha
      rcases a with ⟨i, g⟩
      dsimp only at he ha
      subst he
      constructor
      · intro h
        have hne : i ≠ (x : ZMod M) := fun h' => ha (h' ▸ hV x h.mem)
        exact (ih hcu hV).mp ((trace_skip hne e).mp h)
      · intro h
        have hne : i ≠ (x : ZMod M) := fun h' => ha (h' ▸ hV x h.mem)
        exact (trace_skip hne e).mpr ((ih hcu hV).mpr h)

/-! ### Shifting all lifts -/

/-- Move every letter by d sites. -/
def moveBy (d : ℤ) (a : Letter M) : Letter M := (a.1 + (d : ZMod M), a.2)

lemma edge_move (d : ℤ) (a : Letter M) (x z r : ℤ) :
    Edge (moveBy d a) (x + d) (z + d) r ↔ Edge a x z r := by
  simp only [Edge, moveBy, Int.cast_add]
  constructor
  · rintro (⟨j, hj, hj', c, hc, hz, hr⟩ | ⟨h1, h2, h3⟩)
    · refine Or.inl ⟨j, hj, ?_, c, hc, by omega, hr⟩
      linear_combination hj'
    · refine Or.inr ⟨fun j hj h => h1 j hj ?_, by omega, h3⟩
      rw [← h]; ring
  · rintro (⟨j, hj, hj', c, hc, hz, hr⟩ | ⟨h1, h2, h3⟩)
    · refine Or.inl ⟨j, hj, ?_, c, hc, by omega, hr⟩
      rw [← hj']; ring
    · refine Or.inr ⟨fun j hj h => h1 j hj ?_, by omega, h3⟩
      linear_combination h

lemma walk_move (d : ℤ) (u : List (Letter M)) (x y q : ℤ) (zs : List ℤ) :
    Walk (u.map (moveBy d)) (x + d) (zs.map (· + d)) (y + d) q ↔ Walk u x zs y q := by
  induction u generalizing x zs q with
  | nil =>
    cases zs <;> simp [Walk]
  | cons a u ih =>
    simp only [List.map_cons, Walk]
    constructor
    · rintro ⟨z, r, v, hz, he, hw⟩
      cases zs with
      | nil => simp at hz
      | cons z' zs =>
        simp only [List.map_cons, List.cons.injEq] at hz
        obtain ⟨rfl, rfl⟩ := hz
        exact ⟨z', r, zs, rfl, (edge_move d a x z' r).mp he, (ih _ _ _).mp hw⟩
    · rintro ⟨z, r, v, rfl, he, hw⟩
      exact ⟨z + d, r, v.map (· + d), rfl, (edge_move d a x z r).mpr he, (ih _ _ _).mpr hw⟩

lemma trace_move (d : ℤ) (u : List (Letter M)) (x y q : ℤ) (V : Set ℤ) :
    traceRing u x y q V → traceRing (u.map (moveBy d)) (x + d) (y + d) q ((· + d) '' V) := by
  rintro ⟨zs, hw, rfl⟩
  refine ⟨zs.map (· + d), ?_, ?_⟩
  · rw [← List.map_reverse]
    exact (walk_move d u.reverse x y q zs).mpr hw
  · ext t
    simp only [seen, mem_image, mem_ofPred_eq, List.mem_cons, List.mem_map]
    constructor
    · rintro ⟨a, (h | h), h'⟩
      · exact Or.inl (by rw [← h', h])
      · exact Or.inr ⟨a, h, h'⟩
    · rintro (h | ⟨a, ha, h'⟩)
      · exact ⟨x, Or.inl rfl, h.symm⟩
      · exact ⟨a, Or.inr ha, h'⟩

/-! ### Wins and traces -/

lemma wins_iff (f g : Surface M) (s : ℝ) (w : List (Letter M)) :
    wins none f g s w ↔ ∃ x y q V, traceRing w x y q V ∧ s < f x + (q : ℝ) + g y := by
  constructor
  · rintro ⟨x, p, hp, -, hs⟩
    exact ⟨x, p.2.1, p.2.2, _, ⟨p.1, hp, rfl⟩, hs⟩
  · rintro ⟨x, y, q, V, ⟨zs, hw, -⟩, hs⟩
    exact ⟨x, (zs, y, q), hw, trivial, hs⟩

end TwoChances

end TetrominoDeposition.Ring
