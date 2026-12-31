/- Le Chen. Two chances (row 4, unit 4F): the twin symmetry. Under duplication the word moved by L
reads as the word itself, up to swapping the letters of each duplicated pair. Under splitting the
letters missing I₀, moved by L, read as the letters missing I₁ of the twin-relabelled record. Book,
Chapter 17. -/
module

public import TetrominoDeposition.Ring.TwoChances.Levels

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Ring

open Graphical Confined Lift Crossing Exterior

namespace TwoChances

variable {L : ℕ} [NeZero L]

/-! ### Words built slot by slot -/

omit [NeZero L] in
lemma fillE_map {M : ℕ} (f : Letter M → Letter M) (E : Slot M → List (Letter M))
    (F : List (Letter M) → List (Letter M)) (p : Program M) (z : ℕ → Slot M) :
    (fillE E F p z).map f = fillE (fun s => (E s).map f) (fun w => (F w).map f) p z := by
  induction p generalizing z with
  | nil => rfl
  | cons o p ih => cases o <;> simp [fillE, ih]

omit [NeZero L] in
lemma fillE_TrEq {M : ℕ} (E E' : Slot M → List (Letter M))
    (F F' : List (Letter M) → List (Letter M)) (p : Program M) (z z' : ℕ → Slot M)
    (hE : ∀ k < p.countP Option.isNone, TrEq (E (z k)) (E' (z' k)))
    (hF : ∀ w, some w ∈ p → TrEq (F w) (F' w)) :
    TrEq (fillE E F p z) (fillE E' F' p z') := by
  induction p generalizing z z' with
  | nil => exact TrEq.refl _
  | cons o p ih =>
    cases o with
    | none =>
      simp only [fillE]
      exact TrEq.append (hE 0 (by simp))
        (ih _ _ (fun k hk => hE (k+1) (by simp; omega))
          (fun w hw => hF w (List.mem_cons_of_mem _ hw)))
    | some w =>
      simp only [fillE]
      exact TrEq.append (hF w List.mem_cons_self)
        (ih _ _ (fun k hk => hE k (by simpa using hk))
          (fun w hw => hF w (List.mem_cons_of_mem _ hw)))

omit [NeZero L] in
lemma missBelow_congr {u u' : List (Letter (2*L))} (h : TrEq u u') (hh : ℝ) :
    missBelow u hh ↔ missBelow u' hh :=
  ⟨fun hm x y q V ht hV => hm x y q V ((h x y q V).mpr ht) hV,
    fun hm x y q V ht hV => hm x y q V ((h x y q V).mp ht) hV⟩

/-- Every full path that misses the arc I₀ scores at most h. -/
def miss0 {L : ℕ} (u : List (Letter (2*L))) (h : ℝ) : Prop :=
  ∀ (x y q : ℤ) (V : Set ℤ), traceRing u x y q V → Disjoint V (arc L 0) → (q : ℝ) ≤ h

lemma upto_outside {r : Time} {D : List (Background (2*L))} (hs : Standing L r D) (T : Time) :
    fixedOutside (arcs L) T (upto D T) :=
  ⟨hs.out.1, hs.out.2.1.sublist List.filter_sublist, fun d hd =>
    ⟨by simpa [upto] using (List.mem_filter.mp hd).2,
      (hs.out.2.2 d (List.mem_filter.mp hd).1).2⟩⟩

/-! ### Moving by L -/

/-- The move by L, sending each letter to its duplicate. -/
def mv (L : ℕ) : Letter (2*L) → Letter (2*L) := moveBy (L : ℤ)

omit [NeZero L] in
lemma mv_eq (a : Letter (2*L)) : mv L a = duplicate a := by
  simp [mv, moveBy, duplicate, twin_add]

omit [NeZero L] in
lemma dup_dup (a : Letter (2*L)) : duplicate (duplicate a) = a := by
  simp [duplicate, twin_twin]

lemma swap_dup (hL : 2 ≤ L) (a : Letter (2*L)) (ha : isCell a.2) :
    TrEq ([a, duplicate a].map (mv L)) [a, duplicate a] := by
  have hd : isCell (duplicate a).2 := ha
  simp only [List.map_cons, List.map_nil, mv_eq, dup_dup]
  obtain ⟨h1, h2⟩ := far_dup hL a
  exact TrEq.swap hd ha h2 h1

omit [NeZero L] in
lemma move_back (u : List (Letter (2*L))) : (u.map (mv L)).map (moveBy (-(L : ℤ))) = u := by
  rw [List.map_map]
  conv_rhs => rw [← List.map_id u]
  apply List.map_congr_left
  intro a _
  simp [mv, moveBy]

omit [NeZero L] in
lemma arc_shift_one {V : Set ℤ} (h : Disjoint V (arc L 0)) :
    Disjoint ((· + (L : ℤ)) '' V) (arc L 1) := by
  rw [Set.disjoint_left]
  rintro _ ⟨z, hz, rfl⟩ h1
  exact Set.disjoint_left.mp h hz ((arc_add_one z).mpr h1)

omit [NeZero L] in
lemma arc_shift_zero {V : Set ℤ} (h : Disjoint V (arc L 1)) :
    Disjoint ((· + (-(L : ℤ))) '' V) (arc L 0) := by
  rw [Set.disjoint_left]
  rintro _ ⟨z, hz, rfl⟩ h0
  have := (arc_add_one (L := L) (z + -(L : ℤ))).mp h0
  simp only [neg_add_cancel_right] at this
  exact Set.disjoint_left.mp h hz this

omit [NeZero L] in
/-- A path missing I₀ becomes, moved by L, a path missing I₁ with the same score. -/
lemma miss0_iff_move (u : List (Letter (2*L))) (hh : ℝ) :
    miss0 u hh ↔ missBelow (u.map (mv L)) hh := by
  constructor
  · intro hm x y q V ht hV
    have ht' := trace_move (-(L : ℤ)) _ x y q V ht
    rw [move_back] at ht'
    exact hm _ _ q _ ht' (arc_shift_zero hV)
  · intro hm x y q V ht hV
    exact hm _ _ q _ (trace_move (L : ℤ) u x y q V ht) (arc_shift_one hV)

/-! ### Duplication: the twin symmetry -/

/-- The duplicated word moved by L has the traces of the word. -/
lemma fam_false_twin (hL : 2 ≤ L) {r : Time} {D : List (Background (2*L))} (hs : Standing L r D)
    (n : Counts) (b : Cell.Bits) (T : Time) :
    TrEq ((fam L D false n b T).map (mv L)) (fam L D false n b T) := by
  rw [fam, paired_eq, fillE_map]
  apply fillE_TrEq
  · intro k _
    have hc : isCell (letter (2*L) n b k).2 := ⟨_, rfl⟩
    simp only [slots]
    generalize letter (2*L) n b k = ℓ at hc
    obtain ⟨s, μ⟩ := ℓ
    by_cases ha : s ∈ arcs L
    · by_cases hlt : s.val < (twin s).val
      · have he : emit (arcs L) ((s, false), μ) = [(s, μ), duplicate (s, μ)] := by
          simp [emit, ha, hlt, duplicate]
        rw [he]
        exact swap_dup hL (s, μ) hc
      · simp only [emit, ha, hlt]
        simpa using TrEq.refl _
    · simp only [emit, ha]
      simpa using TrEq.refl _
  · intro w hw
    obtain ⟨d, hd, rfl⟩ := mem_program hw
    have hd' := (List.mem_filter.mp hd).1
    simp only [id, fixedGroup, hs.flags d hd', ite_true]
    exact swap_dup hL d.2.1 (hs.cells d hd')

/-- Under duplication a path missing I₀ yields, moved by L, a path of the
same word missing I₁ with the same score. -/
lemma dup_side (hL : 2 ≤ L) {r : Time} {D : List (Background (2*L))} (hs : Standing L r D)
    {n : Counts} {b : Cell.Bits} {T : Time} {x y q : ℤ} {V : Set ℤ}
    (ht : traceRing (fam L D false n b T) x y q V) (hV : Disjoint V (arc L 0)) :
    traceRing (fam L D false n b T) (x + L) (y + L) q ((· + (L : ℤ)) '' V) ∧
      Disjoint ((· + (L : ℤ)) '' V) (arc L 1) :=
  ⟨(fam_false_twin hL hs n b T _ _ _ _).mp (trace_move (L : ℤ) _ x y q V ht), arc_shift_one hV⟩

/-! ### Splitting: the twin relabelling -/

/-- The twin map on the sites, as a permutation. -/
def twinPerm (L : ℕ) [NeZero L] : Equiv.Perm (ZMod (2*L)) :=
  Function.Involutive.toPerm twin (twin_twin (L := L))

/-- A permutation of the lines acting on the sites as `twin`. -/
def twinLines (L : ℕ) [NeZero L] : Equiv.Perm ℤ := linePerm (2*L) twin (twin_twin (L := L))

lemma twinLines_val (i : ZMod (2*L)) :
    twinLines L ((i.val : ℕ) : ℤ) = (((twinPerm L i).val : ℕ) : ℤ) :=
  linePerm_val _ _ i

lemma twinPerm_symm (i : ZMod (2*L)) : (twinPerm L).symm i = twin i := by
  rw [Equiv.symm_apply_eq]
  exact (twin_twin i).symm

lemma filter_fixed {r : Time} {D : List (Background (2*L))} (hs : Standing L r D)
    {I : Set (ZMod (2*L))} (hI : ∀ i ∈ I, i ∈ arcs L) {d : Background (2*L)} (hd : d ∈ D) :
    (fixedGroup d).filter (keepOut I) = fixedGroup d := by
  rw [List.filter_eq_self]
  intro a ha
  have hout : d.2.1.1 ∉ arcs L := (hs.out.2.2 d hd).2
  have hout' : twin d.2.1.1 ∉ arcs L := fun h => hout ((arcs_twin _).mp h)
  simp only [keepOut, decide_eq_true_eq]
  rcases (mem_fixedGroup ha).1 with h | h
  · exact fun hi => hout (h ▸ hI _ hi)
  · exact fun hi => hout' (h ▸ hI _ hi)

omit [NeZero L] in
lemma I1_arcs {i : ZMod (2*L)} (h : i ∈ I1 L) : i ∈ arcs L := (mem_arcs i).mpr (Or.inr h)

/-- The letters missing I₀, moved by L, have the traces of the letters
missing I₁ for the twin-relabelled record. -/
lemma fam_true_twin (hL : 2 ≤ L) {r : Time} {D : List (Background (2*L))} (hs : Standing L r D)
    {n : Counts} (hn : regular n) (b : Cell.Bits) (T : Time) :
    TrEq (((fam L D true n b T).filter (keepOut (I0 L))).map (mv L))
      ((fam L D true (reCounts (twinLines L) n) (reBits (twinLines L) b) T).filter
        (keepOut (I1 L))) := by
  have hs' : sites (2*L) (reCounts (twinLines L) n) = fun i => sites (2*L) n (twinPerm L i) :=
    sites_perm _ _ twinLines_val n
  have ht : total (sites (2*L) (reCounts (twinLines L) n)) = total (sites (2*L) n) := by
    rw [hs']; funext t; exact total_perm _ _ t
  rw [fam, fam, paired_eq, paired_eq, filter_fillE, filter_fillE, fillE_map, ht]
  apply fillE_TrEq
  · intro k hk
    rw [program_slots (upto_outside hs T) hn] at hk
    have hl := letter_perm (twinLines L) (twinPerm L) twinLines_val n b k (fun j hj =>
      anchor_perm_regular (twinLines L) (twinPerm L) twinLines_val hn T j (lt_of_le_of_lt hj hk))
    simp only [slots, hl, twinPerm_symm]
    rw [emit_true_zero, emit_true, twin_I0]
    split_ifs
    · simp only [List.map_cons, List.map_nil, mv_eq, duplicate]
      exact TrEq.refl _
    · exact TrEq.refl _
  · intro w hw
    obtain ⟨d, hd, rfl⟩ := mem_program hw
    have hd' := (List.mem_filter.mp hd).1
    simp only [id]
    rw [filter_fixed hs (fun i hi => I0_arcs hi) hd', filter_fixed hs (fun i hi => I1_arcs hi) hd']
    simp only [fixedGroup, hs.flags d hd', ite_true]
    exact swap_dup hL d.2.1 (hs.cells d hd')

lemma miss0_filter {u : List (Letter (2*L))} (hc : ∀ a ∈ u, isCell a.2) (h : ℝ) :
    miss0 u h ↔ miss0 (u.filter (keepOut (I0 L))) h := by
  have hf : u.filter (keepOut (I0 L)) =
      u.filter (fun a => @decide (a.1 ∉ I0 L) (Classical.propDecidable _)) :=
    List.filter_congr fun a _ => by unfold keepOut; exact decide_eq_decide.mpr Iff.rfl
  have key : ∀ {x y q : ℤ} {V : Set ℤ}, Disjoint V (arc L 0) →
      (traceRing u x y q V ↔ traceRing (u.filter (keepOut (I0 L))) x y q V) := by
    intro x y q V hV
    rw [hf]
    exact trace_filter (fun i => i ∉ I0 L) u (fun a ha _ => hc a ha)
      (fun z hz hz0 => hV.notMem_of_mem_left hz ((mem_I0 z).mp hz0))
  constructor
  · intro hm x y q V ht hV
    exact hm x y q V ((key hV).mpr ht) hV
  · intro hm x y q V ht hV
    exact hm x y q V ((key hV).mp ht) hV

/-- Under splitting, missing I₀ for a record is missing I₁ for its twin relabelling. -/
lemma miss0_twin (hL : 2 ≤ L) {r : Time} {D : List (Background (2*L))} (hs : Standing L r D)
    {n : Counts} (hn : regular n) (b : Cell.Bits) (T : Time) (hh : ℝ) :
    miss0 (fam L D true n b T) hh ↔
      missBelow (fam L D true (reCounts (twinLines L) n) (reBits (twinLines L) b) T) hh := by
  rw [miss0_filter (fam_cells hs true n b T), miss0_iff_move,
    missBelow_congr (fam_true_twin hL hs hn b T),
    ← missBelow_filter (fam_cells hs true _ _ T)]

end TwoChances

end TetrominoDeposition.Ring
