/-
Le Chen. The first switch as an event on the ordinary box rows. Adapted from
Cell.IncrementPricesEvent for unit move reward. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Lower.First
public import TetrominoDeposition.Cell.IncrementPricesEvent

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TetrominoDeposition.Sh.Lower

open Graphical
open Cell (Bits)
open Cell.Competition (Letter Split schedule letters letters_split schedule_congr
  stamp_congr letters_congr marks_set stamp_meas schedule_set BoxRows fill fill_meas)
open scoped Classical

variable {n n' : Counts} {B B' : Bits} {r s t Δ : Time} {y a k : ℤ}
  {Λ : Finset ℤ} {q : ℕ}

def flatTie (y a : ℤ) (W : List Letter) : Prop :=
  W.foldr (MoveSearch.readRow 1) (fun j => 0*(j:ℝ)) 0 = W.foldr (MoveSearch.readRow 1) (fun j => 0*(j:ℝ)) y + a

/-- At a tie of price a the launch p.2.1 makes the first change of colour, at a
time after r. -/
def isTurn (Λ : Finset ℤ) (y a : ℤ) (r t : Time) (n : Counts) (B : Bits) (p : Split) : Prop :=
  schedule n Λ 0 t (p.1 ++ p.2.1::p.2.2) ∧
  (turned y a (letters B p.1) (p.2.1.1,B p.2.1) (letters B p.2.2) ∧
    flatTie y a (letters B p.1 ++ (p.2.1.1,B p.2.1)::letters B p.2.2)) ∧
  r < stamp n t p.2.1

/-- The last left site just after the change. -/
def turnCut (y a : ℤ) (B : Bits) (p : Split) : ℤ :=
  (contest y (a:ℝ) (letters B p.1 ++ [(p.2.1.1,B p.2.1)])).cut

/-- Another ordinary launch at one of the two boundary sites within Δ. -/
def shortWait (y a : ℤ) (Δ t : Time) (n : Counts) (B : Bits) (p : Split) : Prop :=
  ∃ w ∈ p.2.2, (w.1 = turnCut y a B p ∨ w.1 = turnCut y a B p + 1) ∧
    stamp n t p.2.1 - Δ < stamp n t w

/-- A box has at most one such change. -/
lemma isTurn.unique (_hy : 1 ≤ y) {p p' : Split} (h : isTurn Λ y a r t n B p)
    (h' : isTurn Λ y a r t n B p') : p = p' := by
  have e := h.1.unique h'.1
  have el := congrArg (letters B) e
  rw [letters_split, letters_split] at el
  obtain ⟨e₁,_,_⟩ := turn_unique h.2.1.1 h'.2.1.1 el
  have hl : p.1.length = p'.1.length := by
    have := congrArg List.length e₁
    simpa only [letters, List.length_map] using this
  obtain ⟨g₁,g₂⟩ := List.append_inj e hl
  obtain ⟨g₃,g₄⟩ := List.cons.inj g₂
  exact Prod.ext g₁ (Prod.ext g₃ g₄)

lemma isTurn.sites {p : Split} (h : isTurn Λ y a r t n B p) :
    (∀ k ∈ p.1, k.1 ∈ Λ) ∧ p.2.1.1 ∈ Λ ∧ ∀ k ∈ p.2.2, k.1 ∈ Λ :=
  ⟨fun k hk => ((h.1.1 k).1 (List.mem_append_left _ hk)).1,
    ((h.1.1 _).1 (List.mem_append_right _ List.mem_cons_self)).1,
    fun k hk => ((h.1.1 k).1 (List.mem_append_right _ (List.mem_cons_of_mem _ hk))).1⟩

/-- Only the rows of the box are read. -/
lemma isTurn.congr (hn : ∀ i ∈ Λ, n i = n' i) (hB : ∀ k : Key, k.1 ∈ Λ → B k = B' k)
    {p : Split} (h : isTurn Λ y a r t n B p) :
    isTurn Λ y a r t n' B' p ∧ turnCut y a B p = turnCut y a B' p := by
  obtain ⟨h₁,h₂,h₃⟩ := h.sites
  have e₁ := letters_congr (B:=B) (B':=B') fun k hk => hB k (h₁ k hk)
  have e₂ := hB _ h₂
  have e₃ := letters_congr (B:=B) (B':=B') fun k hk => hB k (h₃ k hk)
  refine ⟨⟨schedule_congr hn h.1,?_,?_⟩,?_⟩
  · rw [← e₁, ← e₂, ← e₃]; exact h.2.1
  · rw [← stamp_congr (hn _ h₂)]; exact h.2.2
  · rw [turnCut, turnCut, e₁, e₂]

/-! ### Measurability -/
lemma isTurn_set (Λ : Finset ℤ) (y a : ℤ) (r t : Time) (p : Split) :
    MeasurableSet {x : Counts × Bits | isTurn Λ y a r t x.1 x.2 p} :=
  (measurable_fst (schedule_set Λ t _)).inter
    ((measurable_snd (marks_set p fun U e V => turned y a U (p.2.1.1,e) V ∧
      flatTie y a (U ++ (p.2.1.1,e)::V))).inter
      (measurableSet_lt measurable_const ((stamp_meas t p.2.1).comp measurable_fst)))

lemma shortWait_set (y a : ℤ) (Δ t : Time) (p : Split) :
    MeasurableSet {x : Counts × Bits | shortWait y a Δ t x.1 x.2 p} := by
  have e : {x : Counts × Bits | shortWait y a Δ t x.1 x.2 p} =
      ⋃ w : {w : Key // w ∈ p.2.2},
        {x | w.1.1 = turnCut y a x.2 p ∨ w.1.1 = turnCut y a x.2 p + 1} ∩
          {x | stamp x.1 t p.2.1 - Δ < stamp x.1 t w.1} := by
    ext x
    simp only [shortWait, mem_ofPred_eq, mem_iUnion, mem_inter_iff, Subtype.exists, exists_prop]
  rw [e]
  refine MeasurableSet.iUnion fun w => MeasurableSet.inter ?_ ?_
  · exact measurable_snd (marks_set p fun U e _ =>
      w.1.1 = (contest y (a:ℝ) (U ++ [(p.2.1.1,e)])).cut ∨
        w.1.1 = (contest y (a:ℝ) (U ++ [(p.2.1.1,e)])).cut + 1)
  · exact measurableSet_lt (((stamp_meas t _).comp measurable_fst).sub_const Δ)
      ((stamp_meas t _).comp measurable_fst)

/-! ### Reading the box rows -/
/-- A tie at price a, and the first change of colour after r. -/
def turnSet (q : ℕ) (y a : ℤ) (r t : Time) : Set (BoxRows q) :=
  {x | ∃ p, isTurn (Finset.Icc (-q : ℤ) q) y a r t (fill x).1 (fill x).2 p}

/-- The same, with a short wait at the change. -/
def shortSet (q : ℕ) (y a : ℤ) (Δ r t : Time) : Set (BoxRows q) :=
  {x | ∃ p, isTurn (Finset.Icc (-q : ℤ) q) y a r t (fill x).1 (fill x).2 p ∧
    shortWait y a Δ t (fill x).1 (fill x).2 p}

/-- The event paid for: tie, early change, no short wait. -/
def waitSet (q : ℕ) (y a : ℤ) (Δ r t : Time) : Set (BoxRows q) :=
  turnSet q y a r t \ shortSet q y a Δ r t

/-- The time of the change; zero if there is none. -/
def turnTime (q : ℕ) (y a : ℤ) (r t : Time) (x : BoxRows q) : Time :=
  if h : ∃ p, isTurn (Finset.Icc (-q : ℤ) q) y a r t (fill x).1 (fill x).2 p then
    stamp (fill x).1 t h.choose.2.1 else 0

lemma turnTime_eq (hy : 1 ≤ y) {x : BoxRows q} {p : Split}
    (h : isTurn (Finset.Icc (-q : ℤ) q) y a r t (fill x).1 (fill x).2 p) :
    turnTime q y a r t x = stamp (fill x).1 t p.2.1 := by
  have hx : ∃ p, isTurn (Finset.Icc (-q : ℤ) q) y a r t (fill x).1 (fill x).2 p := ⟨p,h⟩
  rw [turnTime, dite_eq_left hx, hx.choose_spec.unique hy h]

lemma turnSet_meas (q : ℕ) (y a : ℤ) (r t : Time) : MeasurableSet (turnSet q y a r t) := by
  simp only [turnSet, ofPred_exists]
  exact MeasurableSet.iUnion fun p => fill_meas (isTurn_set _ y a r t p)

lemma shortSet_meas (q : ℕ) (y a : ℤ) (Δ r t : Time) : MeasurableSet (shortSet q y a Δ r t) := by
  simp only [shortSet, ofPred_exists]
  exact MeasurableSet.iUnion fun p =>
    fill_meas ((isTurn_set _ y a r t p).inter (shortWait_set y a Δ t p))

lemma waitSet_meas (q : ℕ) (y a : ℤ) (Δ r t : Time) : MeasurableSet (waitSet q y a Δ r t) :=
  (turnSet_meas q y a r t).diff (shortSet_meas q y a Δ r t)

lemma turnTime_meas (hy : 1 ≤ y) (q : ℕ) (a : ℤ) (r t : Time) :
    Measurable (turnTime q y a r t) := by
  intro C hC
  have e : turnTime q y a r t ⁻¹' C =
      (⋃ p : Split, fill ⁻¹' ({x | isTurn (Finset.Icc (-q : ℤ) q) y a r t x.1 x.2 p} ∩
        {x | stamp x.1 t p.2.1 ∈ C})) ∪ ((turnSet q y a r t)ᶜ ∩ {_x | (0:Time) ∈ C}) := by
    ext x
    simp only [mem_preimage, mem_union, mem_iUnion, mem_inter_iff, mem_ofPred_eq, mem_compl_iff]
    by_cases hx : x ∈ turnSet q y a r t
    · obtain ⟨p,hp⟩ := hx
      rw [turnTime_eq hy hp]
      constructor
      · exact fun h => Or.inl ⟨p,hp,h⟩
      · rintro (⟨p',hp',h⟩|h)
        · rwa [hp.unique hy hp']
        · exact absurd ⟨p,hp⟩ h.1
    · have h0 : turnTime q y a r t x = 0 := dite_eq_right hx
      rw [h0]
      constructor
      · exact fun h => Or.inr ⟨hx,h⟩
      · rintro (⟨p',hp',_⟩|h)
        · exact absurd ⟨p',hp'⟩ hx
        · exact h.2
  rw [e]
  exact (MeasurableSet.iUnion fun p => fill_meas ((isTurn_set _ y a r t p).inter
    (((stamp_meas t p.2.1).comp measurable_fst) hC))).union
      ((turnSet_meas q y a r t).compl.inter (MeasurableSet.const _))

lemma turnTime_late (hy : 1 ≤ y) {x : BoxRows q} (hx : x ∈ turnSet q y a r t) :
    r < turnTime q y a r t x := by
  obtain ⟨p,hp⟩ := hx
  rw [turnTime_eq hy hp]
  exact hp.2.2

end TetrominoDeposition.Sh.Lower
