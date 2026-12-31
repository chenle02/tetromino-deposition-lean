/-
Le Chen. The wait count, part 2c: the first change of colour read from the ordinary rows of a
box, its time, and the event of a tie with an early change and no short wait. Book, Chapter
15.
-/
module

public import TetrominoDeposition.Cell.IncrementPricesPay

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

open IncrementPrices
open scoped Classical Topology

variable {n n' : Counts} {B B' : Bits} {r s t Δ : Time} {y a k : ℤ}
  {Λ : Finset ℤ} {J K : List Key} {z : Key} {q : ℕ}

/-! ### Schedules -/

lemma stamp_congr (h : n z.1 = n' z.1) (t : Time) : stamp n t z = stamp n' t z := by
  simp only [stamp, arrival, h]

lemma schedule_congr (h : ∀ i ∈ Λ, n i = n' i) (hJ : schedule n Λ s t J) :
    schedule n' Λ s t J := by
  refine ⟨fun z => ?_,hJ.2.imp_of_mem fun hz hw hlt => ?_⟩
  · rw [hJ.1 z]
    refine and_congr_right fun hz => ?_
    rw [h _ hz]
  · rwa [← stamp_congr (h _ ((hJ.1 _).1 hz).1), ← stamp_congr (h _ ((hJ.1 _).1 hw).1)]

/-- Launches after r, then launches up to r. -/
lemma schedule_join (hn : regular n) (hr : r ≤ t) (hJ : schedule n Λ r t J)
    (hK : schedule n Λ 0 r K) : schedule n Λ 0 t (J ++ K) := by
  have hm : ∀ i, Monotone (n i) := fun i => (hn i).2.1
  have same : ∀ z ∈ K, stamp n t z = stamp n r z := by
    intro z hz
    obtain ⟨hv,hg,he⟩ := hK.valid hn hz
    have h := (arrival_of_ring hn hg (hv.2.trans hr)).2
    have hi : Function.leftLim (n z.1) (stamp n r z) = z.2 := (arrival_spec hn ((hK.1 z).1 hz).2.2).2
    rw [hi] at h
    exact h
  refine ⟨fun z => ?_,List.pairwise_append.2 ⟨hJ.2,?_,?_⟩⟩
  · rw [List.mem_append, hJ.1, hK.1, (hn z.1).1]
    have h₁ := hm z.1 hr
    constructor
    · rintro (⟨a,_,c⟩|⟨a,_,c⟩)
      · exact ⟨a,Nat.zero_le _,c⟩
      · exact ⟨a,Nat.zero_le _,c.trans_le h₁⟩
    · rintro ⟨a,_,c⟩
      rcases le_or_gt (n z.1 r) z.2 with h|h
      · exact Or.inl ⟨a,h,c⟩
      · exact Or.inr ⟨a,Nat.zero_le _,h⟩
  · exact hK.2.imp_of_mem fun hz hw h => by rwa [same _ hz, same _ hw]
  · intro z hz w hw
    rw [same w hw]
    exact (hK.valid hn hw).1.2.trans_lt (hJ.valid hn hz).1.1

/-! ### The first change of colour in a box -/

/-- The launches after the change, the change, and the launches before it. -/
abbrev Split := List Key × Key × List Key

/-- The two flat scores of a word differ by a. -/
def tied (y a : ℤ) (W : List Letter) : Prop :=
  W.foldr readRow (fun j => 0*(j:ℝ)) 0 = W.foldr readRow (fun j => 0*(j:ℝ)) y + a

/-- At a tie of price a the launch p.2.1 makes the first change of colour, at a
time after r. -/
def isTurn (Λ : Finset ℤ) (y a : ℤ) (r t : Time) (n : Counts) (B : Bits) (p : Split) : Prop :=
  schedule n Λ 0 t (p.1 ++ p.2.1::p.2.2) ∧
  (turns y 0 (letters B p.1) (p.2.1.1,B p.2.1) (letters B p.2.2) ∧
    tied y a (letters B p.1 ++ (p.2.1.1,B p.2.1)::letters B p.2.2)) ∧
  r < stamp n t p.2.1

/-- The last left site just after the change. -/
def turnCut (y a : ℤ) (B : Bits) (p : Split) : ℤ :=
  (ordinaryRun y ((a:ℝ)-0*y) (letters B p.1 ++ [(p.2.1.1,B p.2.1)])).cut

/-- Another ordinary launch at one of the two boundary sites within Δ. -/
def shortWait (y a : ℤ) (Δ t : Time) (n : Counts) (B : Bits) (p : Split) : Prop :=
  ∃ w ∈ p.2.2, (w.1 = turnCut y a B p ∨ w.1 = turnCut y a B p + 1) ∧
    stamp n t p.2.1 - Δ < stamp n t w

lemma letters_split (B : Bits) (p : Split) :
    letters B (p.1 ++ p.2.1::p.2.2) = letters B p.1 ++ (p.2.1.1,B p.2.1)::letters B p.2.2 := by
  simp only [letters, List.map_append, List.map_cons]

/-- A box has at most one such change. -/
lemma isTurn.unique (hy : 1 ≤ y) {p p' : Split} (h : isTurn Λ y a r t n B p)
    (h' : isTurn Λ y a r t n B p') : p = p' := by
  have e := h.1.unique h'.1
  have el := congrArg (letters B) e
  rw [letters_split, letters_split] at el
  obtain ⟨e₁,_,_⟩ := (commonTurn y hy 0).2.1 _ _ _ _ _ _ el h.2.1.1 h'.2.1.1
  have hl : p.1.length = p'.1.length := by
    have := congrArg List.length e₁
    simpa only [letters, List.length_map] using this
  obtain ⟨g₁,g₂⟩ := List.append_inj e hl
  obtain ⟨g₃,g₄⟩ := List.cons.inj g₂
  exact Prod.ext g₁ (Prod.ext g₃ g₄)

lemma letters_congr {U : List Key} (h : ∀ k ∈ U, B k = B' k) : letters B U = letters B' U :=
  List.map_congr_left fun k hk => by rw [h k hk]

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

lemma letters_fiber (U : List Key) (W : List Letter) : MeasurableSet {B : Bits | letters B U = W} := by
  induction U generalizing W with
  | nil =>
    have e : {B : Bits | letters B [] = W} = {_B | ([] : List Letter) = W} := rfl
    rw [e]; exact MeasurableSet.const _
  | cons k U ih =>
    cases W with
    | nil => simp [letters]
    | cons w W =>
      have e : {B : Bits | letters B (k::U) = w::W} =
          {B : Bits | (k.1,B k) = w} ∩ {B : Bits | letters B U = W} := by
        ext B; simp [letters]
      rw [e]
      refine MeasurableSet.inter ?_ (ih W)
      exact measurableSet_eq_fun (measurable_const.prodMk (measurable_pi_apply k)) measurable_const

/-- Any property of the marks read by a split is measurable. -/
lemma marks_set (p : Split) (S : List Letter → Bool → List Letter → Prop) :
    MeasurableSet {B : Bits | S (letters B p.1) (B p.2.1) (letters B p.2.2)} := by
  have e : {B : Bits | S (letters B p.1) (B p.2.1) (letters B p.2.2)} =
      ⋃ w : {w : List Letter × Bool × List Letter // S w.1 w.2.1 w.2.2},
        {B : Bits | letters B p.1 = w.1.1} ∩ ({B : Bits | B p.2.1 = w.1.2.1} ∩
          {B : Bits | letters B p.2.2 = w.1.2.2}) := by
    ext B
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    constructor
    · intro h; exact ⟨⟨(_,_,_),h⟩,rfl,rfl,rfl⟩
    · rintro ⟨⟨w,h⟩,h₁,h₂,h₃⟩; rw [h₁, h₂, h₃]; exact h
  rw [e]
  exact MeasurableSet.iUnion fun w => (letters_fiber _ _).inter
    ((measurableSet_eq_fun (measurable_pi_apply _) measurable_const).inter (letters_fiber _ _))

lemma stamp_meas (t : Time) (z : Key) : Measurable fun n : Counts => stamp n t z :=
  stamp_measurable measurable_id t z

lemma stamp_lt_set (t : Time) (w z : Key) :
    MeasurableSet {n : Counts | stamp n t w < stamp n t z} :=
  measurableSet_lt (stamp_meas t w) (stamp_meas t z)

lemma ordered_set (t : Time) (J : List Key) :
    MeasurableSet {n : Counts | J.Pairwise fun z w => stamp n t w < stamp n t z} := by
  induction J with
  | nil =>
    have e : {n : Counts | ([] : List Key).Pairwise fun z w => stamp n t w < stamp n t z} =
        univ := eq_univ_of_forall fun _ => List.Pairwise.nil
    rw [e]; exact MeasurableSet.univ
  | cons z J ih =>
    have e : {n : Counts | (z::J).Pairwise fun z w => stamp n t w < stamp n t z} =
        (⋂ w : {w : Key // w ∈ J}, {n : Counts | stamp n t w.1 < stamp n t z}) ∩
          {n : Counts | J.Pairwise fun z w => stamp n t w < stamp n t z} := by
      ext n
      rw [mem_ofPred_eq, List.pairwise_cons, mem_inter_iff, mem_iInter]
      exact and_congr_left fun _ => ⟨fun h w => h w.1 w.2,fun h w hw => h ⟨w,hw⟩⟩
    rw [e]
    exact MeasurableSet.inter (MeasurableSet.iInter fun w => stamp_lt_set t w.1 z) ih

lemma slot_set (Λ : Finset ℤ) (t : Time) (z : Key) :
    MeasurableSet {n : Counts | z.1 ∈ Λ ∧ n z.1 0 ≤ z.2 ∧ z.2 < n z.1 t} := by
  have ev : ∀ u : Time, Measurable fun n : Counts => n z.1 u := fun u =>
    (measurable_pi_apply u).comp (measurable_pi_apply z.1)
  exact (MeasurableSet.const _).inter ((measurableSet_le (ev _) measurable_const).inter
    (measurableSet_lt measurable_const (ev _)))

lemma schedule_set (Λ : Finset ℤ) (t : Time) (J : List Key) :
    MeasurableSet {n : Counts | schedule n Λ 0 t J} := by
  have e : {n : Counts | schedule n Λ 0 t J} =
      (⋂ z : Key, {n : Counts | z ∈ J ↔ z.1 ∈ Λ ∧ n z.1 0 ≤ z.2 ∧ z.2 < n z.1 t}) ∩
        {n : Counts | J.Pairwise fun z w => stamp n t w < stamp n t z} := by
    ext n
    rw [mem_inter_iff, mem_iInter]
    rfl
  rw [e]
  refine MeasurableSet.inter (MeasurableSet.iInter fun z => ?_) (ordered_set t J)
  by_cases hz : z ∈ J
  · simp only [hz, true_iff]; exact slot_set Λ t z
  · simp only [hz, false_iff]; exact (slot_set Λ t z).compl

lemma isTurn_set (Λ : Finset ℤ) (y a : ℤ) (r t : Time) (p : Split) :
    MeasurableSet {x : Counts × Bits | isTurn Λ y a r t x.1 x.2 p} :=
  (measurable_fst (schedule_set Λ t _)).inter
    ((measurable_snd (marks_set p fun U e V => turns y 0 U (p.2.1.1,e) V ∧
      tied y a (U ++ (p.2.1.1,e)::V))).inter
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
      w.1.1 = (ordinaryRun y ((a:ℝ)-0*y) (U ++ [(p.2.1.1,e)])).cut ∨
        w.1.1 = (ordinaryRun y ((a:ℝ)-0*y) (U ++ [(p.2.1.1,e)])).cut + 1)
  · exact measurableSet_lt (((stamp_meas t _).comp measurable_fst).sub_const Δ)
      ((stamp_meas t _).comp measurable_fst)

/-! ### Reading the box rows -/

/-- The ordinary rows as a field, empty outside the box. -/
def fill (x : BoxRows q) : Counts × Bits :=
  (fun i => if h : i ∈ Finset.Icc (-q : ℤ) q then (x ⟨i,h⟩).1 else fun _ => 0,
    fun k => if h : k.1 ∈ Finset.Icc (-q : ℤ) q then (x ⟨k.1,h⟩).2 k.2 else false)

lemma fill_meas : Measurable (fill (q:=q)) := by
  refine Measurable.prodMk (Measurable.of_eval fun i => ?_) (Measurable.of_eval fun k => ?_)
  · by_cases h : i ∈ Finset.Icc (-q : ℤ) q
    · simp only [h, dite_true]; exact (measurable_pi_apply _).fst
    · simp only [h, dite_false]; exact measurable_const
  · by_cases h : k.1 ∈ Finset.Icc (-q : ℤ) q
    · simp only [h, dite_true]
      exact (measurable_pi_apply k.2).comp (measurable_pi_apply _).snd
    · simp only [h, dite_false]; exact measurable_const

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

end Competition

end TetrominoDeposition.Cell
