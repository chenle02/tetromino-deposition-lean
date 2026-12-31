/-
Le Chen. T:sh-order, Q2 (E2 of P:sh-equilibrium), part D3. Paths of the anchors over a window,
with the cut at any age, and the clocks on a set of sites. A path that is in the set at every
cut is a path of the clocks on the set. The argument is that of `Mix.ZeroExclude.Local`. Book,
Chapter 20.
-/
module

public import TetrominoDeposition.Sh.AnchorRaysTarget
public import TetrominoDeposition.Sh.AnchorLawsProof
public import TetrominoDeposition.Mix.ZeroExclude.Tube

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.RayExclude

open Graphical Cell Anchor
open Mix.ZeroExclude (keepClocks ring_keep keep_good moveClocks)

variable {n : Counts} {S : Set ℤ} {a s t : Time} {x y z : ℤ} {q q' c : ℝ} {cs l m : List ℤ}

lemma one_unit : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩

/-- A path from the output y at age t down to the site x at the cut a, with its steps and value. -/
def Walk (n : Counts) (a t : Time) (y : ℤ) (cs : List ℤ) (x : ℤ) (q : ℝ) : Prop :=
  moves 1 n full a y (Ioc a t) cs x q

/-- Some path from y to x over (a,t] has the value q. -/
def Hop (n : Counts) (a t : Time) (y x : ℤ) (q : ℝ) : Prop := ∃ cs, Walk n a t y cs x q

lemma Walk.join (h : Walk n s t y l z q) (h' : Walk n a s z m x q') (has : a ≤ s) (hst : s ≤ t) :
    Walk n a t y (l ++ m) x (q + q') :=
  (split_moves has hst).2 ⟨z, l, m, q', q, h, h', rfl, add_comm _ _⟩

lemma Walk.split (h : Walk n a t y cs x q) (has : a ≤ s) (hst : s ≤ t) :
    ∃ l m z q₁ q₂, Walk n s t y l z q₁ ∧ Walk n a s z m x q₂ ∧ cs = l ++ m ∧ q = q₁ + q₂ := by
  obtain ⟨z, l, m, d, e, h₁, h₂, rfl, rfl⟩ := (split_moves has hst).1 h
  exact ⟨l, m, z, e, d, h₁, h₂, rfl, add_comm _ _⟩

lemma Walk.site (h : Walk n a t y cs x q) : x = y + cs.sum :=
  ((wordLaw 1 one_unit).2 _ _ _ _ _ _ _ _ h).1

lemma walk_stay (n : Counts) (t : Time) (y : ℤ) : Walk n t t y [] y 0 :=
  ⟨⟨0, .stop fun _ hv => absurd (hv.1.trans_le hv.2) (lt_irrefl _)⟩, by simp [reward]⟩

lemma walk_self (h : Walk n t t y cs x q) : x = y ∧ q = 0 := by
  obtain ⟨⟨k, h⟩, rfl⟩ := h
  cases h with
  | stop => simp [reward]
  | step hu => exact absurd (hu.1.trans_le hu.2) (lt_irrefl _)

lemma Hop.join (h : Hop n s t y z q) (h' : Hop n a s z x q') (has : a ≤ s) (hst : s ≤ t) :
    Hop n a t y x (q + q') := by
  obtain ⟨l, h⟩ := h
  obtain ⟨m, h'⟩ := h'
  exact ⟨l ++ m, h.join h' has hst⟩

/-! ### The value of a pair -/

/-- The largest value from y to x over (a,t], and -1 if there is no path. -/
def value (n : Counts) (a t : Time) (y x : ℤ) : ℝ := (best 1 n full a t x y).unbotD (-1)

lemma hop_value (hn : good n) (hat : a ≤ t) :
    (∃ q, c < q ∧ Hop n a t y x q) ↔ 0 ≤ value n a t y x ∧ c < value n a t y x := by
  have hc (v : ℝ) := pair_coe (n := n) (w := ⟨(a, t), hat⟩) (x := x) (y := y) (a := v) one_unit
  constructor
  · rintro ⟨q, hq, h⟩
    have h1 := le_best hn hat (show q ∈ valuesAt 1 n full a t x y from h)
    obtain ⟨v, hv⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_gt
      ((WithBot.bot_lt_coe q).trans_le h1))
    obtain ⟨h0, e⟩ := (hc v).mp hv.symm
    rw [← hv, WithBot.coe_le_coe] at h1
    change value n a t y x = v at e
    rw [e]
    exact ⟨h0, hq.trans_le h1⟩
  · rintro ⟨h0, h1⟩
    have e := (hc (value n a t y x)).mpr ⟨h0, rfl⟩
    exact ⟨_, h1, ((best_coe hn hat).mp e).1⟩

/-! ### Shifts -/

/-- The value over a shifted window from a shifted site. -/
lemma value_move (hn : good n) (hst : s ≤ t) (a : Time) (p y x : ℤ) :
    value (moveClocks a p n) s t y x = value n (a + s) (a + t) (y + p) (x + p) := by
  change pairValue 1 (shift p (elapsed a n)) ⟨(s, t), hst⟩ x y = _
  rw [pair_shift, pair_elapsed hn]
  rfl

lemma move_good (hn : good n) (a : Time) (p : ℤ) : good (moveClocks a p n) :=
  TwoProfiles.good_shift (elapsed_good hn a) p

/-! ### Clocks on a set of sites -/

/-- A path of the clocks on S that ends in S is a path of all clocks. -/
lemma route_of_keep {W : Set Time} {k : ℤ} (h : Route (keepClocks S n) (marks full) a y W cs x k)
    (hx : x ∈ S) : Route n (marks full) a y W cs x k := by
  induction h with
  | stop no =>
    exact .stop fun v hv hc => no v hv (cover_iff.mpr ((ring_keep _ v).mpr ⟨hx, cover_iff.mp hc⟩))
  | @step y W u i g e rest x k hu fire hit last read tail ih =>
    have hit' := hit
    rw [← fire.2, marks, (cell_data _).1, Finset.mem_singleton, sub_eq_zero] at hit'
    subst hit'
    obtain ⟨hy, hr⟩ := (ring_keep _ u).mp fire.1
    exact .step hu ⟨hr, fire.2⟩ hit (fun v hv hc => last v hv
      (cover_iff.mpr ((ring_keep _ v).mpr ⟨hy, cover_iff.mp hc⟩))) read (ih hx)

lemma Walk.of_keep (h : Walk (keepClocks S n) a t y cs x q) (hx : x ∈ S) : Walk n a t y cs x q := by
  obtain ⟨⟨k, h⟩, e⟩ := h
  exact ⟨⟨k, route_of_keep h hx⟩, e⟩

/-- A path whose sites are in S is a path of the clocks on S. -/
lemma route_keep {W : Set Time} {k : ℤ} (h : Route n (marks full) a y W cs x k)
    (inside : ∀ l m, cs = l ++ m → y + l.sum ∈ S) :
    Route (keepClocks S n) (marks full) a y W cs x k := by
  induction h with
  | stop no =>
    exact .stop fun v hv hc => no v hv (cover_iff.mpr ((ring_keep _ v).mp (cover_iff.mp hc)).2)
  | @step y W u i g e rest x k hu fire hit last read tail ih =>
    have hy : y ∈ S := by simpa using inside [] (e :: rest) rfl
    have hit' := hit
    rw [← fire.2, marks, (cell_data _).1, Finset.mem_singleton, sub_eq_zero] at hit'
    subst hit'
    refine .step hu ⟨(ring_keep _ u).mpr ⟨hy, fire.1⟩, fire.2⟩ hit (fun v hv hc => last v hv
      (cover_iff.mpr ((ring_keep _ v).mp (cover_iff.mp hc)).2)) read (ih fun l m el => ?_)
    have := inside (e :: l) m (by rw [el]; rfl)
    rwa [List.sum_cons, ← add_assoc] at this

/-- Every site of a path is its site at some cut. -/
lemma route_prefix {W : Set Time} {k : ℤ} (h : Route n (marks full) a y W cs x k)
    (hW : W ⊆ Ioi a) (l m : List ℤ) (el : cs = l ++ m) :
    ∃ (r : Time) (z d e : ℤ), (r = a ∨ ∃ w ∈ W, r ≤ w) ∧ a ≤ r ∧
      Route n (marks full) r y (W ∩ Ioi r) l z d ∧ Route n (marks full) a z (Ioc a r) m x e := by
  induction h generalizing l with
  | @stop y W no =>
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp el.symm
    exact ⟨a, y, 0, 0, .inl rfl, le_rfl, .stop fun v hv => no v hv.1,
      .stop fun v hv => absurd (hv.1.trans_le hv.2) (lt_irrefl _)⟩
  | @step y W u i g e rest x k hu fire hit last read tail ih =>
    cases l with
    | nil =>
      rw [List.nil_append] at el
      subst el
      exact ⟨u, y, 0, _, .inr ⟨u, hu, le_rfl⟩, (hW hu).le, .stop fun v hv hc =>
        absurd (last v hv.1 hc) (not_le.mpr hv.2),
        .step ⟨hW hu, le_rfl⟩ fire hit (fun v hv _ => hv.2) read tail⟩
    | cons c l =>
      obtain ⟨rfl, el'⟩ := List.cons.inj (el.trans (List.cons_append ..))
      obtain ⟨r, z, d, e', hr, har, h₁, h₂⟩ := ih (fun v hv => hv.1) l el'
      have hru : r < u := by
        rcases hr with rfl | ⟨w, hw, hr⟩
        · exact hW hu
        · exact hr.trans_lt hw.2
      have eq : Ioo a u ∩ Ioi r = Ioo r u := by
        ext v
        exact ⟨fun hv => ⟨hv.2, hv.1.2⟩, fun hv => ⟨⟨har.trans_lt hv.1, hv.2⟩, hv.1⟩⟩
      rw [eq] at h₁
      exact ⟨r, z, _, e', .inr ⟨u, hu, hru.le⟩, har,
        .step ⟨hu, hru⟩ fire hit (fun v hv hc => last v hv.1 hc) read h₁, h₂⟩

/-- A path that is in S at every cut is a path of the clocks on S. -/
lemma Walk.keep (h : Walk n a t y cs x q) (hat : a ≤ t)
    (inside : ∀ v, a ≤ v → v ≤ t → ∀ l m z q₁ q₂, Walk n v t y l z q₁ → Walk n a v z m x q₂ →
      cs = l ++ m → z ∈ S) : Walk (keepClocks S n) a t y cs x q := by
  obtain ⟨⟨k, h⟩, e⟩ := h
  refine ⟨⟨k, route_keep h fun l m el => ?_⟩, e⟩
  obtain ⟨r, z, d, e, hr, har, h₁, h₂⟩ := route_prefix h (fun v hv => hv.1) l m el
  have hrt : r ≤ t := by
    rcases hr with rfl | ⟨w, hw, hr⟩
    · exact hat
    · exact hr.trans hw.2
  have eq : Ioc a t ∩ Ioi r = Ioc r t := by
    ext v
    exact ⟨fun hv => ⟨hv.2, hv.1.2⟩, fun hv => ⟨⟨har.trans_lt hv.1, hv.2⟩, hv.1⟩⟩
  rw [eq] at h₁
  have w₁ : Walk n r t y l z _ := ⟨⟨d, h₁⟩, rfl⟩
  rw [← w₁.site]
  exact inside r har hrt l m z _ _ w₁ ⟨⟨e, h₂⟩, rfl⟩ el

end TetrominoDeposition.Sh.RayExclude
