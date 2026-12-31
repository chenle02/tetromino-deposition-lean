/-
Le Chen. A ring inserted at a time where the clocks may already ring.
Each launch acts only on a route standing at its own site, so at the common
time a route meets at most one of the two rings. The inserted passage is cut at
that time and read from the original clocks. No regularity of the inserted
counts is used.
-/
module

public import TetrominoDeposition.Exchange.PriceTable.InsertRouteEq
public import TetrominoDeposition.Cell.LeftReading
public import TetrominoDeposition.Cell.CutRoute
public import TetrominoDeposition.Cell.JoinRoute
public import TetrominoDeposition.Cell.PassageValue
public import TetrominoDeposition.Cell.Rule

@[expose] public section
noncomputable section

open Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Exchange.PriceTable

open Graphical Cell Ages.Insert

namespace DoubleRing

/-! ### Integer sets with the same upper bounds -/

lemma sSup_cofinal {A B : Set ℤ} (hBA : B ⊆ A) (hAB : ∀ a ∈ A, ∃ b ∈ B, a ≤ b) :
    sSup A = sSup B := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · rw [subset_empty_iff.mp hBA]
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb, -⟩ := hAB a ha
  by_cases hbd : BddAbove B
  · have hbA : BddAbove A := by
      obtain ⟨K, hK⟩ := hbd
      exact ⟨K, fun a ha => by obtain ⟨b, hb, hab⟩ := hAB a ha; exact hab.trans (hK hb)⟩
    refine le_antisymm (csSup_le ⟨a, ha⟩ fun x hx => ?_) (csSup_le_csSup hbA ⟨b, hb⟩ hBA)
    obtain ⟨y, hy, hxy⟩ := hAB x hx
    exact hxy.trans (le_csSup hbd hy)
  · rw [Int.csSup_of_not_bddAbove hbd, Int.csSup_of_not_bddAbove fun h => hbd (h.mono hBA)]

/-! ### The first step of a route in the one cell catalogue -/

variable {n : Counts} {b : Bits} {s u t : Time} {w w' : Set Time} {x y z q : ℤ} {cs : List ℤ}

lemma cover_ring (v : Time) : cover n (marks b) y v ↔ ring n y v := by
  constructor
  · rintro ⟨a, g, ⟨hr, rfl⟩, hf⟩
    simp only [marks, (cell_data _).1, Finset.mem_singleton, sub_eq_zero] at hf
    exact hf ▸ hr
  · intro hr
    refine ⟨y, _, ⟨hr, rfl⟩, ?_⟩
    simp [marks, (cell_data _).1]

lemma route_first : Route n (marks b) s y w cs x q ↔
    ((∀ v ∈ w, ¬ring n y v) ∧ cs = [] ∧ x = y ∧ q = 0) ∨
    ∃ v ∈ w, ring n y v ∧ (∀ v' ∈ w, ring n y v' → v' ≤ v) ∧
      ∃ c ∈ readers (cell (b (y, leftLim (n y) v))), ∃ rest k, cs = c :: rest ∧
        q = weight (cell (b (y, leftLim (n y) v))) 0 c + k ∧
        Route n (marks b) s (y+c) (Ioo s v) rest x k := by
  constructor
  · intro h
    cases h with
    | stop none => exact Or.inl ⟨fun v hv hr => none v hv ((cover_ring v).mpr hr), rfl, rfl, rfl⟩
    | @step _ _ v a g c rest _ k hv fire hit last read tail =>
      obtain ⟨hr, rfl⟩ := fire
      have ha : y = a := by
        simpa only [marks, (cell_data _).1, Finset.mem_singleton, sub_eq_zero] using hit
      subst ha
      refine Or.inr ⟨v, hv, hr, fun v' hv' hr' => last v' hv' ((cover_ring v').mpr hr'),
        c, read, rest, k, rfl, ?_, tail⟩
      rw [sub_self]
      rfl
  · rintro (⟨hn, rfl, rfl, rfl⟩ | ⟨v, hv, hr, last, c, hc, rest, k, rfl, rfl, tail⟩)
    · exact Route.stop fun v hv h => hn v hv ((cover_ring v).mp h)
    · have h := Route.step (n := n) (b := marks b) (x := y) hv
        (g := cell (b (y, leftLim (n y) v))) ⟨hr, rfl⟩
        (by simp [(cell_data _).1]) (fun v' hv' h => last v' hv' ((cover_ring v').mp h)) hc tail
      rwa [sub_self] at h

/-- The window matters only at the rings of the starting site. -/
lemma route_window_site (h : ∀ v, ring n y v → (v ∈ w ↔ v ∈ w')) :
    Route n (marks b) s y w cs x q ↔ Route n (marks b) s y w' cs x q := by
  have one : ∀ {w w' : Set Time}, (∀ v, ring n y v → (v ∈ w ↔ v ∈ w')) →
      Route n (marks b) s y w cs x q → Route n (marks b) s y w' cs x q := by
    intro w w' h hR
    rw [route_first] at hR ⊢
    rcases hR with ⟨hn, hrest⟩ | ⟨v, hv, hr, last, hrest⟩
    · exact Or.inl ⟨fun v hv hr => hn v ((h v hr).mpr hv) hr, hrest⟩
    · exact Or.inr ⟨v, (h v hr).mp hv, hr, fun v' hv' hr' => last v' ((h v' hr').mpr hv') hr', hrest⟩
  exact ⟨one h, one fun v hr => (h v hr).symm⟩

/-! ### Just before the common time -/

/-- The value v of the passage over (s,p], where p < u is rational and the
starting site y does not ring in (p,u). -/
def Before (n : Counts) (b : Bits) (s u : Time) (y x v : ℤ) : Prop :=
  ∃ p : ℚ, s ≤ Real.toNNReal p ∧ Real.toNNReal p < u ∧
    openCount (n y) u ≤ n y (Real.toNNReal p) ∧
    passage n (marks b) s (Real.toNNReal p) x y = (v : WithBot ℤ)

lemma quiet_window (hn : regular n) {p : Time} (hpu : p < u)
    (hq : openCount (n y) u ≤ n y p) :
    Route n (marks b) s y (Ioo s u) cs x q ↔ Route n (marks b) s y (Ioc s p) cs x q := by
  refine route_window_site fun v hr => ?_
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, not_lt.mp fun hpv => ?_⟩
    rw [open_read (hn y).1 (hn y).2.1] at hq
    have h3 : n y v ≤ leftLim (n y) u := (hn y).2.1.le_leftLim h2
    have h4 : n y p ≤ leftLim (n y) v := (hn y).2.1.le_leftLim hpv
    exact absurd hr.2 (not_lt.mpr (h3.trans (hq.trans h4)))
  · rintro ⟨h1, h2⟩
    exact ⟨h1, h2.trans_lt hpu⟩

lemma quiet_exists (hn : regular n) (hsu : s < u) (y : ℤ) :
    ∃ p : ℚ, s ≤ Real.toNNReal p ∧ Real.toNNReal p < u ∧
      openCount (n y) u ≤ n y (Real.toNNReal p) := by
  have : (𝓝[<] u).NeBot := nhdsLT_neBot_of_exists_lt ⟨s, hsu⟩
  have h1 : ∀ᶠ v in 𝓝[<] u, n y v = leftLim (n y) u := by
    have h := (hn y).2.1.tendsto_leftLim u
    rw [nhds_discrete, tendsto_pure] at h
    exact h
  obtain ⟨v, hv, hsv, hvu⟩ := (h1.and (Ioo_mem_nhdsLT hsu)).exists
  obtain ⟨p, hvp, hpu⟩ := exists_rat_btwn (show (v:ℝ) < u by exact_mod_cast hvu)
  have hp0 : (0:ℝ) ≤ p := v.coe_nonneg.trans hvp.le
  have hvp' : v < Real.toNNReal p := by
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hp0]; exact hvp
  have hpu' : Real.toNNReal p < u := by
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hp0]; exact hpu
  refine ⟨p, (hsv.trans hvp').le, hpu', ?_⟩
  rw [open_read (hn y).1 (hn y).2.1, ← hv]
  exact (hn y).2.1 hvp'.le

lemma before_sound (hn : good n) {v : ℤ} (h : Before n b s u y x v) :
    ∃ cs, Route n (marks b) s y (Ioo s u) cs x v := by
  obtain ⟨p, hsp, hpu, hq, hv⟩ := h
  obtain ⟨cs, hcs⟩ := ((passage_coe hn hsp).mp hv).1
  exact ⟨cs, (quiet_window hn.1 hpu hq).mpr hcs⟩

lemma before_dom (hn : good n) (hsu : s < u)
    (h : Route n (marks b) s y (Ioo s u) cs x q) : ∃ v, Before n b s u y x v ∧ q ≤ v := by
  obtain ⟨p, hsp, hpu, hq⟩ := quiet_exists hn.1 hsu y
  have hw : q ∈ weightsAt n (marks b) s (Real.toNNReal p) x y :=
    ⟨cs, (quiet_window hn.1 hpu hq).mp h⟩
  have hne : passage n (marks b) s (Real.toNNReal p) x y ≠ ⊥ := by
    rw [ne_eq, passage_bot]
    exact Set.ne_empty_iff_nonempty.mpr ⟨q, hw⟩
  obtain ⟨v, hv, -⟩ := optimal_weight hn hsp hne
  exact ⟨v, ⟨p, hsp, hpu, hq, hv⟩, ((passage_coe hn hsp).mp hv).2 hw⟩

/-! ### The common time -/

/-- The launch met at site y and time u in the inserted system, with its mark. -/
def Launch (n : Counts) (b : Bits) (z : ℤ) (u : Time) (y : ℤ) (e : Bool) : Prop :=
  (ring n y u ∧ b (y, openCount (n y) u) = e) ∨ (y = z ∧ ¬ring n z u ∧ e = true)

lemma left_insert (hn : regular n) (hu : 0 < u) (y : ℤ) :
    leftLim (addRing z u n y) u = leftLim (n y) u := by
  rw [left_add hn hu]
  simp

lemma ring_insert (hn : regular n) (hu : 0 < u) :
    ring (addRing z u n) y u ↔ ring n y u ∨ y = z := by
  unfold ring
  rw [left_insert hn hu]
  have hle : leftLim (n y) u ≤ n y u := (hn y).2.1.leftLim_le le_rfl
  by_cases hy : y = z
  · simp only [addRing, hy, le_refl, and_self, ite_true, or_true, iff_true]
    rw [hy] at hle
    exact ⟨hu, by omega⟩
  · simp [addRing, hy]

lemma launch_iff (hn : regular n) (hu : 0 < u) (e : Bool) :
    Launch n b z u y e ↔ ring (addRing z u n) y u ∧
      addBit z (n z u) true b (y, leftLim (addRing z u n y) u) = e := by
  rw [ring_insert hn hu, left_insert hn hu]
  unfold Launch
  rw [open_read (hn y).1 (hn y).2.1]
  by_cases hy : y = z
  · subst hy
    by_cases hr : ring n y u
    · have h1 : leftLim (n y) u < n y u := hr.2
      simp [hr, addBit, h1]
    · have h1 : leftLim (n y) u = n y u := left_quiet hn hu hr
      simp [hr, addBit, h1, eq_comm]
  · simp [hy, addBit]

/-- The value a of the search from site y over (s,u] in the inserted system. -/
def Step (n : Counts) (b : Bits) (z : ℤ) (s u : Time) (y x a : ℤ) : Prop :=
  (∃ e, Launch n b z u y e ∧ ∃ c : ℤ, c ∈ readers (cell e) ∧
    ∃ v, Before n b s u (y+c) x v ∧ a = weight (cell e) 0 c + v) ∨
  ((¬∃ e, Launch n b z u y e) ∧ Before n b s u y x a)

lemma open_transfer (hn : regular n) {y : ℤ} {cs : List ℤ} {q : ℤ} :
    Route (addRing z u n) (marks (addBit z (n z u) true b)) s y (Ioo s u) cs x q ↔
      Route n (marks b) s y (Ioo s u) cs x q :=
  InsertRouteEq.route_transfer_iff hn {v | 0 < v ∧ v ≠ u} s (fun _ hv => hv)
    (fun _ hv => ⟨lt_of_le_of_lt bot_le hv.1, hv.2.ne⟩) fun _ hv => Ioo_subset_Ioo_right hv.2.le

lemma insert_first (hn : regular n) (hsu : s < u) :
    Route (addRing z u n) (marks (addBit z (n z u) true b)) s y (Ioc s u) cs x q ↔
      (∃ e, Launch n b z u y e ∧ ∃ c ∈ readers (cell e), ∃ rest k, cs = c :: rest ∧
        q = weight (cell e) 0 c + k ∧ Route n (marks b) s (y+c) (Ioo s u) rest x k) ∨
      ((¬∃ e, Launch n b z u y e) ∧ Route n (marks b) s y (Ioo s u) cs x q) := by
  have hu : 0 < u := lt_of_le_of_lt bot_le hsu
  by_cases hr : ring (addRing z u n) y u
  · have hL : ∃ e, Launch n b z u y e := ⟨_, (launch_iff hn hu _).mpr ⟨hr, rfl⟩⟩
    simp only [hL, not_true, false_and, or_false]
    rw [route_first]
    constructor
    · rintro (⟨h, -⟩ | ⟨v, hv, hrv, last, c, hc, rest, k, h1, h2, tail⟩)
      · exact absurd hr (h u ⟨hsu, le_rfl⟩)
      · obtain rfl : v = u := le_antisymm hv.2 (last u ⟨hsu, le_rfl⟩ hr)
        exact ⟨_, (launch_iff hn hu _).mpr ⟨hr, rfl⟩, c, hc, rest, k, h1, h2,
          (open_transfer hn).mp tail⟩
    · rintro ⟨e, he, c, hc, rest, k, h1, h2, tail⟩
      obtain ⟨-, rfl⟩ := (launch_iff hn hu e).mp he
      exact Or.inr ⟨u, ⟨hsu, le_rfl⟩, hr, fun v hv _ => hv.2, c, hc, rest, k, h1, h2,
        (open_transfer hn).mpr tail⟩
  · have hL : ¬∃ e, Launch n b z u y e := fun ⟨e, he⟩ => hr ((launch_iff hn hu e).mp he).1
    simp only [hL, not_false_eq_true, true_and]
    have hL' : ∀ e, ¬Launch n b z u y e := fun e he => hL ⟨e, he⟩
    simp only [hL', false_and, exists_false, false_or]
    rw [← open_transfer hn]
    refine route_window_site fun v hv => ⟨fun h => ⟨h.1, lt_of_le_of_ne h.2 ?_⟩,
      fun h => ⟨h.1, h.2.le⟩⟩
    rintro rfl
    exact hr hv

lemma step_sound (hn : good n) (hsu : s < u) {a : ℤ} (h : Step n b z s u y x a) :
    a ∈ weightsAt (addRing z u n) (marks (addBit z (n z u) true b)) s u x y := by
  rcases h with ⟨e, he, c, hc, v, hv, rfl⟩ | ⟨hL, hv⟩
  · obtain ⟨cs, hcs⟩ := before_sound hn hv
    exact ⟨c :: cs, (insert_first hn.1 hsu).mpr (Or.inl ⟨e, he, c, hc, cs, v, rfl, rfl, hcs⟩)⟩
  · obtain ⟨cs, hcs⟩ := before_sound hn hv
    exact ⟨cs, (insert_first hn.1 hsu).mpr (Or.inr ⟨hL, hcs⟩)⟩

lemma step_dom (hn : good n) (hsu : s < u)
    (h : q ∈ weightsAt (addRing z u n) (marks (addBit z (n z u) true b)) s u x y) :
    ∃ a, Step n b z s u y x a ∧ q ≤ a := by
  obtain ⟨cs, hcs⟩ := h
  rcases (insert_first hn.1 hsu).mp hcs with
    ⟨e, he, c, hc, rest, k, -, rfl, tail⟩ | ⟨hL, hR⟩
  · obtain ⟨v, hv, hkv⟩ := before_dom hn hsu tail
    exact ⟨_, Or.inl ⟨e, he, c, hc, v, hv, rfl⟩, by omega⟩
  · obtain ⟨v, hv, hqv⟩ := before_dom hn hsu hR
    exact ⟨v, Or.inr ⟨hL, hv⟩, hqv⟩

/-! ### Across the common time -/

/-- A value of the inserted search from y at t down to x at s, cut at u. -/
def Across (n : Counts) (b : Bits) (z : ℤ) (s u t : Time) (y x q : ℤ) : Prop :=
  ∃ w a d : ℤ, Step n b z s u w x a ∧
    passage n (marks b) u t w y = (d : WithBot ℤ) ∧ q = a + d

lemma later_transfer (hn : regular n) {y : ℤ} {cs : List ℤ} {q : ℤ} :
    Route (addRing z u n) (marks (addBit z (n z u) true b)) u y (Ioc u t) cs x q ↔
      Route n (marks b) u y (Ioc u t) cs x q :=
  InsertRouteEq.route_transfer_iff hn {v | 0 < v ∧ v ≠ u} u (fun _ hv => hv)
    (fun _ hv => ⟨lt_of_le_of_lt bot_le hv.1, hv.1.ne'⟩)
    fun _ hv _ h => ⟨h.1, h.2.le.trans hv.2⟩

lemma across_sound (hn : good n) (hsu : s < u) (hut : u ≤ t) (h : Across n b z s u t y x q) :
    q ∈ weightsAt (addRing z u n) (marks (addBit z (n z u) true b)) s t x y := by
  obtain ⟨w, a, d, ha, hd, rfl⟩ := h
  obtain ⟨e, he⟩ := step_sound hn hsu ha
  obtain ⟨l, hl⟩ := ((passage_coe hn hut).mp hd).1
  exact ⟨l ++ e, join_route hsu.le hut ((later_transfer hn.1).mpr hl) he⟩

lemma across_dom (hn : good n) (hsu : s < u) (hut : u ≤ t)
    (h : q ∈ weightsAt (addRing z u n) (marks (addBit z (n z u) true b)) s t x y) :
    ∃ q', Across n b z s u t y x q' ∧ q ≤ q' := by
  obtain ⟨cs, hcs⟩ := h
  obtain ⟨w, l, e, a, d, hl, he, -, rfl⟩ := cut_route hsu.le hut hcs
  obtain ⟨a', ha', haa⟩ := step_dom hn hsu ⟨e, he⟩
  have hw : d ∈ weightsAt n (marks b) u t w y := ⟨l, (later_transfer hn.1).mp hl⟩
  have hne : passage n (marks b) u t w y ≠ ⊥ := by
    rw [ne_eq, passage_bot]
    exact Set.ne_empty_iff_nonempty.mpr ⟨d, hw⟩
  obtain ⟨d', hd', -⟩ := optimal_weight hn hut hne
  have hdd : d ≤ d' := ((passage_coe hn hut).mp hd').2 hw
  exact ⟨a' + d', ⟨w, a', d', ha', hd', rfl⟩, by omega⟩

/-- The largest element of a set of integers, vacant for the empty set. -/
def top (Z : Set ℤ) : WithBot ℤ := by
  classical
  exact if Z.Nonempty then ((sSup Z : ℤ) : WithBot ℤ) else ⊥

lemma passage_top {n : Counts} {b : Marks} {s t : Time} {x y : ℤ} {Z : Set ℤ}
    (h1 : ∀ q ∈ Z, q ∈ weightsAt n b s t x y)
    (h2 : ∀ q ∈ weightsAt n b s t x y, ∃ q' ∈ Z, q ≤ q') : passage n b s t x y = top Z := by
  have hne : (weightsAt n b s t x y).Nonempty ↔ Z.Nonempty :=
    ⟨fun ⟨q, hq⟩ => by obtain ⟨q', h, -⟩ := h2 q hq; exact ⟨q', h⟩, fun ⟨q, hq⟩ => ⟨q, h1 q hq⟩⟩
  unfold passage top
  rw [sSup_cofinal h1 h2]
  by_cases h : Z.Nonempty
  · rw [ite_eq_left (hne.mpr h), ite_eq_left h]
  · rw [ite_eq_right (mt hne.mp h), ite_eq_right h]

lemma passage_to (hn : good n) (hsu : s < u) (x y : ℤ) :
    passage (addRing z u n) (marks (addBit z (n z u) true b)) s u x y =
      top {q | Step n b z s u y x q} :=
  passage_top (fun _ h => step_sound hn hsu h) fun _ h => step_dom hn hsu h

lemma passage_across (hn : good n) (hsu : s < u) (hut : u ≤ t) (x y : ℤ) :
    passage (addRing z u n) (marks (addBit z (n z u) true b)) s t x y =
      top {q | Across n b z s u t y x q} :=
  passage_top (fun _ h => across_sound hn hsu hut h) fun _ h => across_dom hn hsu hut h

lemma passage_avoid (hn : regular n) (h : u ≤ s ∨ t < u) (x y : ℤ) :
    passage (addRing z u n) (marks (addBit z (n z u) true b)) s t x y =
      passage n (marks b) s t x y := by
  refine InsertRouteEq.passage_eq_of_avoid hn x y (fun v hv => ⟨lt_of_le_of_lt bot_le hv.1, ?_⟩)
    fun v hv r hr => ⟨hr.1, hr.2.le.trans hv.2⟩
  rintro rfl
  rcases h with h | h
  · exact absurd hv.1 (not_lt.mpr h)
  · exact absurd hv.2 (not_le.mpr h)

end DoubleRing

end TetrominoDeposition.Exchange.PriceTable
