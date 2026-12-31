/- Le Chen. One ring of the upright bar: the arrivals and the base total just below it and at it.
`ArrivalsBelow` and `BaseBelow` of Bar/RingTarget.lean are proved outright; `baseAtRing_of` proves
`BaseAtRing` from `LaunchTranspose` (Bar/TransposeTarget.lean), which is proved in its own file.
Book, Chapter 20. -/
module

public import TetrominoDeposition.Bar.RingTarget
public import TetrominoDeposition.Bar.Launch
public import TetrominoDeposition.Bar.TransposeTarget
public import TetrominoDeposition.Bar.SampleMeas
public import TetrominoDeposition.Exchange.PriceIdentity.PassageOneStep

@[expose] public section
noncomputable section

open Set
open scoped NNReal Classical

namespace TetrominoDeposition.Bar

open Graphical Cell
open Exchange.PriceSample (shiftArr)
open Exchange.PriceIdentity (gSup tiePrices)

/-! ### Routes with edge-first marks -/

section Routes

variable {n : Counts} {s t u : Time} {w w' : Set Time} {cs : List ℤ} {x y a q : ℤ}

lemma edge_shape : footprint ((1, true) : Mark) = {0} ∧
    readers ((1, true) : Mark) = {-1, 0, 1} ∧
    ∀ c ∈ readers ((1, true) : Mark), weight ((1, true) : Mark) 0 c = if c = 0 then 4 else 3 := by
  decide

lemma edge_cover {v : Time} : cover n edgeMarks y v ↔ ring n y v := by
  constructor
  · rintro ⟨a, g, ⟨hr, rfl⟩, h⟩
    have h' : y - a ∈ footprint ((1, true) : Mark) := h
    rw [edge_shape.1, Finset.mem_singleton, sub_eq_zero] at h'
    exact h' ▸ hr
  · intro hr
    refine ⟨y, _, ⟨hr, rfl⟩, ?_⟩
    change y - y ∈ footprint ((1, true) : Mark)
    rw [edge_shape.1, sub_self]
    exact Finset.mem_singleton_self 0

/-- The latest ring of the output site gives the first step. -/
lemma edge_first : Route n edgeMarks s y w cs x q ↔
    ((∀ v ∈ w, ¬ ring n y v) ∧ cs = [] ∧ x = y ∧ q = 0) ∨
    ∃ v ∈ w, ring n y v ∧ (∀ v' ∈ w, ring n y v' → v' ≤ v) ∧
      ∃ c ∈ ({-1, 0, 1} : Finset ℤ), ∃ rest k, cs = c :: rest ∧
        q = (if c = 0 then 4 else 3) + k ∧ Route n edgeMarks s (y+c) (Ioo s v) rest x k := by
  constructor
  · intro h
    cases h with
    | stop none => exact .inl ⟨fun v hv hr => none v hv (edge_cover.2 hr), rfl, rfl, rfl⟩
    | @step _ _ v a g c rest _ k hv fire hit last read tail =>
      obtain ⟨hr, rfl⟩ := fire
      have ha : y - a ∈ footprint ((1, true) : Mark) := hit
      rw [edge_shape.1, Finset.mem_singleton, sub_eq_zero] at ha
      subst ha
      have hc : c ∈ readers ((1, true) : Mark) := read
      refine .inr ⟨v, hv, hr, fun v' hv' hr' => last v' hv' (edge_cover.2 hr'),
        c, edge_shape.2.1 ▸ hc, rest, k, rfl, ?_, tail⟩
      rw [sub_self, ← edge_shape.2.2 c hc]
      rfl
  · rintro (⟨hn, rfl, rfl, rfl⟩ | ⟨v, hv, hr, last, c, hc, rest, k, rfl, rfl, tail⟩)
    · exact .stop fun v hv h => hn v hv (edge_cover.1 h)
    · have hc' : c ∈ readers ((1, true) : Mark) := edge_shape.2.1.symm ▸ hc
      have h := Route.step (n := n) (b := edgeMarks) (x := y) hv
        (g := ((1, true) : Mark)) ⟨hr, rfl⟩ (by simp [edge_shape.1])
        (fun v' hv' h => last v' hv' (edge_cover.1 h)) hc' tail
      rwa [sub_self, edge_shape.2.2 c hc'] at h

/-- The window matters only at the rings of the output site. -/
lemma edge_window (h : ∀ v, ring n y v → (v ∈ w ↔ v ∈ w')) :
    Route n edgeMarks s y w cs x q ↔ Route n edgeMarks s y w' cs x q := by
  have one : ∀ {w w' : Set Time}, (∀ v, ring n y v → (v ∈ w ↔ v ∈ w')) →
      Route n edgeMarks s y w cs x q → Route n edgeMarks s y w' cs x q := by
    intro w w' h hR
    rw [edge_first] at hR ⊢
    rcases hR with ⟨hn, hrest⟩ | ⟨v, hv, hr, last, hrest⟩
    · exact .inl ⟨fun v hv hr => hn v ((h v hr).2 hv) hr, hrest⟩
    · exact .inr ⟨v, (h v hr).1 hv, hr, fun v' hv' hr' => last v' ((h v' hr').2 hv') hr', hrest⟩
  exact ⟨one h, one fun v hr => (h v hr).symm⟩

lemma edge_quiet (h : ∀ v ∈ w, ¬ ring n y v) :
    Route n edgeMarks s y w cs x q ↔ cs = [] ∧ x = y ∧ q = 0 := by
  rw [edge_first]
  exact ⟨fun h' => h'.elim (·.2) fun ⟨v, hv, hr, _⟩ => (h v hv hr).elim, fun h' => .inl ⟨h, h'⟩⟩

lemma passage_quiet (hn : good n) (hst : s ≤ t) (h : ∀ v, s < v → v ≤ t → ¬ ring n y v) :
    passage n edgeMarks s t x y = if x = y then ((0 : ℤ) : WithBot ℤ) else ⊥ := by
  have hw {q : ℤ} : q ∈ weightsAt n edgeMarks s t x y ↔ x = y ∧ q = 0 := by
    constructor
    · rintro ⟨cs, hcs⟩
      exact ((edge_quiet fun v (hv : v ∈ Ioc s t) => h v hv.1 hv.2).1 hcs).2
    · exact fun h' => ⟨[], (edge_quiet fun v (hv : v ∈ Ioc s t) => h v hv.1 hv.2).2 ⟨rfl, h'⟩⟩
  split_ifs with hxy
  · exact (passage_coe hn hst).2 ⟨hw.2 ⟨hxy, rfl⟩, fun q hq => (hw.1 hq).2.le⟩
  · exact passage_bot.2 (eq_empty_of_forall_notMem fun q hq => hxy (hw.1 hq).1)

/-- One ring at the end of a window in which the three sites near it are quiet. -/
lemma passage_ring (hn : good n) (hsu : s < u) (hr : ring n a u)
    (h : ∀ v, s < v → v < u → ∀ y ∈ ({a-1, a, a+1} : Finset ℤ), ¬ ring n y v) :
    passage n edgeMarks s u x a =
      if x = a then ((4 : ℤ) : WithBot ℤ)
      else if x = a-1 ∨ x = a+1 then ((3 : ℤ) : WithBot ℤ) else ⊥ := by
  have hw {q : ℤ} : q ∈ weightsAt n edgeMarks s u x a ↔
      ∃ c ∈ ({-1, 0, 1} : Finset ℤ), x = a + c ∧ q = if c = 0 then 4 else 3 := by
    have hq (c : ℤ) (hc : c ∈ ({-1, 0, 1} : Finset ℤ)) (cs : List ℤ) (k : ℤ) :
        Route n edgeMarks s (a+c) (Ioo s u) cs x k ↔ cs = [] ∧ x = a+c ∧ k = 0 :=
      edge_quiet fun v hv => h v hv.1 hv.2 _ (by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc ⊢; omega)
    constructor
    · rintro ⟨cs, hcs⟩
      rcases edge_first.1 hcs with ⟨h0, -⟩ | ⟨v, hv, hrv, last, c, hc, rest, k, -, rfl, tail⟩
      · exact (h0 u ⟨hsu, le_rfl⟩ hr).elim
      · obtain rfl := le_antisymm hv.2 (last u ⟨hsu, le_rfl⟩ hr)
        obtain ⟨-, h1, rfl⟩ := (hq c hc _ _).1 tail
        exact ⟨c, hc, h1, add_zero _⟩
    · rintro ⟨c, hc, h1, rfl⟩
      exact ⟨[c], edge_first.2 (.inr ⟨u, ⟨hsu, le_rfl⟩, hr, fun v hv _ => hv.2, c, hc, [], 0,
        rfl, (add_zero _).symm, (hq c hc _ _).2 ⟨rfl, h1, rfl⟩⟩)⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  split_ifs with h1 h2
  · refine (passage_coe hn hsu.le).2 ⟨hw.2 ⟨0, by simp, by omega, by simp⟩, fun q hq => ?_⟩
    obtain ⟨c, -, -, rfl⟩ := hw.1 hq
    split_ifs <;> norm_num
  · refine (passage_coe hn hsu.le).2 ⟨hw.2 ⟨x-a, by omega, by omega, ?_⟩, fun q hq => ?_⟩
    · rw [ite_eq_right (show ¬ x - a = 0 by omega)]
    · obtain ⟨c, -, hc, rfl⟩ := hw.1 hq
      rw [ite_eq_right (show ¬ c = 0 by omega)]
  · refine passage_bot.2 (eq_empty_of_forall_notMem fun q hq => ?_)
    obtain ⟨c, hc, hx, -⟩ := hw.1 hq
    omega

end Routes

/-! ### Values over a short window that ends at a ring -/

section Values

variable {n : Counts} {m : Marks} {s r t u hor : Time} {a x y : ℤ} {l : Ordered.Offers}

lemma pval_cut_le (hn : good n) (h1 : s ≤ r) (h2 : r ≤ t) (x w y : ℤ) :
    pval n m s r x w + pval n m r t w y ≤ pval n m s t x y := by
  obtain ⟨U, -, hU⟩ := passageComposition
  have h := (((hU n hn m).2 s t (h1.trans h2) y).2.2.1 x).2.2.2 r ⟨h1, h2⟩
  have hw := h.2.2 ⟨w, rfl⟩
  dsimp only at hw
  revert hw
  unfold pval
  cases passage n m s r x w with
  | bot => exact fun _ => bot_le
  | coe p =>
    cases passage n m r t w y with
    | bot => exact fun _ => bot_le
    | coe q =>
      cases passage n m s t x y with
      | bot => exact fun hw => (WithBot.coe_ne_bot (le_bot_iff.1 hw)).elim
      | coe k =>
        intro hw
        have hw' : p + q ≤ k := WithBot.coe_le_coe.1 hw
        exact WithBot.coe_le_coe.2 (by change (p:ℝ) + q ≤ k; exact_mod_cast hw')

lemma pval_quiet (hn : good n) (hst : s ≤ t) (h : ∀ v, s < v → v ≤ t → ¬ ring n y v) :
    pval n edgeMarks s t x y = if x = y then 0 else ⊥ := by
  unfold pval
  rw [passage_quiet hn hst h]
  split_ifs
  · exact congrArg WithBot.some Int.cast_zero
  · rfl

/-- `s` is so close below `u` that the sites of `J` and the three near `a` are quiet between. -/
def Close (n : Counts) (a : ℤ) (J : Finset ℤ) (s u : Time) : Prop :=
  s < u ∧ ∀ v, s < v → v < u → ∀ y ∈ J ∪ {a-1, a, a+1}, ¬ ring n y v

lemma exists_close (hn : good n) (hr : ring n a u) (J : Finset ℤ) :
    ∃ s₀ < u, ∀ s, s₀ < s → s < u → Close n a J s u := by
  obtain ⟨s₀, h0, h⟩ := Exchange.PriceIdentity.exists_low_avoiding_finset hn.1 hr.1
    (J ∪ {a-1, a, a+1})
  exact ⟨s₀, h0, fun s h1 h2 => ⟨h2, fun v hv => h v (h1.trans hv)⟩⟩

variable {J : Finset ℤ}

lemma Close.ring_other (hn : good n) (hr : ring n a u) (hc : Close n a J s u) (hy : y ∈ J)
    (hya : y ≠ a) : ∀ v, s < v → v ≤ u → ¬ ring n y v := by
  intro v h1 h2 h3
  rcases h2.lt_or_eq with h | rfl
  · exact hc.2 v h1 h y (Finset.mem_union_left _ hy) h3
  · exact hya (Exchange.PriceIdentity.ring_unique_site hn.1 h3 hr)

lemma Close.pval_other (hn : good n) (hr : ring n a u) (hc : Close n a J s u) (hy : y ∈ J)
    (hya : y ≠ a) : pval n edgeMarks s u x y = if x = y then 0 else ⊥ :=
  pval_quiet hn hc.1.le (hc.ring_other hn hr hy hya)

lemma Close.pval_ring (hn : good n) (hr : ring n a u) (hc : Close n a J s u) :
    pval n edgeMarks s u x a = if x = a then (stay : WithBot ℝ)
      else if x = a-1 ∨ x = a+1 then (move : WithBot ℝ) else ⊥ := by
  unfold pval
  rw [passage_ring hn hc.1 hr fun v h1 h2 y hy => hc.2 v h1 h2 y (Finset.mem_union_right _ hy)]
  split_ifs
  · exact congrArg WithBot.some (by norm_num [stay])
  · exact congrArg WithBot.some (by norm_num [move])
  · rfl

/-- The arrivals at one output, just below the ring. -/
lemma Close.pval_below (hn : good n) (hr : ring n a u) (hu : u ≤ hor) {j : ℤ}
    (hc : Close n a J s u) (hJ : ∀ z, pval n edgeMarks u hor z j ≠ ⊥ → z ∈ J) (y : ℤ) :
    pval n edgeMarks s hor y j = launchArr stay move a (fun z => pval n edgeMarks u hor z j) y := by
  have hle := pval_cut_le (m := edgeMarks) hn hc.1.le hu y
  have step (z : ℤ) (hz : z ≠ a) (h : pval n edgeMarks u hor z j ≠ ⊥) :
      pval n edgeMarks s u y z = if y = z then 0 else ⊥ := hc.pval_other hn hr (hJ z h) hz
  have ring (z : ℤ) := hc.pval_ring (x := z) hn hr
  refine le_antisymm ?_ ?_
  · obtain ⟨z, hz⟩ := pval_cut (m := edgeMarks) hn hc.1.le hu y j
    rw [← hz]
    by_cases h : pval n edgeMarks u hor z j = ⊥
    · rw [h, WithBot.add_bot]; exact bot_le
    by_cases hza : z = a
    · subst hza
      rw [ring]
      unfold launchArr
      split_ifs with h1 h2
      · subst h1; exact (add_comm _ _).le
      · rw [add_comm]; exact le_max_right _ _
      · rw [WithBot.bot_add]; exact bot_le
    · rw [step z hza h]
      split_ifs with h1
      · subst h1
        rw [zero_add]
        exact le_launchArr (F := fun z => pval n edgeMarks u hor z j) (by norm_num [stay])
      · rw [WithBot.bot_add]; exact bot_le
  · have keep (hy : y ≠ a) : pval n edgeMarks u hor y j ≤ pval n edgeMarks s hor y j := by
      by_cases h : pval n edgeMarks u hor y j = ⊥
      · rw [h]; exact bot_le
      · have := hle y j
        rwa [step y hy h, ite_eq_left rfl, zero_add] at this
    have h2 := hle a j
    rw [ring] at h2
    unfold launchArr
    split_ifs with h3 h4
    · rw [ite_eq_left h3, ← h3] at h2
      rwa [h3, add_comm, ← h3]
    · rw [ite_eq_right h3, ite_eq_left h4] at h2
      exact max_le (keep h3) (by rwa [add_comm])
    · exact keep h3

lemma sup_add_const {ι : Type*} (S : Finset ι) (f : ι → WithBot ℝ) (c : WithBot ℝ) :
    S.sup f + c = S.sup fun i => f i + c := by
  classical
  induction S using Finset.induction_on with
  | empty => exact WithBot.bot_add c
  | insert i S hi ih =>
    rw [Finset.sup_insert, Finset.sup_insert, ← ih]
    exact (max_add_add_right _ _ _).symm

lemma launchArr_sup {ι : Type*} (S : Finset ι) (σ ρ : ℝ) (o : ι → WithBot ℝ)
    (F : ι → ℤ → WithBot ℝ) (y : ℤ) :
    S.sup (fun i => o i + launchArr σ ρ a (F i) y) =
      launchArr σ ρ a (fun z => S.sup fun i => o i + F i z) y := by
  unfold launchArr
  split_ifs
  · rw [sup_add_const]
    exact Finset.sup_congr rfl fun i _ => (add_assoc _ _ _).symm
  · rw [sup_add_const, ← Finset.sup_sup]
    refine Finset.sup_congr rfl fun i _ => ?_
    change _ = max (o i + F i y) (o i + F i a + (ρ : WithBot ℝ))
    rw [add_assoc, max_add_add_left]
  · rfl

/-- The sites that reach the list or the singleton. -/
lemma exists_reach (hn : good n) (u hor : Time) (l : Ordered.Offers) : ∃ J : Finset ℤ,
    (∀ (k : Fin l.size) (z : ℤ), pval n edgeMarks u hor z (l.site k) ≠ ⊥ → z ∈ J) ∧
    ∀ z : ℤ, pval n edgeMarks u hor z l.j ≠ ⊥ → z ∈ J := by
  have h := (finite_iUnion fun k : Fin l.size =>
    finite_pval (m := edgeMarks) hn u hor (l.site k)).union
      (finite_pval (m := edgeMarks) hn u hor l.j)
  exact ⟨h.toFinset, fun k z hz => h.mem_toFinset.2 (.inl (mem_iUnion.2 ⟨k, hz⟩)),
    fun z hz => h.mem_toFinset.2 (.inr hz)⟩

lemma Close.arrivals (hn : good n) (hr : ring n a u) (hu : u ≤ hor) (hc : Close n a J s u)
    (hJ : (∀ (k : Fin l.size) (z : ℤ), pval n edgeMarks u hor z (l.site k) ≠ ⊥ → z ∈ J) ∧
      ∀ z : ℤ, pval n edgeMarks u hor z l.j ≠ ⊥ → z ∈ J) (y : ℤ) :
    dA n edgeMarks s hor l y = launchArr stay move a (dA n edgeMarks u hor l) y ∧
      dJ n edgeMarks s hor l y = launchArr stay move a (dJ n edgeMarks u hor l) y := by
  refine ⟨?_, hc.pval_below hn hr hu hJ.2 y⟩
  unfold dA
  rw [← launchArr_sup]
  exact Finset.sup_congr rfl fun k _ => by rw [hc.pval_below hn hr hu (hJ.1 k) y]

theorem arrivalsBelow : ArrivalsBelow := by
  intro n hn u hor a hu hr l
  obtain ⟨J, hJ⟩ := exists_reach hn u hor l
  obtain ⟨s₀, h0, h⟩ := exists_close hn hr J
  exact ⟨s₀, h0, fun s h1 h2 => (h s h1 h2).arrivals hn hr hu hJ⟩

/-! ### The free continuation -/

lemma pval_window (h : ∀ v, ring n y v → (v ∈ Ioc 0 s ↔ v ∈ Ioc 0 t)) :
    pval n edgeMarks 0 s x y = pval n edgeMarks 0 t x y := by
  have hw : weightsAt n edgeMarks 0 s x y = weightsAt n edgeMarks 0 t x y :=
    Set.ext fun q => exists_congr fun cs => edge_window h
  unfold pval passage
  rw [hw]

/-- Just before the ring the continuation is the one at the earlier time. -/
lemma Close.hOpen (hc : Close n a J s u) (hy : y ∈ J ∪ {a-1, a, a+1}) :
    hOpen n u y = hMax n edgeMarks s y := by
  have hw (x : ℤ) : {q | ∃ cs, Route n edgeMarks 0 y (Ioo 0 u) cs x q} =
      weightsAt n edgeMarks 0 s x y := by
    refine Set.ext fun q => exists_congr fun cs => edge_window fun v hv => ?_
    exact ⟨fun h => ⟨h.1, not_lt.1 fun h' => hc.2 v h' h.2 y hy hv⟩,
      fun h => ⟨h.1, h.2.trans_lt hc.1⟩⟩
  unfold Bar.hOpen hMax
  refine congrArg sSup (congrArg range (funext fun x => ?_))
  unfold passOpen pval passage
  rw [hw]
  rfl

/-- The continuation at a ring of `a`: a step from the one just before. -/
lemma hMax_ring (hn : good n) (hr : ring n a u) :
    hMax n edgeMarks u = contArr stay move a (hOpen n u) := by
  funext y
  obtain ⟨s₀, h0, h⟩ := exists_close hn hr {y}
  obtain ⟨s, h1, h2⟩ := exists_between h0
  have hc := h s h1 h2
  have hy : y ∈ ({y} : Finset ℤ) := Finset.mem_singleton_self y
  unfold contArr
  split_ifs with hya
  · subst hya
    rw [hc.hOpen (by simp), hc.hOpen (by simp), hc.hOpen (by simp)]
    have ring (z : ℤ) := hc.pval_ring (x := z) hn hr
    have hG := hMax_isGreatest (m := edgeMarks) hn s
    refine le_antisymm (csSup_le (range_nonempty _) ?_) ?_
    · rintro _ ⟨x, rfl⟩
      obtain ⟨z, hz⟩ := pval_cut (m := edgeMarks) hn (zero_le : 0 ≤ s) hc.1.le x y
      dsimp only
      rw [← hz, ring]
      have hz' := (hG z).2 ⟨x, rfl⟩
      split_ifs with h3 h4
      · subst h3
        exact (add_le_add_left hz' _).trans (le_max_left _ _)
      · refine le_trans ?_ (le_max_right _ _)
        rcases h4 with rfl | rfl
        · exact (add_le_add_left hz' _).trans (le_max_left _ _)
        · exact (add_le_add_left hz' _).trans (le_max_right _ _)
      · rw [WithBot.add_bot]; exact bot_le
    · have key (z : ℤ) : hMax n edgeMarks s z + pval n edgeMarks s u z y ≤
          hMax n edgeMarks u y := by
        obtain ⟨x, hx⟩ := (hG z).1
        rw [← hx]
        exact (pval_cut_le hn (zero_le : 0 ≤ s) hc.1.le x z y).trans
          ((hMax_isGreatest (m := edgeMarks) hn u y).2 ⟨x, rfl⟩)
      have k1 := key y
      have k2 := key (y-1)
      have k3 := key (y+1)
      rw [ring] at k1 k2 k3
      rw [ite_eq_left rfl] at k1
      rw [ite_eq_right (by omega), ite_eq_left (.inl rfl)] at k2
      rw [ite_eq_right (by omega), ite_eq_left (.inr rfl)] at k3
      exact max_le k1 (max_le k2 k3)
  · rw [hc.hOpen (Finset.mem_union_left _ hy)]
    unfold hMax
    refine congrArg sSup (congrArg range (funext fun x => ?_))
    exact pval_window fun v hv => ⟨fun h' => ⟨h'.1, not_lt.1 fun h3 =>
      hc.ring_other hn hr hy hya v h3 h'.2 hv⟩, fun h' => ⟨h'.1, h'.2.trans hc.1.le⟩⟩

lemma finite_launch {F : ℤ → WithBot ℝ} (σ ρ : ℝ) (a : ℤ) (hF : {y | F y ≠ ⊥}.Finite) :
    {y | launchArr σ ρ a F y ≠ ⊥}.Finite :=
  (hF.union (by simp)).subset support_launchArr

lemma finite_shift {F : ℤ → WithBot ℝ} {lab : ℤ → Option Bool} (hF : {y | F y ≠ ⊥}.Finite) :
    {y | shiftArr F lab y ≠ ⊥}.Finite :=
  (hF.union (hF.preimage (add_left_injective (1:ℤ)).injOn)).subset support_shiftArr

lemma bdd_total {F H : ℤ → WithBot ℝ} (hF : {y | F y ≠ ⊥}.Finite) :
    BddAbove (range fun y => F y + H y) :=
  (Exchange.PriceIdentity.gSup_range_finite H hF).bddAbove

/-- At the ring the shift comes first, given that a launch may be counted on either side. -/
theorem baseAtRing_of (hT : LaunchTranspose) : BaseAtRing := by
  intro n hn u hor a hr l bp
  have hF :
      {y | shiftArr (fArr n edgeMarks u hor l bp) (labAt n edgeMarks u hor l bp) y ≠ ⊥}.Finite :=
    finite_shift (finite_fArr hn)
  change gSup (shiftArr _ _) (hMax n edgeMarks u) = _
  rw [hMax_ring hn hr]
  exact hT stay move a _ _ (bdd_total hF) (bdd_total (finite_launch _ _ _ hF))

/-! ### Labels just below the ring -/

/-- The class of the better of two scores, a tie to the first. -/
def labOf (A B : ℤ → WithBot ℝ) (y : ℤ) : Option Bool :=
  if max (A y) (B y) = ⊥ then none else if A y < B y then some false else some true

/-- Labels after a launch, when an offer of the first never equals a score of the second. -/
lemma labOf_launch {A B : ℤ → WithBot ℝ} {ρ : ℝ} (y : ℤ)
    (h : A a + (ρ : WithBot ℝ) = B y → B y = ⊥) :
    labOf (launchArr stay ρ a A) (launchArr stay ρ a B) y =
      launchLab ρ a (fun z => max (A z) (B z)) (labOf A B) y := by
  have hρ (x : WithBot ℝ) : x + (ρ : WithBot ℝ) = ⊥ ↔ x = ⊥ := by
    cases x <;> simp [← WithBot.coe_add]
  have hlt (x x' : WithBot ℝ) (c : ℝ) :
      x + (c : WithBot ℝ) < x' + (c : WithBot ℝ) ↔ x < x' := by
    cases x with
    | bot => cases x' <;> simp [← WithBot.coe_add]
    | coe p =>
      cases x' with
      | bot => simp
      | coe q => rw [← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_lt_coe, WithBot.coe_lt_coe,
          add_lt_add_iff_right]
  unfold labOf
  rw [← congrFun (launchArr_max (F := A) (G := B)) y]
  by_cases h1 : y = a
  · subst h1
    have h2 : max (A y) (B y) + (stay : WithBot ℝ) = ⊥ ↔ max (A y) (B y) = ⊥ := by
      cases max (A y) (B y) <;> simp [← WithBot.coe_add]
    simp only [launchArr, launchLab, ite_true, h2, hlt]
    split_ifs <;> rfl
  by_cases h2 : y = a-1 ∨ y = a+1
  · simp only [launchArr, launchLab, h1, h2, ite_true, ite_false]
    by_cases h3 : max (A y) (B y) < max (A a) (B a) + (ρ : WithBot ℝ)
    · have h4 : max (A a) (B a) ≠ ⊥ := fun h5 => by
        rw [h5, WithBot.bot_add] at h3; exact not_lt_bot h3
      have h5 : max (max (A y) (B y)) (max (A a) (B a) + (ρ : WithBot ℝ)) ≠ ⊥ :=
        fun h6 => absurd h3 (by
          rw [le_bot_iff.1 ((le_max_right _ _).trans h6.le)]; exact not_lt_bot)
      rw [ite_eq_right h5, ite_eq_left h3, ite_eq_right h4]
      rw [← max_add_add_right] at h3
      obtain ⟨h6, h7⟩ := max_lt_iff.1 h3
      by_cases h8 : A a < B a
      · have h9 := (hlt _ _ ρ).2 h8
        rw [max_eq_right h9.le] at h6
        rw [ite_eq_left h8, ite_eq_left (lt_of_lt_of_le (max_lt h6 h9) (le_max_right _ _))]
      · have h9 := not_lt.1 (mt (hlt _ _ ρ).1 h8)
        rw [max_eq_left h9] at h7
        rw [ite_eq_right h8, ite_eq_right (not_lt.2 ((max_le h7.le h9).trans (le_max_right _ _)))]
    · have h4 : max (max (A y) (B y)) (max (A a) (B a) + (ρ : WithBot ℝ)) = max (A y) (B y) :=
        max_eq_left (not_lt.1 h3)
      rw [h4, ite_eq_right h3]
      by_cases h5 : max (A y) (B y) = ⊥
      · rw [ite_eq_left h5, ite_eq_left h5]
      rw [ite_eq_right h5, ite_eq_right h5]
      have h6 := not_lt.1 h3
      rw [← max_add_add_right] at h6
      obtain ⟨h7, h8⟩ := max_le_iff.1 h6
      by_cases h9 : A y < B y
      · rw [max_eq_right h9.le] at h7 h5
        have h10 : A a + (ρ : WithBot ℝ) < B y := h7.lt_of_ne fun h' => h5 (h h')
        rw [ite_eq_left h9, ite_eq_left ((max_lt h9 h10).trans_le (le_max_left _ _))]
      · have h9' := not_lt.1 h9
        rw [max_eq_left h9'] at h8
        rw [ite_eq_right h9, ite_eq_right (not_lt.2 ((max_le h9' h8).trans (le_max_left _ _)))]
  · simp only [launchArr, launchLab, h1, h2, ite_false]

lemma dA_value {y : ℤ} {v : ℝ} (h : dA n m r hor l y = (v : WithBot ℝ)) :
    ∃ (k : Fin l.size) (q : ℤ), v = l.offer k + q := by
  unfold dA at h
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨(⟨0, l.nonempty⟩ : Fin l.size),
    Finset.mem_univ _⟩ fun k : Fin l.size =>
      ((l.offer k : ℝ) : WithBot ℝ) + pval n m r hor y (l.site k)
  rw [hk] at h
  rcases pval_bot_or_int (n := n) (m := m) (s := r) (t := hor) (x := y) (y := l.site k)
    with h' | ⟨q, h'⟩
  · rw [h', WithBot.add_bot] at h
    exact (WithBot.coe_ne_bot h.symm).elim
  · rw [h', ← WithBot.coe_add, WithBot.coe_inj] at h
    exact ⟨k, q, h.symm⟩

/-- Off the tie prices a score of the list plus an integer never equals one of the singleton. -/
lemma no_tie {bp : ℝ} (hbp : bp ∉ tiePrices l) (i : ℤ) (y y' : ℤ)
    (h : dA n m r hor l y + ((i : ℝ) : WithBot ℝ) = dJ n m r hor l y' + (bp : WithBot ℝ)) :
    dJ n m r hor l y' + (bp : WithBot ℝ) = ⊥ := by
  by_contra h0
  have h1 : dA n m r hor l y ≠ ⊥ := fun h' => h0 (by rw [← h, h', WithBot.bot_add])
  have h2 : dJ n m r hor l y' ≠ ⊥ := fun h' => h0 (by rw [h', WithBot.bot_add])
  obtain ⟨v, hv⟩ := WithBot.ne_bot_iff_exists.1 h1
  obtain ⟨k, q, rfl⟩ := dA_value hv.symm
  obtain h3 | ⟨q', h3⟩ := pval_bot_or_int (n := n) (m := m) (s := r) (t := hor) (x := y') (y := l.j)
  · exact h2 h3
  · change dJ n m r hor l y' = _ at h3
    rw [← hv, h3, ← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_inj] at h
    refine hbp ⟨(k, q + i - q'), ?_⟩
    push_cast
    linarith

/-- Below the ring the scores and the classes are those after a launch. -/
lemma Close.below (hn : good n) (hr : ring n a u) (hu : u ≤ hor) (hc : Close n a J s u)
    (hJ : (∀ (k : Fin l.size) (z : ℤ), pval n edgeMarks u hor z (l.site k) ≠ ⊥ → z ∈ J) ∧
      ∀ z : ℤ, pval n edgeMarks u hor z l.j ≠ ⊥ → z ∈ J) {bp : ℝ} (hbp : bp ∉ tiePrices l) :
    fArr n edgeMarks s hor l bp = launchArr stay move a (fArr n edgeMarks u hor l bp) ∧
      labAt n edgeMarks s hor l bp =
        launchLab move a (fArr n edgeMarks u hor l bp) (labAt n edgeMarks u hor l bp) := by
  have hA := funext fun y => (hc.arrivals hn hr hu hJ y).1
  have hB : (fun y => dJ n edgeMarks s hor l y + (bp : WithBot ℝ)) =
      launchArr stay move a fun y => dJ n edgeMarks u hor l y + (bp : WithBot ℝ) :=
    funext fun y => by rw [(hc.arrivals hn hr hu hJ y).2, launchArr_add]
  constructor
  · funext y
    change max (dA n edgeMarks s hor l y) ((fun y => dJ n edgeMarks s hor l y + _) y) = _
    rw [hA, hB]
    exact (congrFun launchArr_max y).symm
  · funext y
    change labOf (dA n edgeMarks s hor l) (fun y => dJ n edgeMarks s hor l y + _) y = _
    rw [hA, hB]
    refine labOf_launch y fun h => no_tie hbp 3 a y ?_
    rw [← h]
    norm_num [move]

theorem baseBelow : BaseBelow := by
  intro n hn u hor a hu hr l bp hbp
  obtain ⟨J, hJ⟩ := exists_reach hn u hor l
  set P := shiftArr (launchArr stay move a (fArr n edgeMarks u hor l bp))
    (launchLab move a (fArr n edgeMarks u hor l bp) (labAt n edgeMarks u hor l bp)) with hP
  have hF : {y | P y ≠ ⊥}.Finite := finite_shift (finite_launch _ _ _ (finite_fArr hn))
  obtain ⟨s₀, h0, h⟩ := exists_close hn hr (J ∪ hF.toFinset)
  refine ⟨s₀, h0, fun s h1 h2 => ?_⟩
  have hc := h s h1 h2
  obtain ⟨e1, e2⟩ := hc.below hn hr hu
    ⟨fun k z hz => Finset.mem_union_left _ (hJ.1 k z hz),
      fun z hz => Finset.mem_union_left _ (hJ.2 z hz)⟩ hbp
  unfold baseBot baseArr
  rw [e1, e2, ← hP]
  change _ = gSup P (Bar.hOpen n u)
  refine congrArg sSup (congrArg range (funext fun y => ?_))
  by_cases hy : P y = ⊥
  · rw [hy, WithBot.bot_add, WithBot.bot_add]
  · rw [hc.hOpen (Finset.mem_union_left _ (Finset.mem_union_right _ (hF.mem_toFinset.2 hy)))]

end Values

end TetrominoDeposition.Bar
