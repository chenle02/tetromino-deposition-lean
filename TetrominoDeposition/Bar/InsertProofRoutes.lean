/-
Upright bar, edge-first. Route formulas for one insertion, including ties.
Only the old clocks need to be good. At a common time the first step consumes
the right endpoint, and the remaining window is open.
-/
module

public import TetrominoDeposition.Bar.InsertTarget

@[expose] public section
noncomputable section

open Set
open scoped NNReal Classical

namespace TetrominoDeposition.Bar

open Graphical hiding top
open Cell
open Ages.Insert (addRing)
open Exchange.PriceTable
open Exchange.PriceTable.DoubleRing (top)

namespace InsertProof

variable {n : Counts} {s u t : Time} {x y z q : ℤ} {w w' : Set Time} {cs : List ℤ}

private lemma data :
    footprint ((1,true) : Mark) = {0} ∧ readers ((1,true) : Mark) = {-1,0,1} ∧
    ∀ c ∈ readers ((1,true) : Mark), weight ((1,true) : Mark) 0 c = if c = 0 then 4 else 3 := by
  decide

private lemma cover_ring (v : Time) : cover n edgeMarks y v ↔ ring n y v := by
  constructor
  · rintro ⟨a, g, ⟨hr, rfl⟩, hf⟩
    simp only [edgeMarks, barMarks, data.1, Finset.mem_singleton, sub_eq_zero] at hf
    exact hf ▸ hr
  · intro hr
    exact ⟨y, _, ⟨hr, rfl⟩, by simp [edgeMarks, barMarks, data.1]⟩

/-- Only the rings of the entry site matter in the initial window. -/
private lemma window (h : ∀ v, ring n y v → (v ∈ w ↔ v ∈ w')) :
    Route n edgeMarks s y w cs x q ↔ Route n edgeMarks s y w' cs x q := by
  have one : ∀ {A B : Set Time}, (∀ v, ring n y v → (v ∈ A ↔ v ∈ B)) →
      Route n edgeMarks s y A cs x q → Route n edgeMarks s y B cs x q := by
    intro A B he hR
    cases hR with
    | stop none =>
      exact Route.stop fun v hv hc => none v ((he v ((cover_ring v).mp hc)).mpr hv) hc
    | @step _ _ v a g c rest _ k hv fire hit last read tail =>
      have hr := (cover_ring v).mp (show cover n edgeMarks y v from ⟨a, g, fire, hit⟩)
      exact Route.step ((he v hr).mp hv) fire hit
        (fun r hr hc => last r ((he r ((cover_ring r).mp hc)).mpr hr) hc) read tail
  exact ⟨one h, one fun v hv => (h v hv).symm⟩

private def before (n : Counts) (s u : Time) (x y : ℤ) : Set ℤ :=
  {q | ∃ cs, Route n edgeMarks s y (Ioo s u) cs x q}

private lemma quiet {p : Time} (hpu : p < u) (hq : ∀ v, p < v → v < u → ¬ ring n y v) :
    before n s u x y = weightsAt n edgeMarks s p x y := by
  ext q
  apply exists_congr
  intro cs
  exact window fun v hr =>
    ⟨fun hv => ⟨hv.1, not_lt.mp fun hpv => hq v hpv hv.2 hr⟩,
      fun hv => ⟨hv.1, hv.2.trans_lt hpu⟩⟩

private lemma quiet_count (hn : good n) {p : Time} (hpu : p < u)
    (hq : openCount (n y) u ≤ n y p) : before n s u x y = weightsAt n edgeMarks s p x y := by
  apply quiet hpu
  intro v hpv hvu hr
  rw [open_read (hn.1 y).1 (hn.1 y).2.1] at hq
  have h1 : n y v ≤ Function.leftLim (n y) u := (hn.1 y).2.1.le_leftLim hvu
  have h2 : n y p ≤ Function.leftLim (n y) v := (hn.1 y).2.1.le_leftLim hpv
  exact not_lt.mpr (h1.trans (hq.trans h2)) hr.2

/-- A finite value is realized, and each route is dominated by a finite value.
This formulation also covers an empty set of routes. -/
private structure Attains (A : Set ℤ) (p : WithBot ℤ) : Prop where
  mem : ∀ a : ℤ, p = ↑a → a ∈ A
  dom : ∀ a ∈ A, ∃ b : ℤ, p = ↑b ∧ a ≤ b

private lemma Attains.eq {A : Set ℤ} {p : WithBot ℤ} (h : Attains A p) : top A = p := by
  cases p with
  | bot =>
    have hem : ¬ A.Nonempty := by
      rintro ⟨a, ha⟩
      obtain ⟨b, hb, -⟩ := h.dom a ha
      simp at hb
    simp [top, hem]
  | coe b =>
    have hb := h.mem b rfl
    have best : IsGreatest A b := by
      refine ⟨hb, fun a ha => ?_⟩
      obtain ⟨c, hc, hac⟩ := h.dom a ha
      rwa [WithBot.coe_inj.mp hc]
    unfold top
    rw [ite_eq_left (show A.Nonempty from ⟨b, hb⟩), best.csSup_eq]

private lemma Attains.union {A B : Set ℤ} {p r : WithBot ℤ}
    (h : Attains A p) (k : Attains B r) : Attains (A ∪ B) (max p r) := by
  constructor
  · intro a ha
    rcases le_total p r with hpr | hrp
    · exact Or.inr (k.mem a ((max_eq_right hpr).symm.trans ha))
    · exact Or.inl (h.mem a ((max_eq_left hrp).symm.trans ha))
  · intro a ha
    have hle : (a : WithBot ℤ) ≤ max p r := by
      rcases ha with ha | ha
      · obtain ⟨b, rfl, hab⟩ := h.dom a ha
        exact le_max_of_le_left (WithBot.coe_le_coe.mpr hab)
      · obtain ⟨b, rfl, hab⟩ := k.dom a ha
        exact le_max_of_le_right (WithBot.coe_le_coe.mpr hab)
    generalize max p r = m at *
    cases m with
    | bot => simp at hle
    | coe b => exact ⟨b, rfl, WithBot.coe_le_coe.mp hle⟩

private lemma Attains.shift {A : Set ℤ} {p : WithBot ℤ}
    (h : Attains A p) (c : ℤ) : Attains ((fun k => c + k) '' A) (p + ↑c) := by
  constructor
  · intro a ha
    cases p with
    | bot => simp at ha
    | coe b =>
      rw [← WithBot.coe_add, WithBot.coe_inj] at ha
      exact ⟨b, h.mem b rfl, (add_comm _ _).trans ha⟩
  · rintro _ ⟨a, ha, rfl⟩
    obtain ⟨b, rfl, hab⟩ := h.dom a ha
    exact ⟨b + c, (WithBot.coe_add _ _).symm, by dsimp; omega⟩

private lemma attained (hn : good n) (hst : s ≤ t) :
    Attains (weightsAt n edgeMarks s t x y) (passage n edgeMarks s t x y) := by
  refine ⟨fun _ ha => ((passage_coe hn hst).mp ha).1, fun a ha => ?_⟩
  obtain ⟨b, hb, -⟩ := optimal_weight hn hst (b := edgeMarks) (x := x) (y := y)
    (by rw [ne_eq, passage_bot]; exact ne_empty_iff_nonempty.mpr ⟨a, ha⟩)
  exact ⟨b, hb, ((passage_coe hn hst).mp hb).2 ha⟩

private lemma before_attained (hn : good n) (hsu : s < u) :
    Attains (before n s u x y) (passOpen n s u x y) := by
  obtain ⟨p, hsp, hpu, hq⟩ := DoubleRing.quiet_exists hn.1 hsu y
  change Attains _ (top (before n s u x y))
  rw [quiet_count hn hpu hq]
  exact attained hn hsp

private lemma at_ring (hsu : s < u) (hr : ring n y u) :
    q ∈ weightsAt n edgeMarks s u x y ↔
      ∃ c ∈ readers ((1,true) : Mark), ∃ k ∈ before n s u x (y+c),
        q = weight ((1,true) : Mark) 0 c + k := by
  have hu : u ∈ Ioc s u := ⟨hsu, le_rfl⟩
  constructor
  · rintro ⟨cs, h⟩
    cases h with
    | stop none => exact (none u hu ((cover_ring u).mpr hr)).elim
    | @step _ _ v a g c rest _ k hv fire hit last read tail =>
      obtain ⟨_, rfl⟩ := fire
      have ha : y = a := by
        simpa only [edgeMarks, barMarks, data.1, Finset.mem_singleton, sub_eq_zero] using hit
      subst a
      have hvu := le_antisymm hv.2 (last u hu ((cover_ring u).mpr hr))
      subst v
      exact ⟨c, read, k, ⟨rest, tail⟩, by rw [sub_self]; rfl⟩
  · rintro ⟨c, hc, k, ⟨cs, tail⟩, rfl⟩
    have h := Route.step (n := n) (b := edgeMarks) (x := y) hu (g := (1,true))
      ⟨hr, rfl⟩ (by simp [data.1]) (fun _ hv _ => hv.2) hc tail
    rw [sub_self] at h
    exact ⟨_, h⟩

private lemma three (hsu : s < u) (hr : ring n y u) :
    weightsAt n edgeMarks s u x y =
      ((fun k => 4 + k) '' before n s u x y) ∪
        (((fun k => 3 + k) '' before n s u x (y-1)) ∪
         ((fun k => 3 + k) '' before n s u x (y+1))) := by
  ext q
  rw [at_ring hsu hr]
  simp only [data.2.1, Finset.mem_insert, Finset.mem_singleton, mem_union, mem_image]
  constructor
  · rintro ⟨c, hc, k, hk, hq⟩
    rw [data.2.2 c (by rw [data.2.1]; simpa only [Finset.mem_insert, Finset.mem_singleton])] at hq
    rcases hc with rfl | rfl | rfl
    · exact Or.inr (Or.inl ⟨k, by simpa only [sub_eq_add_neg] using hk, by simpa using hq.symm⟩)
    · exact Or.inl ⟨k, by simpa using hk, by simpa using hq.symm⟩
    · exact Or.inr (Or.inr ⟨k, hk, by simpa using hq.symm⟩)
  · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩)
    · exact ⟨0, by simp, k, by simpa using hk, rfl⟩
    · exact ⟨-1, by simp, k, by simpa only [sub_eq_add_neg] using hk, rfl⟩
    · exact ⟨1, by simp, k, hk, rfl⟩

/-- The input to the final step can be read on another set of clocks. -/
private lemma endpoint {m : Counts} (hsu : s < u)
    (hb : ∀ w, Attains (before m s u x w) (passOpen n s u x w)) :
    Attains (weightsAt m edgeMarks s u x y)
      (if ring m y u then ringValue n s u x y else passOpen n s u x y) := by
  split
  · next hr =>
    rw [three hsu hr]
    exact ((hb y).shift 4).union (((hb (y-1)).shift 3).union ((hb (y+1)).shift 3))
  · next hr =>
    have h : weightsAt m edgeMarks s u x y = before m s u x y := by
      ext a
      apply exists_congr
      intro cs
      refine window fun v hv => ⟨fun h => ⟨h.1, lt_of_le_of_ne h.2 ?_⟩, fun h => ⟨h.1, h.2.le⟩⟩
      rintro rfl
      exact hr hv
    rw [h]
    exact hb y

private lemma transfer (hn : good n) (hw : ∀ v ∈ w, 0 < v ∧ v ≠ u)
    (hsub : ∀ v ∈ w, Ioo s v ⊆ w) :
    Route (addRing z u n) edgeMarks s y w cs x q ↔ Route n edgeMarks s y w cs x q := by
  let D := {v : Time | 0 < v ∧ v ≠ u}
  have hf : ∀ a v g, v ∈ D →
      (fires (addRing z u n) edgeMarks a v g ↔ fires n edgeMarks a v g) :=
    fun _ _ _ hv => and_congr (InsertRouteEq.ring_add_of_ne hn.1 z u hv.1 hv.2) Iff.rfl
  have hc : ∀ a v, v ∈ D →
      (cover (addRing z u n) edgeMarks a v ↔ cover n edgeMarks a v) := by
    intro a v hv
    rw [cover_ring, cover_ring]
    exact InsertRouteEq.ring_add_of_ne hn.1 z u hv.1 hv.2
  exact ⟨fun h => InsertRouteEq.route_transfer_dir hf hc s h hw hsub,
    fun h => InsertRouteEq.route_transfer_dir (fun a v g hv => (hf a v g hv).symm)
      (fun a v hv => (hc a v hv).symm) s h hw hsub⟩

private lemma avoid_open (hn : good n) : before (addRing z u n) s u x y = before n s u x y := by
  ext q
  exact exists_congr fun _ => transfer hn (fun _ hv => ⟨bot_le.trans_lt hv.1, hv.2.ne⟩)
    (fun _ hv => Ioo_subset_Ioo_right hv.2.le)

private lemma avoid_closed (hn : good n) (ha : u ≤ s ∨ t < u) :
    weightsAt (addRing z u n) edgeMarks s t x y = weightsAt n edgeMarks s t x y := by
  ext q
  refine exists_congr fun _ => transfer hn (fun v hv => ⟨bot_le.trans_lt hv.1, ?_⟩)
    (fun _ hv _ h => ⟨h.1, h.2.le.trans hv.2⟩)
  rcases ha with h | h
  · exact (h.trans_lt hv.1).ne'
  · exact (hv.2.trans_lt h).ne

private lemma inserted (hn : good n) (hsu : s < u) :
    Attains (weightsAt (addRing z u n) edgeMarks s u x y)
      (if ring n y u ∨ y = z then ringValue n s u x y else passOpen n s u x y) := by
  have h := endpoint (m := addRing z u n) (n := n) (x := x) (y := y) hsu
    (fun w => by rw [avoid_open hn]; exact before_attained hn hsu)
  by_cases hr : ring n y u ∨ y = z <;>
    simpa only [DoubleRing.ring_insert hn.1 (bot_le.trans_lt hsu), hr, ite_true, ite_false] using h

private lemma inserted_attained (hn : good n) (hsu : s < u) :
    Attains (weightsAt (addRing z u n) edgeMarks s u x y)
      (passage (addRing z u n) edgeMarks s u x y) := by
  change Attains _ (top (weightsAt _ _ _ _ _ _))
  rw [(inserted hn hsu).eq]
  exact inserted hn hsu

end InsertProof

open InsertProof

theorem ringValue_eq : RingValue := by
  intro n hn s u hsu x y
  exact (endpoint (m := n) (n := n) (x := x) (y := y) hsu
    (fun _ => before_attained hn hsu)).eq

theorem openByPast : OpenByPast := by
  intro n hn
  constructor
  · intro s u hsu x y
    have h : {v | BarBefore n s u x y v} = {v : ℤ | passOpen n s u x y = ↑v} := by
      ext v
      constructor
      · rintro ⟨p, _, hpu, hq, hv⟩
        change top (before n s u x y) = ↑v
        rw [quiet_count hn hpu hq]
        exact hv
      · intro hv
        obtain ⟨p, hsp, hpu, hq⟩ := DoubleRing.quiet_exists hn.1 hsu y
        refine ⟨p, hsp, hpu, hq, ?_⟩
        change top (before n s u x y) = ↑v at hv
        rwa [quiet_count hn hpu hq] at hv
    rw [h]
    cases passOpen n s u x y with
    | bot => simp [top]
    | coe a => simp [top]
  · intro s u y hsu hq
    unfold hOpen hMax
    apply congrArg sSup
    apply congrArg range
    funext x
    have h : passOpen n 0 u x y = passage n edgeMarks 0 s x y :=
      congrArg top (quiet hsu hq)
    rw [h]
    rfl

theorem insertAvoid : InsertAvoid := by
  intro n hn z u s t x y
  exact ⟨fun ha => congrArg top (avoid_closed hn ha), congrArg top (avoid_open hn)⟩

theorem insertValue : InsertValue := by
  intro n hn z s u hsu x y
  refine ⟨(inserted hn hsu).eq, ?_⟩
  intro t hut
  apply DoubleRing.passage_top
  · rintro _ ⟨w, a, d, ha, hd, rfl⟩
    obtain ⟨e, he⟩ := (inserted_attained hn hsu).mem a ha
    have hd' : d ∈ weightsAt (addRing z u n) edgeMarks u t w y := by
      rw [avoid_closed hn (Or.inl le_rfl)]
      exact (attained hn hut).mem d hd
    obtain ⟨l, hl⟩ := hd'
    exact ⟨l ++ e, join_route hsu.le hut hl he⟩
  · rintro q ⟨cs, hcs⟩
    obtain ⟨w, l, e, a, d, hl, he, -, rfl⟩ := cut_route hsu.le hut hcs
    obtain ⟨a', ha, haa⟩ := (inserted_attained (z := z) (x := x) (y := w) hn hsu).dom a ⟨e, he⟩
    have hd : d ∈ weightsAt n edgeMarks u t w y := by
      rw [← avoid_closed (z := z) (u := u) hn (Or.inl le_rfl)]
      exact ⟨l, hl⟩
    obtain ⟨d', hd', hdd⟩ := (attained hn hut).dom d hd
    exact ⟨a' + d', ⟨w, a', d', ha, hd', rfl⟩, by omega⟩

end TetrominoDeposition.Bar
