/-
Le Chen. Proofs of the statements of Bar/SampleMeasTarget.lean: scores and winners are
attained, and scores, winners, the meeting and the easy fields of the family are measurable.
The first four statements are proved outright, for any marks. `familyMeas_of` proves the fifth
from `BarRewardMeas` (Bar/HistoryTarget.lean), which is proved in its own file. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Bar.SampleMeasTarget
public import TetrominoDeposition.Bar.PriceBound
public import TetrominoDeposition.Cell.PassageClosure
public import TetrominoDeposition.Exchange.PriceTable.PosMeas
public import TetrominoDeposition.Exchange.PriceTable.SizesMeas
public import TetrominoDeposition.Exchange.PriceTable.CountedMeas
public import TetrominoDeposition.Mix.PathCount

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped NNReal Classical

namespace TetrominoDeposition.Bar

open Graphical Cell
open Exchange.PriceTable (WbMeas)

universe u

/-! ### Attained values -/

section Values

variable {n : Counts} {m : Marks} {s r t hor : Time} {x y : ℤ} {l : Ordered.Offers}

lemma pval_coe {q : ℤ} : pval n m s t x y = ((q : ℝ) : WithBot ℝ) ↔
    passage n m s t x y = (q : WithBot ℤ) := by
  unfold pval
  cases passage n m s t x y with
  | bot =>
    exact ⟨fun h => (WithBot.coe_ne_bot h.symm).elim, fun h => (WithBot.coe_ne_bot h.symm).elim⟩
  | coe a =>
    change ((a : ℝ) : WithBot ℝ) = ((q : ℝ) : WithBot ℝ) ↔ _
    rw [WithBot.coe_inj, WithBot.coe_inj, Int.cast_inj]

lemma pval_bot_or_int :
    pval n m s t x y = ⊥ ∨ ∃ q : ℤ, pval n m s t x y = ((q : ℝ) : WithBot ℝ) := by
  unfold pval
  cases passage n m s t x y with
  | bot => exact .inl rfl
  | coe a => exact .inr ⟨a, rfl⟩

/-- A best path is cut at any time between its ends. -/
lemma pval_cut (hn : good n) (h1 : s ≤ r) (h2 : r ≤ t) (x y : ℤ) :
    ∃ w, pval n m s r x w + pval n m r t w y = pval n m s t x y := by
  obtain ⟨U, -, hU⟩ := passageComposition
  obtain ⟨w, hw⟩ :=
    ((((hU n hn m).2 s t (h1.trans h2) y).2.2.1 x).2.2.2 r ⟨h1, h2⟩).2.1
  refine ⟨w, ?_⟩
  dsimp only at hw
  unfold pval
  rw [← hw]
  cases passage n m s r x w with
  | bot => rfl
  | coe a =>
    cases passage n m r t w y with
    | bot => rfl
    | coe b => exact congrArg WithBot.some (Int.cast_add a b).symm

lemma hMax_isGreatest (hn : good n) (r : Time) (y : ℤ) :
    IsGreatest (range fun x : ℤ => pval n m 0 r x y) (hMax n m r y) := by
  have hf : (range fun x : ℤ => pval n m 0 r x y).Finite :=
    Exchange.PriceIdentity.range_finite_of_support_finite (finite_pval hn 0 r y)
  exact ⟨(range_nonempty _).csSup_mem hf, fun _ h => le_csSup hf.bddAbove h⟩

lemma mABot_ne_bot (hn : good n) : mABot n m hor l ≠ ⊥ :=
  Exchange.PriceTable.finset_sup_ne_bot _ _ ⟨⟨0, l.nonempty⟩, Finset.mem_univ _⟩ fun k _ h =>
    ((WbMeas.add_bot_iff _ _).1 h).elim WithBot.coe_ne_bot (hMax_ne_bot hn (l.site k))

theorem scoresAttained : ScoresAttained := fun _ _ hn =>
  ⟨hMax_isGreatest hn, fun _ l =>
    ⟨fun i => hMax_ne_bot hn i, mABot_ne_bot hn, hMax_ne_bot hn l.j⟩⟩

theorem winnersFinite : WinnersFinite := by
  intro n m hn s hor hs l
  have hA : ∀ w ∈ winSitesA n m hor l s, ∃ k : Fin l.size, passage n m s hor w (l.site k) ≠ ⊥ := by
    rintro w ⟨k, x, h⟩
    refine ⟨k, pval_ne_bot_iff.1 fun h0 => mABot_ne_bot (m := m) (hor := hor) (l := l) hn ?_⟩
    rw [← h, h0]
    exact (WbMeas.add_bot_iff _ _).2 (.inr rfl)
  have hJ : ∀ w ∈ winSitesJ n m hor l s, passage n m s hor w l.j ≠ ⊥ := by
    rintro w ⟨x, h⟩
    refine pval_ne_bot_iff.1 fun h0 => hMax_ne_bot (m := m) (r := hor) hn l.j ?_
    change mJBot n m hor l = ⊥
    rw [← h, h0]
    exact (WbMeas.add_bot_iff _ _).2 (.inr rfl)
  refine ⟨(finite_iUnion fun k : Fin l.size => starts_finite (b := m) (y := l.site k) hn hs).subset
    fun w hw => mem_iUnion.2 (hA w hw), ?_, (starts_finite hn hs).subset hJ, ?_, hA, hJ⟩
  · obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ
      ⟨(⟨0, l.nonempty⟩ : Fin l.size), Finset.mem_univ _⟩
      (fun k => ((l.offer k : ℝ) : WithBot ℝ) + sMax n m hor (l.site k))
    obtain ⟨x, hx⟩ := (hMax_isGreatest (m := m) hn hor (l.site k)).1
    obtain ⟨w, hw⟩ := pval_cut (m := m) hn bot_le hs x (l.site k)
    refine ⟨w, k, x, ?_⟩
    rw [add_assoc]
    exact (congrArg (((l.offer k : ℝ) : WithBot ℝ) + ·) (hw.trans hx)).trans hk.symm
  · obtain ⟨x, hx⟩ := (hMax_isGreatest (m := m) hn hor l.j).1
    obtain ⟨w, hw⟩ := pval_cut (m := m) hn bot_le hs x l.j
    exact ⟨w, x, hw.trans hx⟩

end Values

/-! ### Measurable models -/

section Models

variable {Ω : Type u} [MeasurableSpace Ω] {N : Ω → Counts} {M : Ω → Marks} {S : Set Ω}

/-- A value that is vacant or an integer has a measurable model once each integer is tested. -/
lemma model_of_int {G : Ω → WithBot ℝ}
    (hq : ∀ q : ℤ, MeasurableSet {ω | ω ∈ S ∧ G ω = ((q : ℝ) : WithBot ℝ)})
    (hG : ∀ ω ∈ S, G ω = ⊥ ∨ ∃ q : ℤ, G ω = ((q : ℝ) : WithBot ℝ)) :
    Nonempty (WbMeas S G) := by
  let A : ℤ → Set Ω := fun q => {ω | ω ∈ S ∧ G ω = ((q : ℝ) : WithBot ℝ)}
  let g : Ω → ℤ := fun ω => if h : ∃ q, ω ∈ A q then h.choose else 0
  have huniq {ω : Ω} {a b : ℤ} (ha : ω ∈ A a) (hb : ω ∈ A b) : a = b := by
    have h := ha.2.symm.trans hb.2
    rwa [WithBot.coe_inj, Int.cast_inj] at h
  have hgA {ω : Ω} {q : ℤ} (h : ω ∈ A q) : g ω = q := by
    have he : ∃ q, ω ∈ A q := ⟨q, h⟩
    simp only [g, dite_eq_left he]
    exact huniq he.choose_spec h
  have hg0 {ω : Ω} (h : ¬ ∃ q, ω ∈ A q) : g ω = 0 := dite_eq_right h
  have hU : MeasurableSet (⋃ q, A q) := .iUnion hq
  have hg : Measurable g := by
    refine measurable_to_countable' fun y => ?_
    have he : g ⁻¹' {y} = A y ∪ ((⋃ q, A q)ᶜ ∩ {_ω | y = 0}) := by
      ext ω
      simp only [mem_preimage, mem_singleton_iff, mem_union, mem_inter_iff, mem_compl_iff,
        mem_iUnion, mem_ofPred_eq]
      by_cases h : ∃ q, ω ∈ A q
      · obtain ⟨q, h'⟩ := h
        rw [hgA h']
        exact ⟨fun e => .inl (e ▸ h'), fun e => e.elim (huniq h') fun e => (e.1 ⟨q, h'⟩).elim⟩
      · rw [hg0 h]
        exact ⟨fun e => .inr ⟨h, e.symm⟩, fun e => e.elim (fun e => (h ⟨y, e⟩).elim) (·.2.symm)⟩
    rw [he]
    exact (hq y).union (hU.compl.inter (.const _))
  refine ⟨⟨(⋃ q, A q)ᶜ, fun ω => (g ω : ℝ), hU.compl, (measurable_of_countable _).comp hg,
    fun ω hω => ?_, fun ω hω => ?_⟩⟩
  · rw [mem_compl_iff, mem_iUnion]
    constructor
    · rintro h ⟨q, hq⟩
      exact WithBot.coe_ne_bot (hq.2.symm.trans h)
    · exact fun h => (hG ω hω).resolve_right fun ⟨q, hq⟩ => h ⟨q, hω, hq⟩
  · rcases hG ω hω with h | ⟨q, h⟩
    · rw [hg0 fun ⟨q, hq⟩ => WithBot.coe_ne_bot (hq.2.symm.trans h), h]
      simp
    · rw [hgA (q := q) ⟨hω, h⟩, h, WithBot.unbotD_coe]

/-- Each integer value of a passage is a measurable event. -/
lemma passage_event (hN : Measurable N) (hM : Measurable M) (hS : MeasurableSet S)
    (hg : ∀ ω ∈ S, good (N ω)) (s t : Time) (x y q : ℤ) :
    MeasurableSet {ω | ω ∈ S ∧ passage (N ω) (M ω) s t x y = (q : WithBot ℤ)} := by
  rcases le_or_gt s t with hst | hst
  · obtain ⟨U, hC, hU⟩ := passageComposition
    have hUm (h : Profile ℝ) : Measurable fun ω => U (N ω) (M ω) s h t y := by
      obtain ⟨read, hr, he⟩ := hC s t y
      have hp : Measurable fun ω => (stopped (N ω) (M ω) t, h) :=
        ((Exchange.PriceTable.stopped_meas t).comp (hN.prodMk hM)).prodMk measurable_const
      have e : (fun ω => U (N ω) (M ω) s h t y) = read ∘ fun ω => (stopped (N ω) (M ω) t, h) :=
        funext fun ω => he _ _ _
      exact e ▸ hr.comp hp
    have he : {ω | ω ∈ S ∧ passage (N ω) (M ω) s t x y = (q : WithBot ℤ)} =
        S ∩ ⋃ K : ℕ, ⋂ k : ℕ, {_ω | K ≤ k}ᶜ ∪
          {ω | U (N ω) (M ω) s (fun z : ℤ => if z = x then (0:ℝ) else -(k : ℝ)) t y = (q : ℝ)} := by
      ext ω
      simp only [mem_inter_iff, mem_iUnion, mem_iInter, mem_union, mem_compl_iff, mem_ofPred_eq,
        ← imp_iff_not_or]
      refine and_congr_right fun hω => ?_
      have h := (hU (N ω) (hg ω hω) (M ω)).2 s t hst y
      exact ⟨Exchange.PriceTable.U_ev_of_passage (hg ω hω) hst h.2.2.2.1 h.1,
        Exchange.PriceTable.passage_eq_of_U_ev (hg ω hω) hst h.2.2.2.1 h.1⟩
    rw [he]
    exact hS.inter (.iUnion fun K => .iInter fun k =>
      (MeasurableSet.const _).compl.union ((hUm _) (measurableSet_singleton _)))
  · simp only [Exchange.PriceTable.passage_lt hst]
    exact hS.inter (.const _)

lemma pval_model (hN : Measurable N) (hM : Measurable M) (hS : MeasurableSet S)
    (hg : ∀ ω ∈ S, good (N ω)) (s t : Time) (x y : ℤ) :
    Nonempty (WbMeas S fun ω => pval (N ω) (M ω) s t x y) :=
  model_of_int (fun q => by simpa only [pval_coe] using passage_event hN hM hS hg s t x y q)
    fun _ _ => pval_bot_or_int

lemma hMax_model (hN : Measurable N) (hM : Measurable M) (hS : MeasurableSet S)
    (hg : ∀ ω ∈ S, good (N ω)) (r : Time) (y : ℤ) :
    Nonempty (WbMeas S fun ω => hMax (N ω) (M ω) r y) := by
  refine model_of_int (fun q => ?_) fun ω hω => ?_
  · have he : {ω | ω ∈ S ∧ hMax (N ω) (M ω) r y = ((q : ℝ) : WithBot ℝ)} =
        (⋃ x : ℤ, {ω | ω ∈ S ∧ pval (N ω) (M ω) 0 r x y = ((q : ℝ) : WithBot ℝ)}) ∩
          ⋂ x : ℤ, {ω | ω ∈ S ∧ pval (N ω) (M ω) 0 r x y ≤ ((q : ℝ) : WithBot ℝ)} := by
      ext ω
      simp only [mem_inter_iff, mem_iUnion, mem_iInter, mem_ofPred_eq]
      constructor
      · rintro ⟨hω, h⟩
        have hG := hMax_isGreatest (m := M ω) (hg ω hω) r y
        rw [h] at hG
        obtain ⟨x, hx⟩ := hG.1
        exact ⟨⟨x, hω, hx⟩, fun x => ⟨hω, hG.2 ⟨x, rfl⟩⟩⟩
      · rintro ⟨⟨x, hω, hx⟩, h⟩
        refine ⟨hω, (hMax_isGreatest (m := M ω) (hg ω hω) r y).unique ⟨⟨x, hx⟩, ?_⟩⟩
        rintro _ ⟨x', rfl⟩
        exact (h x').2
    have w (x : ℤ) := (pval_model hN hM hS hg 0 r x y).some
    rw [he]
    exact (MeasurableSet.iUnion fun x => WbMeas.eqMeas hS (w x) (WbMeas.constW (q : ℝ))).inter
      (.iInter fun x => WbMeas.leMeas hS (w x) (WbMeas.constW (q : ℝ)))
  · obtain ⟨x, hx⟩ := (hMax_isGreatest (m := M ω) (hg ω hω) r y).1
    simp only [← hx]
    exact pval_bot_or_int

lemma mABot_model (hN : Measurable N) (hM : Measurable M) (hS : MeasurableSet S)
    (hg : ∀ ω ∈ S, good (N ω)) (hor : Time) (l : Ordered.Offers) :
    Nonempty (WbMeas S fun ω => mABot (N ω) (M ω) hor l) :=
  WbMeas.finSupW Finset.univ fun k : Fin l.size =>
    WbMeas.addW (WbMeas.constW (l.offer k)) (hMax_model hN hM hS hg hor (l.site k)).some

theorem scoresMeas : ScoresMeas.{u} := fun _ _ _ _ _ hN hM hS hg =>
  ⟨pval_model hN hM hS hg, fun hor l =>
    ⟨mABot_model hN hM hS hg hor l, hMax_model hN hM hS hg hor l.j⟩⟩

theorem winnersMeas : WinnersMeas.{u} := by
  intro Ω _ N M S hN hM hS hg l
  have hsite (hor s : Time) (w : ℤ) :
      MeasurableSet {ω | ω ∈ S ∧ w ∈ winSitesA (N ω) (M ω) hor l s} ∧
      MeasurableSet {ω | ω ∈ S ∧ w ∈ winSitesJ (N ω) (M ω) hor l s} := by
    have p (s t : Time) (x y : ℤ) := (pval_model hN hM hS hg s t x y).some
    constructor
    · have he : {ω | ω ∈ S ∧ w ∈ winSitesA (N ω) (M ω) hor l s} = ⋃ (k : Fin l.size) (x : ℤ),
          {ω | ω ∈ S ∧ ((l.offer k : ℝ) : WithBot ℝ) + pval (N ω) (M ω) 0 s x w +
            pval (N ω) (M ω) s hor w (l.site k) = mABot (N ω) (M ω) hor l} := by
        ext ω
        simp only [winSitesA, mem_iUnion, mem_ofPred_eq, exists_and_left]
      rw [he]
      exact .iUnion fun k => .iUnion fun x => WbMeas.eqMeas hS
        (((WbMeas.constW (l.offer k)).addW (p 0 s x w)).addW (p s hor w (l.site k)))
        (mABot_model hN hM hS hg hor l).some
    · have he : {ω | ω ∈ S ∧ w ∈ winSitesJ (N ω) (M ω) hor l s} = ⋃ x : ℤ,
          {ω | ω ∈ S ∧ pval (N ω) (M ω) 0 s x w + pval (N ω) (M ω) s hor w l.j =
            mJBot (N ω) (M ω) hor l} := by
        ext ω
        simp only [winSitesJ, mem_iUnion, mem_ofPred_eq, exists_and_left]
      rw [he]
      exact .iUnion fun x => WbMeas.eqMeas hS ((p 0 s x w).addW (p s hor w l.j))
        (hMax_model hN hM hS hg hor l.j).some
  have hpos (hor s : Time) (hs : s ≤ hor) :
      MeasurableSet {ω | ω ∈ S ∧ posA (N ω) (M ω) hor l s = posJ (N ω) (M ω) hor l s} := by
    have h (ω : Ω) (hω : ω ∈ S) := winnersFinite (N ω) (M ω) (hg ω hω) s hor hs l
    exact Exchange.PriceTable.sSupInt_eq2_meas hS (fun ω hω => (h ω hω).2.1)
      (fun ω hω => (h ω hω).1.bddAbove) (fun w => (hsite hor s w).1)
      (fun ω hω => (h ω hω).2.2.2.1) (fun ω hω => (h ω hω).2.2.1.bddAbove)
      fun w => (hsite hor s w).2
  refine ⟨hsite, hpos, fun horReal => ?_⟩
  have he : {ω | ω ∈ S ∧ MeetBy (N ω) (M ω) horReal.toNNReal horReal l} =
      ⋃ (q : ℚ) (_ : 0 < (q : ℝ) ∧ (q : ℝ) ≤ horReal), {ω | ω ∈ S ∧
        posA (N ω) (M ω) horReal.toNNReal l (Real.toNNReal (q : ℝ)) =
          posJ (N ω) (M ω) horReal.toNNReal l (Real.toNNReal (q : ℝ))} := by
    ext ω
    simp only [MeetBy, mem_iUnion, mem_ofPred_eq, exists_prop]
    exact ⟨fun ⟨hω, q, h1, h2, h⟩ => ⟨q, ⟨h1, h2⟩, hω, h⟩,
      fun ⟨q, ⟨h1, h2⟩, hω, h⟩ => ⟨hω, q, h1, h2, h⟩⟩
  rw [he]
  exact .iUnion fun q => .iUnion fun hq => hpos _ _ (Real.toNNReal_le_toNNReal hq.2)

end Models

/-! ### The easy fields of the family -/

section Family

open Shells Shells.Diameter
open Exchange.PriceTable (axPair axPair_meas regularAxis_axPair apart_iff eqInWindow eqInWindow_meas
  isLayer_before before_le_before_iff sSup_index_meas chain_event_meas)

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {S : Set Ω}

lemma countedAt_meas (hR : BarRewardMeas) (hN : Clocks P N) (hS : MeasurableSet S)
    (hg : ∀ ω ∈ S, Graphical.good (N ω)) (hor : Time) (H : ℝ) (l : Ordered.Offers) (D : ℝ)
    (i x : ℤ) : MeasurableSet {ω | ω ∈ S ∧ countedAt (N ω) hor H l D i x} := by
  have hM : Measurable fun _ : Ω => edgeMarks := measurable_const
  obtain ⟨wA⟩ := mABot_model hN.1 hM hS hg hor l
  obtain ⟨wJ⟩ := hMax_model hN.1 hM hS hg hor l.j
  let X : Ω → AxisZ := fun ω => edgeAxis (N ω)
  have hX : Measurable X := axPair_meas (Mix.all_marked hN)
  have hreg (ω : Ω) (hω : ω ∈ S) : RegularAxis (X ω) := regularAxis_axPair (hg ω hω) _
  let top := Shells.before (-H)
  let bot := Shells.before (0 : ℝ)
  let lay : ℚ → Layer := fun q => Shells.before (-(H - (q : ℝ)))
  let ell := Real.rpow (Real.log (2 + H)) D
  let R : Script → Ω → History := fun a ω => readHistory top bot a (X ω)
  let C : ℚ × Fin l.size × ℤ × Script × Script → Set Ω := fun c =>
    {_ω | ((i : ℝ) ≤ (c.1 : ℝ) ∧ (c.1 : ℝ) < (i : ℝ) + 1 ∧ 0 < (c.1 : ℝ) ∧ (c.1 : ℝ) < H) ∧
      |(x : ℝ) - (c.2.2.1 : ℝ)| ≤ ell} ∩
    ({ω | X ω ∈ readSet top bot c.2.2.2.1} ∩ {ω | X ω ∈ readSet top bot c.2.2.2.2} ∩
    ({ω | l.site c.2.1 = (R c.2.2.2.1 ω).start} ∩ {ω | (R c.2.2.2.2 ω).start = l.j}) ∩
    ({ω | (R c.2.2.2.1 ω).site (lay c.1) = x} ∩ {ω | (R c.2.2.2.2 ω).site (lay c.1) = c.2.2.1}) ∩
    {ω | X ω ∈ eqInWindow top (lay c.1) bot c.2.2.2.1 c.2.2.2.2}ᶜ ∩
    ({ω | wA.valR ω - (l.offer c.2.1 + (historyReward (R c.2.2.2.1 ω) : ℝ)) ≤ ell} ∩
      {ω | wJ.valR ω - (historyReward (R c.2.2.2.2 ω) : ℝ) ≤ ell}))
  have hC (c) : MeasurableSet (C c) := by
    have hst (a : Script) : Measurable fun ω => (R a ω).start := (read_start _ _ a).comp hX
    have hsi (a : Script) : Measurable fun ω => (R a ω).site (lay c.1) :=
      (read_site _ _ a (layer_const (lay c.1))).comp hX
    have hre (a : Script) : Measurable fun ω => (historyReward (R a ω) : ℝ) :=
      (measurable_of_countable (fun z : ℤ => (z : ℝ))).comp ((hR top bot a).comp hX)
    exact (MeasurableSet.const _).inter
      (((((hX (readSet_meas _ _ _)).inter (hX (readSet_meas _ _ _))).inter
        ((measurableSet_eq_fun measurable_const (hst _)).inter
          (measurableSet_eq_fun (hst _) measurable_const))).inter
        ((measurableSet_eq_fun (hsi _) measurable_const).inter
          (measurableSet_eq_fun (hsi _) measurable_const))).inter
        (hX (eqInWindow_meas _ _ _ _ _)).compl |>.inter
        ((measurableSet_le (wA.val_meas.sub (measurable_const.add (hre _))) measurable_const).inter
          (measurableSet_le (wJ.val_meas.sub (hre _)) measurable_const)))
  have hwin (q : ℚ) (h0 : 0 < (q : ℝ)) (h1 : (q : ℝ) < H) : top ≤ lay q ∧ lay q ≤ bot :=
    ⟨(before_le_before_iff _ _).2 (by linarith), (before_le_before_iff _ _).2 (by linarith)⟩
  have he : {ω | ω ∈ S ∧ countedAt (N ω) hor H l D i x} = S ∩ ⋃ c, C c := by
    ext ω
    simp only [mem_inter_iff, mem_iUnion, mem_ofPred_eq]
    refine and_congr_right fun hω => ?_
    have eA : mAVal (N ω) edgeMarks hor l = wA.valR ω := wA.val_eq ω hω
    have eJ : mJVal (N ω) edgeMarks hor l = wJ.valR ω := wJ.val_eq ω hω
    constructor
    · rintro ⟨q, h1, h2, h3, h4, k, a, b, x', ha, hb, h5, h6, h7, h8, h9, h10, h11, h12⟩
      obtain ⟨ia, hia, rfl⟩ := (readHistory_iff (hreg ω hω)).1 ha
      obtain ⟨ib, hib, rfl⟩ := (readHistory_iff (hreg ω hω)).1 hb
      exact ⟨(q, k, x', ia, ib), ⟨⟨h1, h2, h3, h4⟩, h9⟩, ⟨⟨⟨⟨hia, hib⟩, h5, h6⟩, h7, h8⟩,
        (apart_iff (hreg ω hω) hia hib (isLayer_before _) (isLayer_before _) (isLayer_before _)
          (hwin q h3 h4).1 (hwin q h3 h4).2).1 h10⟩, by rw [mem_ofPred_eq, ← eA]; exact h11,
        by rw [mem_ofPred_eq, ← eJ]; exact h12⟩
    · rintro ⟨⟨q, k, x', ia, ib⟩, ⟨⟨h1, h2, h3, h4⟩, h9⟩, ⟨⟨⟨⟨hia, hib⟩, h5, h6⟩, h7, h8⟩, h10⟩,
        h11, h12⟩
      exact ⟨q, h1, h2, h3, h4, k, R ia ω, R ib ω, x', readHistory_valid (hreg ω hω) hia,
        readHistory_valid (hreg ω hω) hib, h5, h6, h7, h8, h9,
        (apart_iff (hreg ω hω) hia hib (isLayer_before _) (isLayer_before _) (isLayer_before _)
          (hwin q h3 h4).1 (hwin q h3 h4).2).2 h10, by rw [eA]; exact h11, by rw [eJ]; exact h12⟩
  rw [he]
  exact hS.inter (.iUnion hC)

lemma reach_event (hN : Measurable N) (hS : MeasurableSet S)
    (hg : ∀ ω ∈ S, Graphical.good (N ω)) (s t : Time) (x y : ℤ) :
    MeasurableSet {ω | ω ∈ S ∧ passage (N ω) edgeMarks s t x y ≠ ⊥} := by
  have he : {ω | ω ∈ S ∧ passage (N ω) edgeMarks s t x y ≠ ⊥} =
      ⋃ q : ℤ, {ω | ω ∈ S ∧ passage (N ω) edgeMarks s t x y = (q : WithBot ℤ)} := by
    ext ω
    simp only [mem_iUnion, mem_ofPred_eq, exists_and_left, WithBot.ne_bot_iff_exists, eq_comm]
  rw [he]
  exact .iUnion fun q => passage_event hN measurable_const hS hg s t x y q

lemma reachVal_meas (hN : Measurable N) (hS : MeasurableSet S)
    (hg : ∀ ω ∈ S, Graphical.good (N ω)) (H : ℝ) (l : Ordered.Offers) :
    Measurable fun ω => if ω ∈ S then reachVal (N ω) edgeMarks H.toNNReal H l else 0 := by
  let E (i : ℚ × ℤ × ℤ) : Set Ω :=
    {_ω | 0 ≤ (i.1:ℝ) ∧ (i.1:ℝ) ≤ H ∧ (i.2.2 = l.j ∨ ∃ k : Fin l.size, l.site k = i.2.2)} ∩
    {ω | ω ∈ S ∧ passage (N ω) edgeMarks (H - (i.1:ℝ)).toNNReal H.toNNReal i.2.1 i.2.2 ≠ ⊥}
  have hE (i) : MeasurableSet (E i) :=
    (MeasurableSet.const _).inter (reach_event hN hS hg _ _ _ _)
  have he : (fun ω => if ω ∈ S then reachVal (N ω) edgeMarks H.toNNReal H l else 0) = fun ω =>
      if ω ∈ S then sSup {x : ℝ | ∃ i, ω ∈ E i ∧ x = |(i.2.1:ℝ)|} else 0 := by
    funext ω
    split_ifs with hω
    · refine congrArg sSup (Set.ext fun x => ?_)
      exact ⟨fun ⟨q, y, st, h1, h2, h3, h4, h5⟩ => ⟨(q, y, st), ⟨⟨h1, h2, h3⟩, hω, h4⟩, h5⟩,
        fun ⟨⟨q, y, st⟩, ⟨⟨h1, h2, h3⟩, _, h4⟩, h5⟩ => ⟨q, y, st, h1, h2, h3, h4, h5⟩⟩
    · rfl
  rw [he]
  exact Measurable.ite hS (sSup_index_meas hE _) measurable_const

lemma stepsVal_meas (hN : Measurable N) (hS : MeasurableSet S)
    (hg : ∀ ω ∈ S, Graphical.good (N ω)) (H : ℝ) (l : Ordered.Offers) :
    Measurable fun ω => if ω ∈ S then stepsVal (N ω) edgeMarks H.toNNReal H l else 0 := by
  let R := fun ω => if ω ∈ S then reachVal (N ω) edgeMarks H.toNNReal H l else 0
  have hR : Measurable R := reachVal_meas hN hS hg H l
  let E (i : ℚ × ℚ × ℤ × ℕ) : Set Ω :=
    {_ω | 0 ≤ (i.1:ℝ) ∧ (i.1:ℝ) ≤ (i.2.1:ℝ) ∧ (i.2.1:ℝ) ≤ H} ∩
    ({ω | |(i.2.2.1:ℝ)| ≤ R ω + 5} ∩
    {ω | ω ∈ S ∧ chain (N ω) (i.1:ℝ).toNNReal (i.2.2.2+1) i.2.2.1
      (Ioc (i.1:ℝ).toNNReal (i.2.1:ℝ).toNNReal)})
  have hE (i) : MeasurableSet (E i) := (MeasurableSet.const _).inter
    ((measurableSet_le measurable_const (hR.add_const 5)).inter
      (chain_event_meas hN hS (fun ω hω => (hg ω hω).1) _ _ _ _))
  have he : (fun ω => if ω ∈ S then stepsVal (N ω) edgeMarks H.toNNReal H l else 0) = fun ω =>
      if ω ∈ S then sSup {x : ℝ | ∃ i, ω ∈ E i ∧ x = ((i.2.2.2+1 : ℕ) : ℝ)} else 0 := by
    funext ω
    split_ifs with hω
    · have hRω : R ω = reachVal (N ω) edgeMarks H.toNNReal H l := ite_eq_left hω
      refine congrArg sSup (Set.ext fun x => ?_)
      constructor
      · rintro ⟨a, b, y, k, h1, h2, h3, h4, h5, h6⟩
        exact ⟨(a, b, y, k),
          ⟨⟨h1, h2, h3⟩, by simpa only [mem_ofPred_eq, hRω] using h4, hω, h5⟩, h6⟩
      · rintro ⟨⟨a, b, y, k⟩, ⟨⟨h1, h2, h3⟩, h4, _, h5⟩, h6⟩
        exact ⟨a, b, y, k, h1, h2, h3, by simpa only [mem_ofPred_eq, hRω] using h4, h5, h6⟩
    · rfl
  rw [he]
  exact Measurable.ite hS (sSup_index_meas hE _) measurable_const

end Family

/-- The easy fields of the family, from the measurability of the reward of a history. -/
theorem familyMeas_of (hR : BarRewardMeas) : FamilyMeas.{u} := by
  intro Ω _ P _ N W ζ g good hN hG n l s
  have hg := hG.2.2.1
  refine ⟨((winnersMeas Ω N (fun _ => edgeMarks) good hN.1 measurable_const hG.1 hg l).2.2 _),
    fun D => ?_, reachVal_meas hN.1 hG.1 hg _ l, stepsVal_meas hN.1 hG.1 hg _ l, fun o ω => ?_,
    fun ω => ⟨?_, ?_⟩⟩
  · let H : ℝ := (n : ℝ) ^ (1 + ζ)
    have he : s.counted D = ⋃ p : ℤ × ℤ, ({p} : Set (ℤ × ℤ)) ×ˢ
        {ω | ω ∈ good ∧ countedAt (N ω) H.toNNReal H l D p.1 p.2} := by
      ext z
      simp only [mem_iUnion, mem_prod, mem_singleton_iff]
      exact ⟨fun h => ⟨z.1, rfl, h⟩, fun ⟨p, hp, h⟩ => by subst hp; exact h⟩
    rw [he]
    exact .iUnion fun p => (measurableSet_singleton p).prod
      (countedAt_meas hR hN hG.1 hg _ H l D p.1 p.2)
  · change 0 ≤ if ω ∈ good then _ else (0:ℝ)
    split_ifs
    · unfold meetCount
      positivity
    · exact le_rfl
  · change 0 ≤ if ω ∈ good then _ else (0:ℝ)
    split_ifs
    · refine Real.sSup_nonneg ?_
      rintro r ⟨q, x, st, _, _, _, _, rfl⟩
      exact abs_nonneg _
    · exact le_rfl
  · change 0 ≤ if ω ∈ good then _ else (0:ℝ)
    split_ifs
    · refine Real.sSup_nonneg ?_
      rintro r ⟨a, b, x, k, _, _, _, _, _, rfl⟩
      positivity
    · exact le_rfl

end TetrominoDeposition.Bar
