/-
Le Chen. T:sh-order, upright bar, unit 9. Cut totals and exchange use the general passage and
route theorems. For a single output we use the optimality and tie clause of unit 4.
-/
module

public import TetrominoDeposition.Bar.WinnerTarget
public import TetrominoDeposition.Cell.PassageSum
public import TetrominoDeposition.Exchange.Proof

@[expose] public section
noncomputable section

set_option autoImplicit false

open Set
open scoped NNReal Classical

namespace TetrominoDeposition.Bar
open Graphical Cell

namespace Winner

variable {n : Counts} {m : Marks} {s r t : Time} {x y w q : ℤ}

lemma pval_coe (h : passage n m s t x y = ↑q) :
    pval n m s t x y = ((q : ℝ) : WithBot ℝ) := by
  rw [pval, h]
  rfl

lemma cast_mono {a b : WithBot ℤ} (h : a ≤ b) :
    WithBot.map (fun z : ℤ => (z : ℝ)) a ≤ WithBot.map (fun z : ℤ => (z : ℝ)) b := by
  cases a with
  | bot => exact bot_le
  | coe a =>
    cases b with
    | bot => simp at h
    | coe b =>
      simp only [WithBot.map_coe, WithBot.coe_le_coe] at h ⊢
      exact_mod_cast h

lemma cast_add (a b : WithBot ℤ) :
    WithBot.map (fun z : ℤ => (z : ℝ)) (a + b) =
      WithBot.map (fun z : ℤ => (z : ℝ)) a + WithBot.map (fun z : ℤ => (z : ℝ)) b := by
  cases a <;> cases b <;> simp [← WithBot.coe_add]

lemma pval_cut (hn : good n) (hsr : s ≤ r) (hrt : r ≤ t) (x y : ℤ) :
    (∀ w, pval n m s r x w + pval n m r t w y ≤ pval n m s t x y) ∧
    ∃ w, pval n m s r x w + pval n m r t w y = pval n m s t x y := by
  have h := cut_max (b := m) (x := x) (y := y) hn hsr hrt
  constructor
  · intro w
    have hh := cast_mono (join_bound (b := m) (x := x) (y := y) (z := w) hn hsr hrt)
    rw [cast_add] at hh
    exact hh
  · obtain ⟨w, hw⟩ := h.1
    dsimp only at hw
    refine ⟨w, ?_⟩
    have hh := congrArg (WithBot.map (fun z : ℤ => (z : ℝ))) hw
    rw [cast_add] at hh
    exact hh

/-- The free maximum is the flat real flow, even for general catalogue marks. -/
lemma free_max (hn : good n) (m : Marks) (t : Time) (y : ℤ) :
    IsGreatest (range fun x => pval n m 0 t x y)
      (↑(flow realStep n m 0 (fun _ => 0) t y) : WithBot ℝ) := by
  have h := profile_max (b := m) (s := 0) (t := t) (y := y) hn (fun _ => 0)
  have bound (x z : ℤ) (hz : z ∈ weightsAt n m 0 t x y) :
      (z : ℝ) ≤ flow realStep n m 0 (fun _ => 0) t y := by
    obtain ⟨cs, hc⟩ := hz
    simpa only [offer, zero_add] using h.2 (mem_image_of_mem _ (show
      (cs, x, z) ∈ routes n m 0 t y from hc))
  constructor
  · obtain ⟨p, hp, he⟩ := h.1
    simp only [offer, zero_add] at he
    have hbest : passage n m 0 t p.2.1 y = ↑p.2.2 := by
      refine (passage_coe hn bot_le).mpr ⟨⟨p.1, hp⟩, ?_⟩
      intro z hz
      exact_mod_cast (bound p.2.1 z hz).trans_eq he.symm
    exact ⟨p.2.1, (pval_coe hbest).trans (congrArg (fun v : ℝ => (v : WithBot ℝ)) he)⟩
  · rintro _ ⟨x, rfl⟩
    dsimp only
    by_cases hb : passage n m 0 t x y = ⊥
    · rw [pval, hb]
      exact bot_le
    obtain ⟨z, hz, hw⟩ := optimal_weight (s := 0) hn bot_le hb
    rw [pval_coe hz, WithBot.coe_le_coe]
    exact bound x z hw

lemma flat (hn : good n) (m : Marks) (t : Time) (y : ℤ) :
    sMax n m t y = (↑(flow realStep n m 0 (fun _ => 0) t y) : WithBot ℝ) :=
  (free_max hn m t y).csSup_eq

lemma free (hn : good n) (m : Marks) (t : Time) (y : ℤ) :
    IsGreatest (range fun x => pval n m 0 t x y) (sMax n m t y) := by
  rw [flat hn]
  exact free_max hn m t y

lemma through (hn : good n) (hrt : r ≤ t) (w y : ℤ) :
    sMax n m r w + pval n m r t w y ≤ sMax n m t y := by
  obtain ⟨x, hx⟩ := (free hn m r w).1
  dsimp only at hx
  rw [← hx]
  exact ((pval_cut (m := m) hn bot_le hrt x y).1 w).trans
    ((free hn m t y).2 ⟨x, rfl⟩)

end Winner

open Winner

theorem cutTotals : CutTotals := by
  intro n m hn s r t hsr hrt
  refine ⟨pval_cut hn hsr hrt, fun y => ⟨?_, ?_⟩⟩
  · obtain ⟨x, hx⟩ := (free hn m t y).1
    obtain ⟨w, hw⟩ := (pval_cut (m := m) hn bot_le hrt x y).2
    refine ⟨w, le_antisymm (through hn hrt w y) ?_⟩
    exact (hw.trans hx).symm.le.trans
      (add_le_add ((free hn m r w).2 ⟨x, rfl⟩) le_rfl)
  · rintro _ ⟨w, rfl⟩
    exact through hn hrt w y

/-- Use the two actual maximizing routes when applying exchange. -/
theorem passageExchange : PassageExchange := by
  intro n hn s t hst x y i j p q hxy hji hp hq
  obtain ⟨cs, hc⟩ := ((passage_coe hn hst).mp hp).1
  obtain ⟨ds, hd⟩ := ((passage_coe hn hst).mp hq).1
  obtain ⟨es, fs, a, d, he, hf, ha⟩ :=
    Exchange.exchangeStarts n edgeMarks hn.1 s t hst x y hxy cs ds i j p q hc hd hji
  have h₁ := best_weight (b := edgeMarks) (x := j) (y := x) (q := a) hn hst ⟨es, he⟩
  have h₂ := best_weight (b := edgeMarks) (x := i) (y := y) (q := d) hn hst ⟨fs, hf⟩
  obtain ⟨k, hk⟩ := WithBot.ne_bot_iff_exists.mp
    (ne_bot_of_gt ((WithBot.bot_lt_coe _).trans_le h₁))
  obtain ⟨l, hl⟩ := WithBot.ne_bot_iff_exists.mp
    (ne_bot_of_gt ((WithBot.bot_lt_coe _).trans_le h₂))
  rw [← hk, WithBot.coe_le_coe] at h₁
  rw [← hl, WithBot.coe_le_coe] at h₂
  exact ⟨k, l, hk.symm, hl.symm, ha.symm.le.trans (add_le_add h₁ h₂)⟩

namespace Winner

/-- A bar route advances at most one column per decision. At the same time
record its decisions in the search with lower endpoint zero. -/
lemma route_search_zero {n : Counts} {s : Time} {w : Set Time} {x y q : ℤ} {cs : List ℤ}
    (h : Route n edgeMarks s y w cs x q) :
    |x-y| ≤ (cs.length : ℤ) ∧ series n 0 outputs inputs cs.length y w := by
  induction h with
  | stop => exact ⟨by simp, trivial⟩
  | @step y w u a g c rest x q hu fire hit _ read _ ih =>
    have hj := footprint_range g _ hit
    have hc := readers_range read
    constructor
    · rw [← fire.2] at hit read
      have hfoot : footprint ((1, true) : Mark) = {0} := by decide
      have hread : readers ((1, true) : Mark) = {-1, 0, 1} := by decide
      change y - a ∈ footprint ((1, true) : Mark) at hit
      change c ∈ readers ((1, true) : Mark) at read
      simp only [hfoot, hread, Finset.mem_singleton, Finset.mem_insert] at hit read
      have hd := abs_le.mp ih.1
      rw [abs_le, List.length_cons]
      omega
    · refine ⟨u, hu, y-a, hj, by simpa using fire.1, c, hc, ?_⟩
      simpa using series_mono ih.2 (show Ioo s u ⊆ Ioo 0 u from
        fun _ hv => ⟨lt_of_le_of_lt bot_le hv.1, hv.2⟩)

end Winner

theorem reachBound : ReachBound := by
  intro n hn s t w y hp
  have hne := Set.ne_empty_iff_nonempty.mp (mt passage_bot.mpr hp)
  obtain ⟨q, cs, hc⟩ := hne
  obtain ⟨hd, hs⟩ := route_search_zero hc
  have hfull := series_mono hs (show Ioc s t ⊆ Ioc 0 t from
    fun _ hv => ⟨lt_of_le_of_lt bot_le hv.1, hv.2⟩)
  have fin : ∃ k, ¬series n 0 outputs inputs (k+1) y (Ioc 0 t) := by
    obtain ⟨k, hk⟩ := hn.2 0 t bot_le y
    exact ⟨k, fun h => hk ((chain_series _ _ _ _ _).mpr h)⟩
  have hl : cs.length ≤ scoreDepth n y (initialWindow t) .output :=
    (extent_spec (e := fun k => series n 0 outputs inputs k y (Ioc 0 t))
      trivial (fun _ => series_drop) fin).mp hfull
  exact hd.trans (Int.ofNat_le.mpr hl)

namespace Winner

variable {n : Counts} {m : Marks} {r t : Time} {y w : ℤ}

/-- A path pays at most the cut total for its own starting point. -/
lemma offer_bound (hn : good n) (hrt : r ≤ t) {p : List ℤ × ℤ × ℤ}
    (hp : p ∈ paths n m r y (Ioc r t)) :
    (↑(offer (flow realStep n m 0 (fun _ => 0) r) p) : WithBot ℝ) ≤
      sMax n m r p.2.1 + pval n m r t p.2.1 y := by
  have hq : p.2.2 ∈ weightsAt n m r t p.2.1 y := ⟨p.1, hp⟩
  rw [offer, WithBot.coe_add, flat hn]
  exact add_le_add le_rfl (cast_mono (best_weight hn hrt hq))

/-- A winning site gives an actual maximizing path for the profile at r. -/
lemma realize (hn : good n) (hrt : r ≤ t)
    (hw : sMax n m r w + pval n m r t w y = sMax n m t y) :
    ∃ p ∈ paths n m r y (Ioc r t), p.2.1 = w ∧
      (↑(offer (flow realStep n m 0 (fun _ => 0) r) p) : WithBot ℝ) = sMax n m t y := by
  have hp : passage n m r t w y ≠ ⊥ := by
    intro hb
    have hbot : pval n m r t w y = ⊥ := by rw [pval, hb]; rfl
    simp only [hbot, WithBot.add_bot, flat hn m t y] at hw
    exact WithBot.coe_ne_bot hw.symm
  obtain ⟨q, hq, cs, hc⟩ := optimal_weight hn hrt hp
  refine ⟨(cs, w, q), hc, rfl, ?_⟩
  rw [pval_coe hq, flat hn m r w] at hw
  rw [offer, WithBot.coe_add]
  exact hw

end Winner

/-- Rightmost among all best paths to the given output. The profile at
the lower cut comes from the same bar process as the chosen parent. -/
theorem selectedWinner (selection : BarParentSelection) : SelectedWinner := by
  intro n hn r t hrt y
  let C := barParents n (fun _ => true) 0 t (fun _ => 0) false (fun _ => true)
  let p := barSelected n C (Ioc r t) y
  let H := flow realStep n edgeMarks 0 (fun _ => 0) r
  obtain ⟨hp, opt⟩ := (selection n hn (fun _ => true) 0 t (fun _ => 0) false
    (fun _ => true)).2 r t bot_le hrt le_rfl (Ioc r t) Ioo_subset_Ioc_self Subset.rfl y
  have hp' : p ∈ paths n edgeMarks r y (Ioc r t) := hp
  have low := offer_bound hn hrt hp'
  have high := through (m := edgeMarks) hn hrt p.2.1 y
  have eq : (↑(offer H p) : WithBot ℝ) = sMax n edgeMarks t y := by
    refine le_antisymm (low.trans high) ?_
    obtain ⟨w, hw⟩ := (cutTotals n edgeMarks hn 0 r t bot_le hrt).2 y |>.1
    obtain ⟨q, hq, -, he⟩ := realize hn hrt hw
    exact he.symm.le.trans (WithBot.coe_le_coe.mpr (opt q hq).1)
  refine ⟨le_antisymm high (eq.symm.le.trans low), ?_⟩
  intro w hw
  obtain ⟨q, hq, hqw, he⟩ := realize (m := edgeMarks) (w := w) (y := y) hn hrt hw
  have htie : offer H q = offer H p := WithBot.coe_inj.mp (he.trans eq.symm)
  exact hqw.symm.le.trans (((opt q hq).2 htie rfl).1 rfl)

end TetrominoDeposition.Bar
