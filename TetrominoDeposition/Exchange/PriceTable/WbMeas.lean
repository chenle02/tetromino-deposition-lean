/-
Le Chen. Measurable models of `WithBot ℝ` expressions on good clock sets.
-/
module

public import TetrominoDeposition.Exchange.PriceTable.PassageMeas

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Classical

namespace TetrominoDeposition.Exchange.PriceTable

open Graphical Cell

/-- A measurable model of a `WithBot ℝ`-valued function on a set `S`:
a global measurable set matching `F = ⊥` on `S` and a global measurable real
surrogate matching `unbotD 0 (F ·)` on `S`. -/
structure WbMeas {Ω : Type*} [MeasurableSpace Ω] (S : Set Ω) (F : Ω → WithBot ℝ) where
  botS : Set Ω
  valR : Ω → ℝ
  bot_meas : MeasurableSet botS
  val_meas : Measurable valR
  bot_iff : ∀ ω ∈ S, (F ω = ⊥ ↔ ω ∈ botS)
  val_eq : ∀ ω ∈ S, WithBot.unbotD 0 (F ω) = valR ω

namespace WbMeas

variable {Ω : Type*} [MeasurableSpace Ω] {S : Set Ω}

lemma add_bot_iff (a b : WithBot ℝ) : a + b = ⊥ ↔ a = ⊥ ∨ b = ⊥ := by
  cases a with
  | bot => simp
  | coe ra =>
    cases b with
    | bot => simp
    | coe rb => simp

lemma max_bot_iff (a b : WithBot ℝ) : max a b = ⊥ ↔ a = ⊥ ∧ b = ⊥ := by
  cases a with
  | bot => by_cases hb : b = ⊥ <;> simp [hb]
  | coe ra =>
    cases b with
    | bot => simp
    | coe rb => simp

lemma add_unbot (a b : WithBot ℝ) :
    WithBot.unbotD 0 (a + b) = if a = ⊥ ∨ b = ⊥ then 0 else WithBot.unbotD 0 a + WithBot.unbotD 0 b := by
  cases a with
  | bot => simp
  | coe ra =>
    cases b with
    | bot => simp
    | coe rb => simp [← WithBot.coe_add]

lemma max_unbot (a b : WithBot ℝ) :
    WithBot.unbotD 0 (max a b) =
      if a = ⊥ ∧ b = ⊥ then 0 else if a = ⊥ then WithBot.unbotD 0 b
      else if b = ⊥ then WithBot.unbotD 0 a else max (WithBot.unbotD 0 a) (WithBot.unbotD 0 b) := by
  cases a with
  | bot => by_cases hb : b = ⊥ <;> simp [hb]
  | coe ra =>
    cases b with
    | bot => simp
    | coe rb =>
      by_cases h : ra ≤ rb <;> simp [max_def, h]

def constW (r : ℝ) : WbMeas S (fun _ => (↑r : WithBot ℝ)) where
  botS := ∅
  valR := fun _ => r
  bot_meas := MeasurableSet.empty
  val_meas := measurable_const
  bot_iff := by intro ω _; simp
  val_eq := by intro ω _; simp

def botW : WbMeas S (fun _ => (⊥ : WithBot ℝ)) where
  botS := Set.univ
  valR := fun _ => 0
  bot_meas := MeasurableSet.univ
  val_meas := measurable_const
  bot_iff := by intro ω _; simp
  val_eq := by intro ω _; simp

def addW {F G : Ω → WithBot ℝ} (hf : WbMeas S F) (hg : WbMeas S G) :
    WbMeas S (fun ω => F ω + G ω) where
  botS := hf.botS ∪ hg.botS
  valR := fun ω => if ω ∈ hf.botS ∪ hg.botS then 0 else hf.valR ω + hg.valR ω
  bot_meas := hf.bot_meas.union hg.bot_meas
  val_meas := Measurable.ite (hf.bot_meas.union hg.bot_meas) measurable_const
    (hf.val_meas.add hg.val_meas)
  bot_iff := by
    intro ω hω
    rw [add_bot_iff, Set.mem_union]
    exact or_congr (hf.bot_iff ω hω) (hg.bot_iff ω hω)
  val_eq := by
    intro ω hω
    simp only [add_unbot, Set.mem_union, hf.bot_iff ω hω, hg.bot_iff ω hω, hf.val_eq ω hω, hg.val_eq ω hω]

def maxW {F G : Ω → WithBot ℝ} (hf : WbMeas S F) (hg : WbMeas S G) :
    WbMeas S (fun ω => max (F ω) (G ω)) where
  botS := hf.botS ∩ hg.botS
  valR := fun ω => if ω ∈ hf.botS ∩ hg.botS then 0
    else if ω ∈ hf.botS then hg.valR ω
    else if ω ∈ hg.botS then hf.valR ω else max (hf.valR ω) (hg.valR ω)
  bot_meas := hf.bot_meas.inter hg.bot_meas
  val_meas := by
    apply Measurable.ite (hf.bot_meas.inter hg.bot_meas) measurable_const
    apply Measurable.ite hf.bot_meas hg.val_meas
    apply Measurable.ite hg.bot_meas hf.val_meas
    exact hf.val_meas.max hg.val_meas
  bot_iff := by
    intro ω hω
    rw [max_bot_iff, Set.mem_inter_iff]
    exact and_congr (hf.bot_iff ω hω) (hg.bot_iff ω hω)
  val_eq := by
    intro ω hω
    simp only [max_unbot, Set.mem_inter_iff, hf.bot_iff ω hω, hg.bot_iff ω hω, hf.val_eq ω hω, hg.val_eq ω hω]

lemma finSupW {ι : Type*} [DecidableEq ι] (s : Finset ι) {F : ι → Ω → WithBot ℝ}
    (hF : ∀ i, WbMeas S (F i)) :
    Nonempty (WbMeas S (fun ω => s.sup (fun i => F i ω))) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      exact ⟨by simpa using (botW (S := S))⟩
  | insert a s ha ih =>
      obtain ⟨iw⟩ := ih
      have hw := maxW (hF a) iw
      exact ⟨by simpa [Finset.sup_insert] using hw⟩

lemma pval_eq_wbmap (n : Counts) (b : Bits) (s t : Time) (x y : ℤ) :
    PriceSample.pval n b s t x y = WithBot.map (fun w : ℤ => (w : ℝ)) (passage n (Cell.marks b) s t x y) := rfl

lemma unbot_pval_eq (n : Counts) (b : Bits) (s t : Time) (x y : ℤ) :
    WithBot.unbotD (0 : ℝ) (PriceSample.pval n b s t x y) =
      Int.cast (WithBot.unbotD (0 : ℤ) (passage n (Cell.marks b) s t x y)) := by
  rw [pval_eq_wbmap]
  cases passage n (Cell.marks b) s t x y with
  | bot => simp
  | coe q => simp

lemma pval_bot_iff (n : Counts) (b : Bits) (s t : Time) (x y : ℤ) :
    PriceSample.pval n b s t x y = ⊥ ↔ passage n (Cell.marks b) s t x y = ⊥ := by
  rw [pval_eq_wbmap]
  cases passage n (Cell.marks b) s t x y with
  | bot => simp
  | coe q => simp

def pvalW {N : Ω → Counts} {B : Ω → Bits}
    (hN : Measurable N) (hB : Measurable B) {s t : Time} (hst : s ≤ t) (x y : ℤ)
    {S : Set Ω} (hS : MeasurableSet S) (hg : ∀ ω ∈ S, Graphical.good (N ω)) :
    WbMeas S (fun ω => PriceSample.pval (N ω) (B ω) s t x y) where
  botS := {ω | ω ∈ S ∧ passage (N ω) (Cell.marks (B ω)) s t x y = ⊥}
  valR := prSurr N B s t x y S
  bot_meas := passage_bot_meas hN hB hst x y hS hg
  val_meas := prSurr_meas hN hB hst x y hS hg
  bot_iff := by
    intro ω hω
    simp [pval_bot_iff, hω]
  val_eq := by
    intro ω hω
    rw [show prSurr N B s t x y S ω =
      Int.cast (WithBot.unbotD (0 : ℤ) (passage (N ω) (Cell.marks (B ω)) s t x y)) from by
        simp [prSurr, hω]]
    exact unbot_pval_eq (N ω) (B ω) s t x y

lemma pval_of_passage_eq {n : Counts} {b : Bits} {s t : Time} {x y q : ℤ}
    (h : passage n (Cell.marks b) s t x y = ↑q) :
    PriceSample.pval n b s t x y = ((q : ℝ) : WithBot ℝ) := by
  rw [pval_eq_wbmap, h]
  exact WithBot.map_coe _ _

/-- The free maximum `sSup` over x of `passage 0 t x y` is `IsGreatest` of its
range at the real `U` zero-profile value. -/
lemma ws_isGreatest {U : Flow ℝ} {n : Counts} {b : Bits} {t : Time} {y : ℤ}
    (hn : good n) (hst : (0 : Time) ≤ t)
    (hU0 : IsGreatest
      ((fun p : List ℤ × ℤ × ℤ => (0:ℝ) + (p.2.2 : ℝ)) '' routes n (Cell.marks b) 0 t y)
      (U n (Cell.marks b) 0 (fun _ : ℤ => 0) t y)) :
    IsGreatest (Set.range (fun x : ℤ => PriceSample.pval n b 0 t x y))
      (↑(U n (Cell.marks b) 0 (fun _ : ℤ => 0) t y) : WithBot ℝ) := by
  have hI0_of_wt {x q : ℤ} (hq : q ∈ weightsAt n (Cell.marks b) 0 t x y) :
      (0:ℝ) + (q : ℝ) ∈
        (fun p : List ℤ × ℤ × ℤ => (0:ℝ) + (p.2.2 : ℝ)) '' routes n (Cell.marks b) 0 t y := by
    obtain ⟨cs, hcs⟩ := hq
    exact ⟨(cs, x, q), hcs, by simp⟩
  constructor
  · obtain ⟨p, hp, heq⟩ := hU0.1
    have heq' : (p.2.2 : ℝ) = U n (Cell.marks b) 0 (fun _ : ℤ => 0) t y := by simpa using heq
    have hqw : p.2.2 ∈ weightsAt n (Cell.marks b) 0 t p.2.1 y := ⟨p.1, hp⟩
    have hqle : ∀ q ∈ weightsAt n (Cell.marks b) 0 t p.2.1 y, q ≤ p.2.2 := by
      intro q hq
      have hle := hU0.2 (hI0_of_wt hq)
      have hle2 : (q : ℝ) ≤ (p.2.2 : ℝ) := by
        simp only [zero_add] at hle
        rw [← heq'] at hle
        exact hle
      exact_mod_cast hle2
    have hpass : passage n (Cell.marks b) 0 t p.2.1 y = ↑p.2.2 :=
      (passage_coe hn hst).mpr ⟨hqw, hqle⟩
    apply Set.mem_range.mpr
    refine ⟨p.2.1, ?_⟩
    rw [pval_of_passage_eq hpass, heq']
  · intro v hv
    obtain ⟨x, rfl⟩ := hv
    change PriceSample.pval n b 0 t x y ≤ ((U n (Cell.marks b) 0 (fun _ : ℤ => 0) t y : ℝ) : WithBot ℝ)
    by_cases hpx : passage n (Cell.marks b) 0 t x y = ⊥
    · have hpv : PriceSample.pval n b 0 t x y = (⊥ : WithBot ℝ) := by
        rw [pval_eq_wbmap, hpx]
        exact WithBot.map_bot _
      rw [hpv]
      exact bot_le
    · obtain ⟨q, hq⟩ := WithBot.ne_bot_iff_exists.mp hpx
      have hq' : passage n (Cell.marks b) 0 t x y = ↑q := hq.symm
      have hqw : q ∈ weightsAt n (Cell.marks b) 0 t x y := ((passage_coe hn hst).mp hq').1
      have hle := hU0.2 (hI0_of_wt hqw)
      have hle2 : (q : ℝ) ≤ U n (Cell.marks b) 0 (fun _ : ℤ => 0) t y := by
        simp only [zero_add] at hle
        exact hle
      rw [pval_of_passage_eq hq', WithBot.coe_le_coe]
      exact hle2

/-- `sMax`/`hMax` measurable model: never bot on `S`, real value equal to `U` at zero profile. -/
lemma wsW {N : Ω → Counts} {B : Ω → Bits} (hN : Measurable N) (hB : Measurable B) {t : Time} (y : ℤ)
    {S : Set Ω} (_hS : MeasurableSet S) (hg : ∀ ω ∈ S, Graphical.good (N ω)) :
    Nonempty (WbMeas S (fun ω => sSup (Set.range (fun x : ℤ => PriceSample.pval (N ω) (B ω) 0 t x y)))) := by
  obtain ⟨U, hC, hU⟩ := Cell.passageComposition
  have hspec : ∀ ω ∈ S, ∃ U0 : ℝ,
      sSup (Set.range (fun x : ℤ => PriceSample.pval (N ω) (B ω) 0 t x y)) = (↑U0 : WithBot ℝ) ∧
      U0 = U (N ω) (Cell.marks (B ω)) 0 (fun _ : ℤ => 0) t y := by
    intro ω hω
    obtain ⟨-, -, -, hmax, -⟩ := (hU (N ω) (hg ω hω) (Cell.marks (B ω))).2 0 t bot_le y
    have hIsG := ws_isGreatest (b := B ω) (hg ω hω) (bot_le : (0 : Time) ≤ t)
      (hmax (fun _ : ℤ => 0))
    have hs : sSup (Set.range (fun x : ℤ => PriceSample.pval (N ω) (B ω) 0 t x y)) =
        (↑(U (N ω) (Cell.marks (B ω)) 0 (fun _ : ℤ => 0) t y) : WithBot ℝ) :=
      le_antisymm (csSup_le ⟨_, hIsG.1⟩ hIsG.2) (le_csSup ⟨_, hIsG.2⟩ hIsG.1)
    exact ⟨_, hs, rfl⟩
  exact ⟨
    { botS := ∅
      valR := fun ω => U (N ω) (Cell.marks (B ω)) 0 (fun _ : ℤ => 0) t y
      bot_meas := MeasurableSet.empty
      val_meas := U_meas hC hN hB 0 t y _
      bot_iff := by
        intro ω hω
        obtain ⟨U0, hs, -⟩ := hspec ω hω
        rw [hs]
        simp
      val_eq := by
        intro ω hω
        obtain ⟨U0, hs, hU0eq⟩ := hspec ω hω
        rw [hs, WithBot.unbotD_coe, hU0eq] }⟩

end WbMeas

lemma passage_lt {n : Counts} {b : Marks} {s t : Time} (hst : t < s) (x y : ℤ) :
    passage n b s t x y = if x = y then 0 else ⊥ := by
  have hwin : Ioc s t = (∅ : Set Time) := by
    ext u
    simp only [Set.mem_Ioc, Set.mem_empty_iff_false, iff_false]
    rintro ⟨h1, h2⟩
    exact (h1.trans_le h2).asymm hst
  have hw : weightsAt n b s t x y = (if x = y then {0} else ∅) := by
    ext q
    constructor
    · rintro ⟨cs, hcs⟩
      rw [hwin] at hcs
      have hpair : x = y ∧ q = 0 := by
        cases hcs with
        | stop => exact ⟨rfl, rfl⟩
        | step hu => exact absurd hu (by simp)
      by_cases hxy : x = y
      · simp [hxy, hpair.2]
      · exact absurd hpair.1 hxy
    · intro hq
      by_cases hxy : x = y
      · subst hxy
        simp at hq
        subst hq
        exact ⟨[], by rw [hwin]; exact .stop (by simp)⟩
      · simp [hxy] at hq
  unfold passage
  rw [hw]
  by_cases hxy : x = y <;> simp [hxy]

namespace WbMeas

variable {Ω : Type*} [MeasurableSpace Ω]

lemma pvalW_all {N : Ω → Counts} {B : Ω → Bits}
    (hN : Measurable N) (hB : Measurable B) (s t : Time) (x y : ℤ)
    {S : Set Ω} (hS : MeasurableSet S) (hg : ∀ ω ∈ S, Graphical.good (N ω)) :
    Nonempty (WbMeas S (fun ω => PriceSample.pval (N ω) (B ω) s t x y)) := by
  by_cases hst : s ≤ t
  · exact ⟨WbMeas.pvalW hN hB hst x y hS hg⟩
  · have ht : t < s := lt_of_not_ge hst
    by_cases hxy : x = y
    · refine ⟨{
        botS := ∅
        valR := fun _ => 0
        bot_meas := MeasurableSet.empty
        val_meas := measurable_const
        bot_iff := ?_
        val_eq := ?_ }⟩
      · intro ω hω
        rw [WbMeas.pval_eq_wbmap, passage_lt ht]
        simp [hxy]
      · intro ω hω
        rw [WbMeas.pval_eq_wbmap, passage_lt ht]
        simp [hxy]
    · refine ⟨{
        botS := Set.univ
        valR := fun _ => 0
        bot_meas := MeasurableSet.univ
        val_meas := measurable_const
        bot_iff := ?_
        val_eq := ?_ }⟩
      · intro ω hω
        rw [WbMeas.pval_eq_wbmap, passage_lt ht]
        simp [hxy]
      · intro ω hω
        rw [WbMeas.pval_eq_wbmap, passage_lt ht]
        simp [hxy]

def dAW {N : Ω → Counts} {B : Ω → Bits} (hN : Measurable N) (hB : Measurable B)
    (r hor : Time) (l : Ordered.Offers) (y : ℤ)
    {S : Set Ω} (hS : MeasurableSet S) (hg : ∀ ω ∈ S, Graphical.good (N ω)) :
    WbMeas S (fun ω => PriceSample.dA (N ω) (B ω) r hor l y) := by
  classical
  have hF : ∀ k : Fin l.size, WbMeas S (fun ω =>
      ((l.offer k : ℝ) : WithBot ℝ) + PriceSample.pval (N ω) (B ω) r hor y (l.site k)) :=
    fun k => addW (constW (l.offer k))
      (Classical.choice (pvalW_all hN hB r hor y (l.site k) hS hg))
  exact Classical.choice (finSupW (Finset.univ : Finset (Fin l.size)) hF)

def dJW {N : Ω → Counts} {B : Ω → Bits} (hN : Measurable N) (hB : Measurable B)
    (r hor : Time) (l : Ordered.Offers) (y : ℤ)
    {S : Set Ω} (hS : MeasurableSet S) (hg : ∀ ω ∈ S, Graphical.good (N ω)) :
    WbMeas S (fun ω => PriceSample.dJ (N ω) (B ω) r hor l y) :=
  Classical.choice (pvalW_all hN hB r hor y l.j hS hg)

def fArrW {N : Ω → Counts} {B : Ω → Bits} (hN : Measurable N) (hB : Measurable B)
    (r hor : Time) (l : Ordered.Offers) (bp : ℝ) (y : ℤ)
    {S : Set Ω} (hS : MeasurableSet S) (hg : ∀ ω ∈ S, Graphical.good (N ω)) :
    WbMeas S (fun ω => PriceSample.fArr (N ω) (B ω) r hor l bp y) :=
  maxW (dAW hN hB r hor l y hS hg)
    (addW (dJW hN hB r hor l y hS hg) (constW bp))

def mABotW {N : Ω → Counts} {B : Ω → Bits} (hN : Measurable N) (hB : Measurable B)
    (hor : Time) (l : Ordered.Offers)
    {S : Set Ω} (hS : MeasurableSet S) (hg : ∀ ω ∈ S, Graphical.good (N ω)) :
    WbMeas S (fun ω => PriceSample.mABot (N ω) (B ω) hor l) := by
  classical
  have hF : ∀ k : Fin l.size, WbMeas S (fun ω =>
      ((l.offer k : ℝ) : WithBot ℝ) + PriceSample.sMax (N ω) (B ω) hor (l.site k)) :=
    fun k => addW (constW (l.offer k))
      (Classical.choice (wsW hN hB (t := hor) (l.site k) hS hg))
  exact Classical.choice (finSupW (Finset.univ : Finset (Fin l.size)) hF)

def mJBotW {N : Ω → Counts} {B : Ω → Bits} (hN : Measurable N) (hB : Measurable B)
    (hor : Time) (l : Ordered.Offers)
    {S : Set Ω} (hS : MeasurableSet S) (hg : ∀ ω ∈ S, Graphical.good (N ω)) :
    WbMeas S (fun ω => PriceSample.mJBot (N ω) (B ω) hor l) :=
  Classical.choice (wsW hN hB (t := hor) l.j hS hg)

variable {S : Set Ω}

lemma wb_eq_iff (a b : WithBot ℝ) :
    a = b ↔ (a = ⊥ ∧ b = ⊥) ∨ (a ≠ ⊥ ∧ b ≠ ⊥ ∧ WithBot.unbotD 0 a = WithBot.unbotD 0 b) := by
  cases a with
  | bot =>
    by_cases hb : b = ⊥
    · subst hb; simp
    · constructor
      · intro he
        exact (hb he.symm).elim
      · intro h
        rcases h with ⟨-, h2⟩ | ⟨h1, -⟩
        · exact h2.symm
        · exact (h1 rfl).elim
  | coe ra =>
    cases b with
    | bot => simp
    | coe rb =>
      constructor
      · intro he
        have h : ra = rb := WithBot.coe_eq_coe.mp he
        exact Or.inr ⟨WithBot.coe_ne_bot, WithBot.coe_ne_bot, by rw [h]⟩
      · intro h
        rcases h with ⟨h1, -⟩ | ⟨-, -, h3⟩
        · exact (WithBot.coe_ne_bot h1).elim
        · have h : ra = rb := by
            have := h3
            simp only [WithBot.unbotD_coe] at this
            exact this
          rw [h]

lemma wb_le_iff (a b : WithBot ℝ) :
    a ≤ b ↔ a = ⊥ ∨ (b ≠ ⊥ ∧ WithBot.unbotD 0 a ≤ WithBot.unbotD 0 b) := by
  cases a with
  | bot => simp
  | coe ra =>
    cases b with
    | bot => simp
    | coe rb => simp

lemma eqMeas {F G : Ω → WithBot ℝ} (hS : MeasurableSet S) (hf : WbMeas S F) (hg : WbMeas S G) :
    MeasurableSet {ω | ω ∈ S ∧ F ω = G ω} := by
  have hm : MeasurableSet ((S ∩ (hf.botS ∩ hg.botS)) ∪
      (S ∩ (hf.botSᶜ ∩ (hg.botSᶜ ∩ {ω | hf.valR ω = hg.valR ω})))) := by
    exact (hS.inter (hf.bot_meas.inter hg.bot_meas)).union
      (hS.inter (hf.bot_meas.compl.inter (hg.bot_meas.compl.inter
        (measurableSet_eq_fun hf.val_meas hg.val_meas))))
  have heq : {ω | ω ∈ S ∧ F ω = G ω} =
      (S ∩ (hf.botS ∩ hg.botS)) ∪ (S ∩ (hf.botSᶜ ∩ (hg.botSᶜ ∩ {ω | hf.valR ω = hg.valR ω}))) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff]
    constructor
    · rintro ⟨hωS, he⟩
      rw [wb_eq_iff] at he
      rcases he with ⟨hb1, hb2⟩ | ⟨hb1, hb2, hv⟩
      · exact Or.inl ⟨hωS, (hf.bot_iff ω hωS).mp hb1, (hg.bot_iff ω hωS).mp hb2⟩
      · have h1 : ω ∉ hf.botS := fun m => hb1 ((hf.bot_iff ω hωS).mpr m)
        have h2 : ω ∉ hg.botS := fun m => hb2 ((hg.bot_iff ω hωS).mpr m)
        refine Or.inr ⟨hωS, h1, h2, ?_⟩
        rw [← hf.val_eq ω hωS, ← hg.val_eq ω hωS]
        exact hv
    · rintro (⟨hωS, h1, h2⟩ | ⟨hωS, h1, h2, hv⟩)
      · refine ⟨hωS, ?_⟩
        rw [wb_eq_iff]
        exact Or.inl ⟨(hf.bot_iff ω hωS).mpr h1, (hg.bot_iff ω hωS).mpr h2⟩
      · refine ⟨hωS, ?_⟩
        rw [wb_eq_iff]
        refine Or.inr ⟨?_, ?_, ?_⟩
        · intro hb
          exact h1 ((hf.bot_iff ω hωS).mp hb)
        · intro hb
          exact h2 ((hg.bot_iff ω hωS).mp hb)
        · rw [hf.val_eq ω hωS, hg.val_eq ω hωS]
          exact hv
  rw [heq]
  exact hm

lemma leMeas {F G : Ω → WithBot ℝ} (hS : MeasurableSet S) (hf : WbMeas S F) (hg : WbMeas S G) :
    MeasurableSet {ω | ω ∈ S ∧ F ω ≤ G ω} := by
  have heq : {ω | ω ∈ S ∧ F ω ≤ G ω} =
      (S ∩ hf.botS) ∪ (S ∩ (hg.botSᶜ ∩ {ω | hf.valR ω ≤ hg.valR ω})) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff]
    constructor
    · rintro ⟨hωS, hle⟩
      rw [wb_le_iff] at hle
      rcases hle with hb | ⟨hb, hv⟩
      · exact Or.inl ⟨hωS, (hf.bot_iff ω hωS).mp hb⟩
      · refine Or.inr ⟨hωS, ?_, ?_⟩
        · intro m
          exact hb ((hg.bot_iff ω hωS).mpr m)
        · rw [← hf.val_eq ω hωS, ← hg.val_eq ω hωS]
          exact hv
    · rintro (⟨hωS, h1⟩ | ⟨hωS, h2, hv⟩)
      · refine ⟨hωS, ?_⟩
        rw [wb_le_iff]
        exact Or.inl ((hf.bot_iff ω hωS).mpr h1)
      · refine ⟨hωS, ?_⟩
        rw [wb_le_iff]
        refine Or.inr ⟨?_, ?_⟩
        · intro hb
          exact h2 ((hg.bot_iff ω hωS).mp hb)
        · rw [hf.val_eq ω hωS, hg.val_eq ω hωS]
          exact hv
  rw [heq]
  exact (hS.inter hf.bot_meas).union
    (hS.inter (hg.bot_meas.compl.inter (measurableSet_le hf.val_meas hg.val_meas)))

end WbMeas

end TetrominoDeposition.Exchange.PriceTable
