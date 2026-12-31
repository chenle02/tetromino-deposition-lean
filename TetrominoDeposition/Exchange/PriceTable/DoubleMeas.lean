/-
Le Chen. The meeting event is measurable on every positive cut clock time, also
when the original clocks ring there. All scores are integers or vacant, so each
statement on them is a countable combination of the events that a passage has a
given value. This closes the named proposition MeetingR2Open.
-/
module

public import TetrominoDeposition.Exchange.PriceTable.DoubleRing
public import TetrominoDeposition.Exchange.PriceTable.RegularAsm

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Exchange.PriceTable

open Graphical Cell Ages.Insert

namespace DoubleRing

variable {X : Type*} [MeasurableSpace X]

/-! ### Discrete values -/

instance : Countable (WithBot ℤ) := inferInstanceAs (Countable (Option ℤ))

lemma disc {γ : Type*} [Countable γ] {F : X → γ} (h : ∀ v, Measurable fun x => F x = v)
    (p : γ → Prop) : Measurable fun x => p (F x) := by
  have he : (fun x => p (F x)) = fun x => ∃ v, F x = v ∧ p v := by
    funext x
    simp
  rw [he]
  exact Measurable.exists fun v => (h v).and measurable_const

lemma sup_value {Z : X → Set ℤ} (h : ∀ k, Measurable fun x => k ∈ Z x) (m : ℤ) :
    Measurable fun x => sSup (Z x) = m := by
  have he : (fun x => sSup (Z x) = m) = fun x =>
      (m ∈ Z x ∧ ∀ k, k ∈ Z x → k ≤ m) ∨
      (((∀ k, ¬k ∈ Z x) ∨ ∀ K : ℤ, ∃ k, k ∈ Z x ∧ K < k) ∧ m = 0) := by
    funext x
    apply propext
    by_cases hne : (Z x).Nonempty
    · by_cases hb : BddAbove (Z x)
      · constructor
        · rintro rfl
          exact Or.inl ⟨Int.csSup_mem hne hb, fun k hk => le_csSup hb hk⟩
        · rintro (⟨h1, h2⟩ | ⟨h1 | h1, -⟩)
          · exact IsGreatest.csSup_eq ⟨h1, fun k hk => h2 k hk⟩
          · obtain ⟨k, hk⟩ := hne
            exact absurd hk (h1 k)
          · obtain ⟨K, hK⟩ := hb
            obtain ⟨k, hk, hlt⟩ := h1 K
            exact absurd (hK hk) (not_le.mpr hlt)
      · rw [Int.csSup_of_not_bddAbove hb]
        constructor
        · rintro rfl
          refine Or.inr ⟨Or.inr fun K => ?_, rfl⟩
          by_contra hK
          push Not at hK
          exact hb ⟨K, fun k hk => hK k hk⟩
        · rintro (⟨-, h2⟩ | ⟨-, h2⟩)
          · exact absurd ⟨m, fun k hk => h2 k hk⟩ hb
          · exact h2.symm
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]
      simp [eq_comm]
  rw [he]
  exact ((h m).and (Measurable.forall fun k => (h k).imp measurable_const)).or
    (((Measurable.forall fun k => (h k).not).or (Measurable.forall fun K =>
      Measurable.exists fun k => (h k).and measurable_const)).and measurable_const)

lemma top_value {Z : X → Set ℤ} (h : ∀ k, Measurable fun x => k ∈ Z x) (v : WithBot ℤ) :
    Measurable fun x => top (Z x) = v := by
  have hne : Measurable fun x => (Z x).Nonempty := Measurable.exists h
  have he : (fun x => top (Z x) = v) = fun x =>
      ((Z x).Nonempty ∧ ((sSup (Z x) : ℤ) : WithBot ℤ) = v) ∨ (¬(Z x).Nonempty ∧ ⊥ = v) := by
    funext x
    unfold top
    by_cases hx : (Z x).Nonempty <;> simp [hx]
  rw [he]
  exact (hne.and (disc (sup_value h) fun m => (m : WithBot ℤ) = v)).or
    (hne.not.and measurable_const)

/-- An integer value read as a real number. -/
def real (v : WithBot ℤ) : WithBot ℝ := WithBot.map (fun k : ℤ => (k : ℝ)) v

lemma wb_value {F : X → WithBot ℤ} (h : WbMeas univ fun x => real (F x)) (v : WithBot ℤ) :
    Measurable fun x => F x = v := by
  have hb : Measurable fun x => x ∈ h.botS := measurable_mem.mpr h.bot_meas
  have hbot : ∀ x, F x = ⊥ ↔ x ∈ h.botS := fun x => by
    rw [← h.bot_iff x (mem_univ x)]
    unfold real
    cases F x <;> simp
  cases v with
  | bot => simpa only [hbot] using hb
  | coe k =>
    have he : (fun x => F x = (k : WithBot ℤ)) = fun x => ¬x ∈ h.botS ∧ h.valR x = (k:ℝ) := by
      funext x
      have h1 := hbot x
      have h2 := h.val_eq x (mem_univ x)
      rw [← h1, ← h2]
      unfold real
      cases F x <;> simp
    rw [he]
    exact hb.not.and (measurableSet_setOfPred.mp (measurableSet_eq_fun h.val_meas measurable_const))

/-! ### Winners from the values of the passages -/

/-- Every passage value between two moving times is an event. -/
def Values (n : X → Counts) (b : X → Bits) (s t : X → Time) : Prop :=
  ∀ (x y : ℤ) (v : WithBot ℤ),
    Measurable fun ω => passage (n ω) (marks (b ω)) (s ω) (t ω) x y = v

/-- The greatest integer value of a family, vacant if there is none. -/
def best (f : ℤ → WithBot ℤ) : WithBot ℤ := by
  classical
  exact if (∃ k : ℤ, ∃ y, f y = (k : WithBot ℤ)) ∧ ∃ K : ℤ, ∀ k : ℤ, (∃ y, f y = (k : WithBot ℤ)) → k ≤ K
    then ((sSup {k : ℤ | ∃ y, f y = (k : WithBot ℤ)} : ℤ) : WithBot ℤ) else ⊥

lemma best_eq (f : ℤ → WithBot ℤ) : sSup (range fun y => real (f y)) = real (best f) := by
  unfold best
  split_ifs with h
  · obtain ⟨hne, K, hK⟩ := h
    have hm := Int.csSup_mem (s := {k : ℤ | ∃ y, f y = (k : WithBot ℤ)}) hne ⟨K, fun k hk => hK k hk⟩
    have hle : ∀ k ∈ {k : ℤ | ∃ y, f y = (k : WithBot ℤ)},
        k ≤ sSup {k : ℤ | ∃ y, f y = (k : WithBot ℤ)} :=
      fun k hk => le_csSup ⟨K, fun k hk => hK k hk⟩ hk
    generalize sSup {k : ℤ | ∃ y, f y = (k : WithBot ℤ)} = m at hm hle ⊢
    refine IsGreatest.csSup_eq ⟨?_, ?_⟩
    · obtain ⟨y, hy⟩ := hm
      exact ⟨y, congrArg real hy⟩
    · rintro _ ⟨y, rfl⟩
      dsimp only
      cases hy : f y with
      | bot => exact bot_le
      | coe k =>
        have := hle k ⟨y, hy⟩
        change ((k:ℝ) : WithBot ℝ) ≤ ((m:ℝ) : WithBot ℝ)
        exact WithBot.coe_le_coe.mpr (by exact_mod_cast this)
  · change _ = ⊥
    rw [WithBot.sSup_eq_bot_iff]
    by_cases hne : ∃ k : ℤ, ∃ y, f y = (k : WithBot ℤ)
    · right
      rintro ⟨M, hM⟩
      refine h ⟨hne, ?_⟩
      obtain ⟨k0, y0, h0⟩ := hne
      have hb : ∀ (k : ℤ) (y : ℤ), f y = (k : WithBot ℤ) → ((k:ℝ) : WithBot ℝ) ≤ M := fun k y hy =>
        hM ⟨y, congrArg real hy⟩
      cases M with
      | bot => exact absurd (hb k0 y0 h0) (by simp)
      | coe r =>
        refine ⟨⌈r⌉, fun k ⟨y, hy⟩ => ?_⟩
        have h1 : (k:ℝ) ≤ r := WithBot.coe_le_coe.mp (hb k y hy)
        exact_mod_cast h1.trans (Int.le_ceil r)
    · left
      rintro _ ⟨y, rfl⟩
      cases hy : f y with
      | bot => simp [real, hy]
      | coe k => exact absurd ⟨k, y, hy⟩ hne

lemma best_value {f : X → ℤ → WithBot ℤ} (h : ∀ y v, Measurable fun x => f x y = v)
    (v : WithBot ℤ) : Measurable fun x => best (f x) = v := by
  have hk : ∀ k : ℤ, Measurable fun x => ∃ y, f x y = (k : WithBot ℤ) :=
    fun k => Measurable.exists fun y => h y k
  have hc : Measurable fun x => (∃ k : ℤ, ∃ y, f x y = (k : WithBot ℤ)) ∧
      ∃ K : ℤ, ∀ k : ℤ, (∃ y, f x y = (k : WithBot ℤ)) → k ≤ K :=
    (Measurable.exists hk).and (Measurable.exists fun K => Measurable.forall fun k =>
      (hk k).imp measurable_const)
  have hs := disc (sup_value (Z := fun x => {k : ℤ | ∃ y, f x y = (k : WithBot ℤ)}) hk)
    fun m => (m : WithBot ℤ) = v
  have he : (fun x => best (f x) = v) = fun x =>
      (((∃ k : ℤ, ∃ y, f x y = (k : WithBot ℤ)) ∧
        ∃ K : ℤ, ∀ k : ℤ, (∃ y, f x y = (k : WithBot ℤ)) → k ≤ K) ∧
        ((sSup {k : ℤ | ∃ y, f x y = (k : WithBot ℤ)} : ℤ) : WithBot ℤ) = v) ∨
      (¬((∃ k : ℤ, ∃ y, f x y = (k : WithBot ℤ)) ∧
        ∃ K : ℤ, ∀ k : ℤ, (∃ y, f x y = (k : WithBot ℤ)) → k ≤ K) ∧ ⊥ = v) := by
    funext x
    unfold best
    split_ifs with hx
    · simp only [hx, true_and, not_true, false_and, or_false]
    · simp only [hx, false_and, not_false_eq_true, true_and, false_or]
  rw [he]
  exact (hc.and hs).or (hc.not.and measurable_const)

variable {n : X → Counts} {b : X → Bits} {hor : Time} {l : Ordered.Offers} {τ : X → Time}

lemma free_value (h0 : Values n b (fun _ => 0) fun _ => hor) (i : ℤ) (v : WithBot ℤ) :
    Measurable fun x =>
      best (fun y => passage (n x) (marks (b x)) 0 hor y i) = v :=
  best_value (fun y v => h0 y i v) v

lemma pval_eq (n : Counts) (b : Bits) (s t : Time) (x y : ℤ) :
    PriceSample.pval n b s t x y = real (passage n (marks b) s t x y) := rfl

lemma sMax_eq (n : Counts) (b : Bits) (hor : Time) (i : ℤ) :
    PriceSample.sMax n b hor i = real (best fun y => passage n (marks b) 0 hor y i) :=
  best_eq _

lemma posJ_value (h0 : Values n b (fun _ => 0) fun _ => hor)
    (h1 : Values n b (fun _ => 0) τ) (h2 : Values n b τ fun _ => hor) (m : ℤ) :
    Measurable fun x => PriceSample.posJ (n x) (b x) hor l (τ x) = m := by
  refine sup_value (fun w => Measurable.exists fun y => ?_) m
  have h := disc (γ := WithBot ℤ × WithBot ℤ × WithBot ℤ)
    (F := fun x => (passage (n x) (marks (b x)) 0 (τ x) y w,
      passage (n x) (marks (b x)) (τ x) hor w l.j,
      best fun y => passage (n x) (marks (b x)) 0 hor y l.j))
    (fun v => by
      simp only [Prod.ext_iff]
      exact (h1 y w _).and ((h2 w l.j _).and (free_value h0 l.j _)))
    fun v => real v.1 + real v.2.1 = real v.2.2
  simpa only [PriceSample.mJBot, sMax_eq, pval_eq] using h

lemma posA_value (h0 : Values n b (fun _ => 0) fun _ => hor)
    (h1 : Values n b (fun _ => 0) τ) (h2 : Values n b τ fun _ => hor) (m : ℤ) :
    Measurable fun x => PriceSample.posA (n x) (b x) hor l (τ x) = m := by
  refine sup_value (fun w => Measurable.exists fun k => Measurable.exists fun y => ?_) m
  have h := disc (γ := WithBot ℤ × WithBot ℤ × (Fin l.size → WithBot ℤ))
    (F := fun x => (passage (n x) (marks (b x)) 0 (τ x) y w,
      passage (n x) (marks (b x)) (τ x) hor w (l.site k),
      fun i => best fun y => passage (n x) (marks (b x)) 0 hor y (l.site i)))
    (fun v => by
      simp only [Prod.ext_iff, funext_iff]
      exact (h1 y w _).and ((h2 w (l.site k) _).and
        (Measurable.forall fun i => free_value h0 (l.site i) _)))
    fun v => ((l.offer k : ℝ) : WithBot ℝ) + real v.1 + real v.2.1 =
      Finset.univ.sup fun i => ((l.offer i : ℝ) : WithBot ℝ) + real (v.2.2 i)
  simpa only [PriceSample.mABot, sMax_eq, pval_eq] using h

/-! ### The inserted passages -/

variable {N : X → Counts} {B : X → Bits} {f : X → ℝ}

lemma values_fixed (hN : Measurable N) (hB : Measurable B) (hg : ∀ x, good (N x)) (s t : Time) :
    Values N B (fun _ => s) fun _ => t := by
  intro x y v
  rcases le_or_gt s t with hst | hst
  · exact wb_value (WbMeas.pvalW hN hB hst x y MeasurableSet.univ fun ω _ => hg ω) v
  · simp only [passage_lt hst]
    exact measurable_const

lemma values_from (hN : Measurable N) (hB : Measurable B) (hg : ∀ x, good (N x))
    (hf : Measurable f) (t : Time) : Values N B (fun x => (f x).toNNReal) fun _ => t :=
  fun x y v => wb_value (pvalRWindowJ hN hB hf t (t:ℝ) rfl t.coe_nonneg x y
    MeasurableSet.univ fun ω _ => hg ω) v

lemma clock_meas (hf : Measurable f) : Measurable fun x => (f x).toNNReal :=
  continuous_real_toNNReal.measurable.comp hf

lemma site_meas (hN : Measurable N) (y : ℤ) : Measurable fun x => N x y :=
  (measurable_pi_apply y).comp hN

lemma left_value (hN : Measurable N) (hf : Measurable f) (y : ℤ) :
    Measurable fun x => openCount (N x y) (f x).toNNReal :=
  open_meas.comp ((site_meas hN y).prodMk (clock_meas hf))

lemma ring_value (hN : Measurable N) (hg : ∀ x, good (N x)) (hf : Measurable f) (y : ℤ) :
    Measurable fun x => ring (N x) y (f x).toNNReal := by
  have h : MeasurableSet ((fun x => (N x y, (f x).toNNReal)) ⁻¹'
      {p : (Time → ℕ) × Time | 0 < p.2 ∧ openCount p.1 p.2 < CountingPath.path p.1 p.2}) :=
    MeetingR.ringRead_meas.preimage ((site_meas hN y).prodMk (clock_meas hf))
  have he : (fun x => ring (N x) y (f x).toNNReal) = fun x => x ∈
      ((fun x => (N x y, (f x).toNNReal)) ⁻¹'
        {p : (Time → ℕ) × Time | 0 < p.2 ∧ openCount p.1 p.2 < CountingPath.path p.1 p.2}) := by
    funext x
    exact propext (MeetingR.ring_read (hg x).1 y _)
  rw [he]
  exact measurable_mem.mpr h

lemma launch_value (hN : Measurable N) (hB : Measurable B) (hg : ∀ x, good (N x))
    (hf : Measurable f) (z y : ℤ) (e : Bool) :
    Measurable fun x => Launch (N x) (B x) z (f x).toNNReal y e := by
  have hb : Measurable fun x => B x (y, openCount (N x y) (f x).toNNReal) = e := by
    have he : (fun x => B x (y, openCount (N x y) (f x).toNNReal) = e) =
        fun x => ∃ k : ℕ, openCount (N x y) (f x).toNNReal = k ∧ B x (y, k) = e := by
      funext x
      simp
    rw [he]
    refine Measurable.exists fun k => ?_
    exact (measurableSet_setOfPred.mp (left_value hN hf y (measurableSet_singleton k))).and
      (measurableSet_setOfPred.mp
        (((measurable_pi_apply (y, k)).comp hB) (measurableSet_singleton e)))
  exact ((ring_value hN hg hf y).and hb).or
    (measurable_const.and ((ring_value hN hg hf z).not.and measurable_const))

lemma before_value (hN : Measurable N) (hB : Measurable B) (hg : ∀ x, good (N x))
    (hf : Measurable f) (s : Time) (y x0 v : ℤ) :
    Measurable fun x => Before (N x) (B x) s (f x).toNNReal y x0 v := by
  refine Measurable.exists fun p => measurable_const.and (Measurable.and ?_ (Measurable.and ?_ ?_))
  · exact measurableSet_setOfPred.mp (measurableSet_lt measurable_const (clock_meas hf))
  · exact measurableSet_setOfPred.mp (measurableSet_le (left_value hN hf y)
      ((measurable_pi_apply _).comp (site_meas hN y)))
  · exact values_fixed hN hB hg s (Real.toNNReal p) x0 y v

lemma step_value (hN : Measurable N) (hB : Measurable B) (hg : ∀ x, good (N x))
    (hf : Measurable f) (z : ℤ) (s : Time) (y x0 a : ℤ) :
    Measurable fun x => Step (N x) (B x) z s (f x).toNNReal y x0 a := by
  have hL := launch_value hN hB hg hf z y
  refine Measurable.or (Measurable.exists fun e => (hL e).and (Measurable.exists fun c =>
    measurable_const.and (Measurable.exists fun v => ?_)))
    ((Measurable.exists hL).not.and (before_value hN hB hg hf s y x0 a))
  exact (before_value hN hB hg hf s (y+c) x0 v).and measurable_const

lemma across_value (hN : Measurable N) (hB : Measurable B) (hg : ∀ x, good (N x))
    (hf : Measurable f) (z : ℤ) (s t : Time) (y x0 q : ℤ) :
    Measurable fun x => Across (N x) (B x) z s (f x).toNNReal t y x0 q :=
  Measurable.exists fun w => Measurable.exists fun a => Measurable.exists fun d =>
    (step_value hN hB hg hf z s w x0 a).and
      ((values_from hN hB hg hf t w y d).and measurable_const)

/-- Counts and bits with one E inserted at site z and time f. -/
def insN (N : X → Counts) (f : X → ℝ) (z : ℤ) (x : X) : Counts :=
  addRing z (f x).toNNReal (N x)
def insB (N : X → Counts) (B : X → Bits) (f : X → ℝ) (z : ℤ) (x : X) : Bits :=
  addBit z (N x z (f x).toNNReal) true (B x)

lemma ins_fixed (hN : Measurable N) (hB : Measurable B) (hg : ∀ x, good (N x))
    (hf : Measurable f) (z : ℤ) (s t : Time) :
    Values (insN N f z) (insB N B f z) (fun _ => s) fun _ => t := by
  intro x0 y v
  have hu := clock_meas hf
  have hc : Measurable fun x => s < (f x).toNNReal ∧ (f x).toNNReal ≤ t :=
    (measurableSet_setOfPred.mp (measurableSet_lt measurable_const hu)).and
      (measurableSet_setOfPred.mp (measurableSet_le hu measurable_const))
  have he : (fun x => passage (insN N f z x) (marks (insB N B f z x)) s t x0 y = v) = fun x =>
      ((s < (f x).toNNReal ∧ (f x).toNNReal ≤ t) ∧
        top {q | Across (N x) (B x) z s (f x).toNNReal t y x0 q} = v) ∨
      (¬(s < (f x).toNNReal ∧ (f x).toNNReal ≤ t) ∧
        passage (N x) (marks (B x)) s t x0 y = v) := by
    funext x
    unfold insN insB
    by_cases h : s < (f x).toNNReal ∧ (f x).toNNReal ≤ t
    · rw [passage_across (hg x) h.1 h.2]
      simp only [h, and_self, true_and, not_true, false_and, or_false]
    · rw [passage_avoid (hg x).1 (by
        rcases not_and_or.mp h with h | h
        · exact Or.inl (not_lt.mp h)
        · exact Or.inr (not_le.mp h))]
      simp only [h, false_and, not_false_eq_true, true_and, false_or]
  rw [he]
  exact (hc.and (top_value (fun q => across_value hN hB hg hf z s t y x0 q) v)).or
    (hc.not.and (values_fixed hN hB hg s t x0 y v))

lemma ins_to (hN : Measurable N) (hB : Measurable B) (hg : ∀ x, good (N x))
    (hf : Measurable f) (h0 : ∀ x, 0 < f x) (z : ℤ) :
    Values (insN N f z) (insB N B f z) (fun _ => 0) fun x => (f x).toNNReal := by
  intro x0 y v
  have he : (fun x => passage (insN N f z x) (marks (insB N B f z x)) 0 (f x).toNNReal x0 y = v) =
      fun x => top {q | Step (N x) (B x) z 0 (f x).toNNReal y x0 q} = v := by
    funext x
    unfold insN insB
    rw [passage_to (hg x) (Real.toNNReal_pos.mpr (h0 x))]
  rw [he]
  exact top_value (fun q => step_value hN hB hg hf z 0 y x0 q) v

lemma ins_from (hN : Measurable N) (hB : Measurable B) (hg : ∀ x, good (N x))
    (hf : Measurable f) (z : ℤ) (t : Time) :
    Values (insN N f z) (insB N B f z) (fun x => (f x).toNNReal) fun _ => t := by
  intro x0 y v
  have he : (fun x => passage (insN N f z x) (marks (insB N B f z x)) (f x).toNNReal t x0 y = v) =
      fun x => passage (N x) (marks (B x)) (f x).toNNReal t x0 y = v := by
    funext x
    unfold insN insB
    rw [passage_avoid (hg x).1 (Or.inl le_rfl)]
  rw [he]
  exact values_from hN hB hg hf t x0 y v

/-! ### The meeting event -/

/-- Measurable at every positive cut clock time, whether the clocks ring there or not. -/
theorem insEvent_value (hN : Measurable N) (hB : Measurable B) (hg : ∀ x, good (N x))
    {o : X → Cut} (ho : Measurable o) (hor : Time) (horReal : ℝ) (l : Ordered.Offers)
    (h0 : ∀ x, 0 < horReal - (o x).1) {zf : X → ℤ} (hz : Measurable zf) :
    Measurable fun x => PriceSample.insEvent (N x) (B x) hor horReal l (o x) (zf x) := by
  let f : X → ℝ := fun x => horReal - (o x).1
  have hf : Measurable f := measurable_const.sub ho.fst
  have hsite : ∀ k : ℤ, Measurable fun x => (o x).2 = k := fun k =>
    measurableSet_setOfPred.mp (ho.snd (measurableSet_singleton k))
  have key : ∀ z : ℤ, Measurable fun x =>
      PriceSample.insEvent (N x) (B x) hor horReal l (o x) z := by
    intro z
    have hT := ins_fixed hN hB hg hf z 0 hor
    have h1 := ins_to hN hB hg hf h0 z
    have h2 := ins_from hN hB hg hf z hor
    have hA : Measurable fun x => PriceSample.posA (insN N f z x) (insB N B f z x) hor l
        (f x).toNNReal = (o x).2 := by
      have h := disc (F := fun x => (PriceSample.posA (insN N f z x) (insB N B f z x) hor l
          (f x).toNNReal, (o x).2)) (fun v => by
        simp only [Prod.ext_iff]
        exact (posA_value hT h1 h2 _).and (hsite _)) fun v => v.1 = v.2
      exact h
    have hJ : Measurable fun x => PriceSample.posJ (insN N f z x) (insB N B f z x) hor l
        (f x).toNNReal = (o x).2 + 1 := by
      have h := disc (F := fun x => (PriceSample.posJ (insN N f z x) (insB N B f z x) hor l
          (f x).toNNReal, (o x).2)) (fun v => by
        simp only [Prod.ext_iff]
        exact (posJ_value hT h1 h2 _).and (hsite _)) fun v => v.1 = v.2 + 1
      exact h
    have hq : ∀ q : ℚ, Measurable fun x =>
        PriceSample.posA (insN N f z x) (insB N B f z x) hor l (Real.toNNReal (q:ℝ)) =
          PriceSample.posJ (insN N f z x) (insB N B f z x) hor l (Real.toNNReal (q:ℝ)) := by
      intro q
      have g1 := ins_fixed hN hB hg hf z 0 (Real.toNNReal (q:ℝ))
      have g2 := ins_fixed hN hB hg hf z (Real.toNNReal (q:ℝ)) hor
      have h := disc (F := fun x =>
          (PriceSample.posA (insN N f z x) (insB N B f z x) hor l (Real.toNNReal (q:ℝ)),
          PriceSample.posJ (insN N f z x) (insB N B f z x) hor l (Real.toNNReal (q:ℝ))))
        (fun v => by
          simp only [Prod.ext_iff]
          exact (posA_value hT g1 g2 _).and (posJ_value hT g1 g2 _)) fun v => v.1 = v.2
      exact h
    refine hA.and (hJ.and (Measurable.exists fun e => measurable_const.and
      (Measurable.forall fun q => Measurable.imp ?_ (measurable_const.imp (Measurable.imp ?_ (hq q))))))
    · exact measurableSet_setOfPred.mp (measurableSet_lt (hf.sub measurable_const) measurable_const)
    · exact measurableSet_setOfPred.mp (measurableSet_lt measurable_const hf)
  have he : (fun x => PriceSample.insEvent (N x) (B x) hor horReal l (o x) (zf x)) =
      fun x => ∃ z : ℤ, zf x = z ∧ PriceSample.insEvent (N x) (B x) hor horReal l (o x) z := by
    funext x
    simp
  rw [he]
  exact Measurable.exists fun z =>
    (measurableSet_setOfPred.mp (hz (measurableSet_singleton z))).and (key z)

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The named open proposition, from measurable clocks that are good on a measurable set. -/
theorem meetingR2 {N : Ω → Counts} {B : Ω → Bits} {G : Set Ω} (hN : Measurable N)
    (hB : Measurable B) (hG : MeasurableSet G) (hg : ∀ ω ∈ G, good (N ω)) (hor : Time)
    (horReal : ℝ) (l : Ordered.Offers) : MeetingR.MeetingR2Open N B hor horReal l G := by
  have hD := MeetingR.insR2Domain_meas hG hN hg hor horReal
  have key : ∀ zf : Cut × Ω → ℤ, Measurable zf →
      MeasurableSet {p : Cut × Ω | p ∈ MeetingR.insR2Domain hor horReal N G ∧
        PriceSample.insEvent (N p.2) (B p.2) hor horReal l p.1 (zf p)} := by
    intro zf hz
    have h0 : ∀ p : MeetingR.insR2Domain hor horReal N G, 0 < horReal - p.1.1.1 := by
      rintro ⟨p, hp1, hp2⟩
      by_contra h
      exact hp2 (Or.inl ⟨hp1, not_lt.mp h⟩)
    have h := insEvent_value (X := MeetingR.insR2Domain hor horReal N G)
      (N := fun p => N p.1.2) (B := fun p => B p.1.2) (o := fun p => p.1.1)
      (hN.comp (measurable_snd.comp measurable_subtypeVal))
      (hB.comp (measurable_snd.comp measurable_subtypeVal)) (fun p => hg _ p.2.1)
      (measurable_fst.comp measurable_subtypeVal) hor horReal l h0
      (hz.comp measurable_subtypeVal)
    have hi := hD.subtype_image (measurableSet_setOfPred.mpr h)
    convert hi using 1
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_image, Subtype.exists, exists_and_right, exists_eq_right,
      Function.comp_apply]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩
  exact ⟨key _ measurable_fst.snd, key _ (measurable_fst.snd.add_const 1)⟩

/-- Every field of `Regular` for the price sample on marked clocks. -/
theorem price_regular {P : Measure Ω} {α : unitInterval} {N : Ω → Counts} {B : Ω → Bits}
    {W : ℕ → ℝ} {ζ g : ℝ} {G : Set Ω} (hMC : MarkedClocks α P N B) (hG : GoodSet P N B ζ G)
    (n : ℕ) (l : Ordered.Offers) :
    ((priceFamily N B (α : ℝ) W ζ g G).sample n l).Regular :=
  regular_of_R2 hMC hG n l (meetingR2 hMC.1.1 hMC.2.1 hG.1 hG.2.2.1 _ _ l)

end DoubleRing

end TetrominoDeposition.Exchange.PriceTable
