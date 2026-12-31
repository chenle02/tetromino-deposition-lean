/-
Le Chen. The edge chord, module 6: two choices from one output (exchange at a meeting, a
measurable choice with mean displacement at least αl/2). Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.Edge.BoxClaim
public import TetrominoDeposition.Cell.ReachExchange
public import TetrominoDeposition.Cell.ReachInterval
public import TetrominoDeposition.Cell.ReflectScore
public import TetrominoDeposition.Cell.ReflectInputs
public import TetrominoDeposition.Cell.Translations
public import TetrominoDeposition.Cell.PassageValue

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal Nat

namespace TetrominoDeposition.Cell.Edge

open Graphical
open Chord

/-! ### Exchange at a meeting -/

section Meeting

variable {n : Counts} {b : Marks}

/-- Two optimal paths with reversed endpoints exchange their pieces at a meeting
(`Exchange.exchangeStarts`): for y ≤ y' and x' ≤ x,
Q(x, y') + Q(x', y) ≥ Q(x, y) + Q(x', y'). -/
theorem meet_exchange (hn : good n) {s t : Time} (hst : s ≤ t) {x y x' y' q q' : ℤ}
    (hy : y ≤ y') (hx : x' ≤ x) (h1 : passage n b s t x y = ↑q)
    (h2 : passage n b s t x' y' = ↑q') :
    ∃ a c : ℤ, passage n b s t x y' = ↑a ∧ passage n b s t x' y = ↑c ∧ q + q' ≤ a + c := by
  rcases eq_or_lt_of_le hy with rfl | hlt
  · exact ⟨q, q', h1, h2, le_rfl⟩
  obtain ⟨cs1, r1⟩ := ((passage_coe hn hst).mp h1).1
  obtain ⟨cs2, r2⟩ := ((passage_coe hn hst).mp h2).1
  obtain ⟨d1, d2, w1, w2, r1', r2', hsum⟩ :=
    Exchange.exchangeStarts n b hn.1 s t hst y y' hlt cs1 cs2 x x' q q' r1 r2 hx
  have ha : (w2 : WithBot ℤ) ≤ passage n b s t x y' := best_weight hn hst ⟨d2, r2'⟩
  have hc : (w1 : WithBot ℤ) ≤ passage n b s t x' y := best_weight hn hst ⟨d1, r1'⟩
  obtain ⟨a, ea⟩ := WithBot.ne_bot_iff_exists.mp
    (ne_bot_of_gt ((WithBot.bot_lt_coe _).trans_le ha))
  obtain ⟨c, ec⟩ := WithBot.ne_bot_iff_exists.mp
    (ne_bot_of_gt ((WithBot.bot_lt_coe _).trans_le hc))
  rw [← ea, WithBot.coe_le_coe] at ha
  rw [← ec, WithBot.coe_le_coe] at hc
  exact ⟨a, c, ea.symm, ec.symm, by omega⟩

/-- The line score at slope zero (output side) is attained and bounds every passage. -/
lemma line_top (hn : good n) (he : exactDepth n) (b : Marks) (t : Time) (y : ℤ) :
    (∃ x q : ℤ, passage n b 0 t x y = ↑q ∧
      (q : ℝ) = lineScore n b y (initialWindow t) .output 0) ∧
    ∀ x q : ℤ, passage n b 0 t x y = ↑q →
      (q : ℝ) ≤ lineScore n b y (initialWindow t) .output 0 := by
  have hP := scoreLaws.{0}.1 n hn he b y (initialWindow t) .output 0
  dsimp only at hP
  obtain ⟨hG, -, -, -⟩ := hP
  constructor
  · obtain ⟨⟨i, v⟩, hc, hpay⟩ := hG.1
    refine ⟨y + i, v, hc, ?_⟩
    rw [← hpay]; simp [pay]
  · intro x q h
    have hmem : ((x - y, q) : ℤ × ℤ) ∈ choices n b y (initialWindow t) .output := by
      show passage _ _ 0 t (y + (x - y)) y = ↑q
      rw [show y + (x - y) = x by ring]; exact h
    have := hG.2 ⟨_, hmem, rfl⟩
    simpa [pay] using this

/-- Target 1. If a path from x ends at y ≤ 0 with reward q and a flat winner at 0 starts at x_w ≤
x, then Q(x, 0) ≥ Q(x, y) + f(0) − f(y), where f(z) is the line score at slope zero into z. -/
theorem exchange_flat (hn : good n) (he : exactDepth n) {t : Time} {x y xw q qw : ℤ}
    (hy : y ≤ 0) (hx : xw ≤ x) (h1 : passage n b 0 t x y = ↑q)
    (hw : passage n b 0 t xw 0 = ↑qw)
    (hwin : (qw : ℝ) = lineScore n b 0 (initialWindow t) .output 0) :
    ∃ a : ℤ, passage n b 0 t x 0 = ↑a ∧
      (q : ℝ) + lineScore n b 0 (initialWindow t) .output 0 -
        lineScore n b y (initialWindow t) .output 0 ≤ a := by
  obtain ⟨a, c, ea, ec, hle⟩ := meet_exchange hn (zero_le (a := t)) hy hx h1 hw
  have hc := (line_top hn he b t y).2 xw c ec
  refine ⟨a, ea, ?_⟩
  have h2 : ((q + qw : ℤ) : ℝ) ≤ ((a + c : ℤ) : ℝ) := by exact_mod_cast hle
  push_cast at h2
  linarith

end Meeting

/-! ### A measurable choice with fixed tie rules -/

section Choice

open Classical

/-- An enumeration of the pairs (site, reward). -/
def pairOf (k : ℕ) : ℤ × ℤ := Denumerable.ofNat (ℤ × ℤ) k

lemma pairOf_encode (p : ℤ × ℤ) : pairOf (Encodable.encode p) = p := Denumerable.ofNat_encode p

/-- Some path of the window into 0 starts at x and has weight at least q. -/
def pr (l : Time) (G : Film) (x q : ℤ) : Prop := probe (initialWindow l) x 0 q (tape G)

/-- A path into 0 from x ≥ D whose exact best weight q is at least c. -/
def goodP (l : Time) (D c : ℝ) (G : Film) (x q : ℤ) : Prop :=
  D ≤ x ∧ c ≤ q ∧ pr l G x q ∧ ∀ q' : ℤ, pr l G x q' → q' ≤ q

/-- A flat winner into 0: a start x with best weight q, the largest over all starts. -/
def winP (l : Time) (G : Film) (x q : ℤ) : Prop :=
  pr l G x q ∧ ∀ x' q' : ℤ, pr l G x' q' → q' ≤ q

/-- The selection rule: a good pair if one exists, otherwise a flat winner, otherwise (0, 0);
among admissible pairs, the first in the enumeration. -/
def sel (l : Time) (D c : ℝ) (G : Film) (k : ℕ) : Prop :=
  goodP l D c G (pairOf k).1 (pairOf k).2 ∨ ((¬ ∃ x q, goodP l D c G x q) ∧
    (winP l G (pairOf k).1 (pairOf k).2 ∨ ((¬ ∃ x q, winP l G x q) ∧ pairOf k = (0, 0))))

lemma sel_exists (l : Time) (D c : ℝ) (G : Film) : ∃ k, sel l D c G k := by
  by_cases h1 : ∃ x q, goodP l D c G x q
  · obtain ⟨x, q, h⟩ := h1
    exact ⟨Encodable.encode (x, q), Or.inl (by rw [pairOf_encode]; exact h)⟩
  by_cases h2 : ∃ x q, winP l G x q
  · obtain ⟨x, q, h⟩ := h2
    exact ⟨Encodable.encode (x, q), Or.inr ⟨h1, Or.inl (by rw [pairOf_encode]; exact h)⟩⟩
  exact ⟨Encodable.encode ((0 : ℤ), (0 : ℤ)), Or.inr ⟨h1, Or.inr ⟨h2, pairOf_encode _⟩⟩⟩

/-- The chosen pair (start site, reward) of the window film. -/
def choice (l : Time) (D c : ℝ) (G : Film) : ℤ × ℤ := pairOf (Nat.find (sel_exists l D c G))

lemma pr_meas (l : Time) (x q : ℤ) : Measurable fun G => pr l G x q :=
  measurableSet_setOfPred.mp (probe_film_meas (initialWindow l) x 0 q)

lemma goodP_meas (l : Time) (D c : ℝ) (x q : ℤ) : Measurable fun G => goodP l D c G x q := by
  unfold goodP
  exact measurable_const.and (measurable_const.and ((pr_meas l x q).and
    (Measurable.forall fun q' => (pr_meas l x q').imp measurable_const)))

lemma winP_meas (l : Time) (x q : ℤ) : Measurable fun G => winP l G x q := by
  unfold winP
  exact (pr_meas l x q).and (Measurable.forall fun x' => Measurable.forall fun q' =>
    (pr_meas l x' q').imp measurable_const)

lemma goodSet_meas (l : Time) (D c : ℝ) :
    MeasurableSet {G : Film | ∃ x q, goodP l D c G x q} :=
  measurableSet_setOfPred.mpr
    (Measurable.exists fun x => Measurable.exists fun q => goodP_meas l D c x q)

lemma sel_meas (l : Time) (D c : ℝ) (k : ℕ) : MeasurableSet {G | sel l D c G k} := by
  refine measurableSet_setOfPred.mpr ?_
  unfold sel
  have hg : Measurable fun G => ∃ x q, goodP l D c G x q :=
    Measurable.exists fun x => Measurable.exists fun q => goodP_meas l D c x q
  have hw : Measurable fun G => ∃ x q, winP l G x q :=
    Measurable.exists fun x => Measurable.exists fun q => winP_meas l x q
  exact (goodP_meas _ _ _ _ _).or (hg.not.and ((winP_meas _ _ _).or (hw.not.and measurable_const)))

lemma choice_meas (l : Time) (D c : ℝ) : Measurable (choice l D c) :=
  measurable_from_nat.comp (measurable_find (sel_exists l D c) (sel_meas l D c))

lemma choice_spec (l : Time) (D c : ℝ) (G : Film) :
    goodP l D c G (choice l D c G).1 (choice l D c G).2 ∨ ((¬ ∃ x q, goodP l D c G x q) ∧
      (winP l G (choice l D c G).1 (choice l D c G).2 ∨
        ((¬ ∃ x q, winP l G x q) ∧ choice l D c G = (0, 0)))) :=
  Nat.find_spec (sel_exists l D c G)

lemma choice_good {l : Time} {D c : ℝ} {G : Film} (h : ∃ x q, goodP l D c G x q) :
    goodP l D c G (choice l D c G).1 (choice l D c G).2 := by
  rcases choice_spec l D c G with h1 | ⟨h2, -⟩
  · exact h1
  · exact absurd h h2

lemma choice_win {l : Time} {D c : ℝ} {G : Film} (h : ¬ ∃ x q, goodP l D c G x q)
    (hw : ∃ x q, winP l G x q) : winP l G (choice l D c G).1 (choice l D c G).2 := by
  rcases choice_spec l D c G with h1 | ⟨-, h3 | ⟨h4, -⟩⟩
  · exact absurd ⟨_, _, h1⟩ h
  · exact h3
  · exact absurd hw h4

variable {f : Film}

lemma pr_early (hf : readyFilm f) (l : Time) (x q : ℤ) :
    pr l (early l f) x q ↔ (q : WithBot ℤ) ≤ passage (frames f) f.val.2 0 l x 0 :=
  probe_early_iff hf l x 0 q

lemma exact_of {V : WithBot ℤ} {p : ℤ → Prop} (hiff : ∀ q, p q ↔ (q : WithBot ℤ) ≤ V) {q : ℤ}
    (h1 : p q) (h2 : ∀ q', p q' → q' ≤ q) : V = ↑q := by
  have h1' := (hiff q).mp h1
  obtain ⟨p', hp⟩ := WithBot.ne_bot_iff_exists.mp
    (ne_bot_of_gt ((WithBot.bot_lt_coe _).trans_le h1'))
  have hpq := h2 p' ((hiff p').mpr (le_of_eq hp))
  rw [← hp] at h1' ⊢
  rw [WithBot.coe_le_coe] at h1'
  rw [le_antisymm hpq h1']

lemma win_exists (hf : readyFilm f) (l : Time) : ∃ x q, winP l (early l f) x q ∧
    (q : ℝ) = lineScore (frames f) f.val.2 0 (initialWindow l) .output 0 := by
  obtain ⟨⟨x, q, hq, hL⟩, hall⟩ := line_top hf.1 hf.2 f.val.2 l 0
  refine ⟨x, q, ⟨(pr_early hf l x q).mpr (le_of_eq hq.symm), fun x' q' h' => ?_⟩, hL⟩
  have h'' := (pr_early hf l x' q').mp h'
  obtain ⟨p, hp⟩ := WithBot.ne_bot_iff_exists.mp
    (ne_bot_of_gt ((WithBot.bot_lt_coe _).trans_le h''))
  rw [← hp, WithBot.coe_le_coe] at h''
  have h3 := hall x' p hp.symm
  have h4 : (q' : ℝ) ≤ q := by rw [hL]; exact (Int.cast_le.mpr h'').trans h3
  exact_mod_cast h4

/-- On a ready film the chosen reward is the exact passage weight of the chosen start. -/
lemma choice_passage (hf : readyFilm f) (l : Time) (D c : ℝ) :
    passage (frames f) f.val.2 0 l (choice l D c (early l f)).1 0 =
      ↑(choice l D c (early l f)).2 := by
  have hiff := fun x q => pr_early hf l x q
  rcases choice_spec l D c (early l f) with h | ⟨-, h | ⟨h, -⟩⟩
  · exact exact_of (hiff _) h.2.2.1 h.2.2.2
  · exact exact_of (hiff _) h.1 (fun q' hq' => h.2 _ q' hq')
  · obtain ⟨x, q, hw, -⟩ := win_exists hf l
    exact absurd ⟨x, q, hw⟩ h

/-- Without a good pair, the chosen reward is at least the flat score at 0. -/
lemma choice_top (hf : readyFilm f) (l : Time) (D c : ℝ)
    (h : ¬ ∃ x q, goodP l D c (early l f) x q) :
    lineScore (frames f) f.val.2 0 (initialWindow l) .output 0 ≤
      (choice l D c (early l f)).2 := by
  obtain ⟨x, q, hw, hL⟩ := win_exists hf l
  have hc := choice_win h ⟨x, q, hw⟩
  rw [← hL]
  exact_mod_cast hc.2 x q hw.1

lemma goodP_of (hf : readyFilm f) {l : Time} {D c : ℝ} {x q : ℤ} (hD : D ≤ x) (hc : c ≤ q)
    (hp : passage (frames f) f.val.2 0 l x 0 = ↑q) : goodP l D c (early l f) x q :=
  ⟨hD, hc, (pr_early hf l x q).mpr (le_of_eq hp.symm), fun q' h' => by
    rw [pr_early hf, hp, WithBot.coe_le_coe] at h'; exact h'⟩

end Choice

/-! ### Reflection of films -/

section Flip

/-- The spatial reflection x ↦ −x of a film. -/
def flipFilm (f : Film) : Film :=
  ⟨(reflectCounts f.val.1, fun p => f.val.2 (-p.1, p.2)),
    fun i => f.property.1 (-i), fun p => f.property.2 (-p.1, p.2)⟩

lemma flipFilm_meas : Measurable flipFilm := by
  have hm : Measurable (reflectCounts : Counts → Counts) :=
    Measurable.of_eval fun i => measurable_pi_apply (-i)
  have hb : Measurable fun (m : Marks) (p : ℤ × ℕ) => m (-p.1, p.2) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  exact ((hm.comp tape_meas.fst).prodMk (hb.comp tape_meas.snd)).subtype_mk

lemma flip_tape (f : Film) :
    tape (flipFilm f) = (reflectCounts (frames f), marks (reflectBits (flags f))) :=
  Prod.ext rfl (funext fun p => f.property.2 (-p.1, p.2))

lemma flip_early (t : Time) (f : Film) : early t (flipFilm f) = flipFilm (early t f) :=
  Subtype.ext rfl

lemma flip_passage (f : Film) (s t : Time) (x y : ℤ) :
    passage (frames (flipFilm f)) (flipFilm f).val.2 s t x y =
      passage (frames f) f.val.2 s t (-x) (-y) := by
  have h2 : (flipFilm f).val.2 = marks (reflectBits (flags f)) := congrArg Prod.snd (flip_tape f)
  rw [h2, flags_marks f]
  exact reflect_passage (frames f) (flags f) s t x y

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {α : unitInterval}

lemma flip_mp (hcρ : MarkedClocks α ρ frames flags) : MeasurePreserving flipFilm ρ ρ := by
  refine ⟨flipFilm_meas, tape_inj ?_⟩
  rw [Measure.map_map tape_meas flipFilm_meas]
  have h := (input_law (reflect_inputs hcρ) hcρ).comp
    (u := fun z : Counts × Bits => (z.1, marks z.2))
    (measurable_fst.prodMk (marks_meas.comp measurable_snd))
  have e1 : tape ∘ flipFilm = (fun z : Counts × Bits => (z.1, marks z.2)) ∘
      (fun f => ((reflectCounts ∘ frames) f, (reflectBits ∘ flags) f)) :=
    funext fun f => flip_tape f
  have e2 : (tape : Film → Catalogue) = (fun z : Counts × Bits => (z.1, marks z.2)) ∘
      (fun f => (frames f, flags f)) := funext fun f => tape_eq f
  rw [e1]
  conv_rhs => rw [e2]
  exact h.map_eq

end Flip

/-! ### Poisson moments through the exponential moment at θ = 1/r -/

section Poisson

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
lemma pois_mgf {X : Ω → ℕ} {r0 : ℝ≥0} (hX : HasLaw X (poissonMeasure r0) P) (θ : ℝ) :
    Integrable (fun ω => Real.exp (θ * X ω)) P ∧
      ∫ ω, Real.exp (θ * X ω) ∂P = Real.exp (r0 * (Real.exp θ - 1)) := by
  have hmeas : Measurable fun n : ℕ => Real.exp (θ * n) := measurable_from_nat
  refine ⟨?_, ?_⟩
  · have h := integrable_poisson_exp r0 θ
    rw [← hX.map_eq] at h
    exact h.comp_aemeasurable hX.aemeasurable
  · rw [← integral_poisson_exp r0 θ, ← hX.map_eq,
      integral_map hX.aemeasurable hmeas.aestronglyMeasurable]

lemma exp_inv_le {r : ℝ} (hr : 1 ≤ r) : r * (Real.exp (1 / r) - 1) ≤ 1 + 1 / r := by
  have h0 : 0 < r := by linarith
  have hx : |1 / r| ≤ 1 := by
    rw [abs_of_pos (by positivity), div_le_one h0]; exact hr
  have h := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hx)).2
  have h2 : Real.exp (1 / r) - 1 ≤ 1 / r + (1 / r) ^ 2 := by linarith
  calc r * (Real.exp (1 / r) - 1) ≤ r * (1 / r + (1 / r) ^ 2) :=
        mul_le_mul_of_nonneg_left h2 h0.le
    _ = 1 + 1 / r := by field_simp

lemma exp_two_le : Real.exp 2 ≤ 8 := by
  have h := Real.exp_one_lt_d9
  have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [e]; nlinarith [Real.exp_pos 1]

lemma exp_six_ge : (54 : ℝ) ≤ Real.exp 6 := by
  have h := Real.pow_div_factorial_le_exp 6 (by norm_num) 4
  have e : ((4 : ℕ)! : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [e] at h
  norm_num at h
  linarith

omit [IsProbabilityMeasure P] in
/-- Exponential, first and second moments of a Poisson(r) variable, r ≥ 1. -/
lemma pois_facts {X : Ω → ℕ} {r0 : ℝ≥0} (hX : HasLaw X (poissonMeasure r0) P) {r : ℝ}
    (hr : (r0 : ℝ) = r) (h1 : 1 ≤ r) :
    Integrable (fun ω => Real.exp ((X ω : ℝ) / r)) P ∧
      ∫ ω, Real.exp ((X ω : ℝ) / r) ∂P ≤ Real.exp 2 ∧
      Integrable (fun ω => (X ω : ℝ)) P ∧ ∫ ω, (X ω : ℝ) ∂P ≤ r + 2 ∧
      Integrable (fun ω => (X ω : ℝ) ^ 2) P ∧ ∫ ω, (X ω : ℝ) ^ 2 ∂P ≤ 16 * r ^ 2 := by
  have hr0 : 0 < r := by linarith
  obtain ⟨hi, he⟩ := pois_mgf hX (1 / r)
  have e : (fun ω => Real.exp ((X ω : ℝ) / r)) = fun ω => Real.exp (1 / r * X ω) := by
    funext ω; congr 1; ring
  have hiE : Integrable (fun ω => Real.exp ((X ω : ℝ) / r)) P := by rw [e]; exact hi
  have hE1 : ∫ ω, Real.exp ((X ω : ℝ) / r) ∂P ≤ Real.exp (1 + 1 / r) := by
    rw [e, he, hr]; exact Real.exp_le_exp.mpr (exp_inv_le h1)
  have hr1 : 1 / r ≤ 1 := by rw [div_le_one hr0]; exact h1
  have hE2 : Real.exp (1 + 1 / r) ≤ Real.exp 2 := Real.exp_le_exp.mpr (by linarith)
  have hXm : AEStronglyMeasurable (fun ω => (X ω : ℝ)) P :=
    ((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp_aemeasurable
      hX.aemeasurable).aestronglyMeasurable
  have hpt1 : ∀ ω, (X ω : ℝ) ≤ r * Real.exp (-1) * Real.exp ((X ω : ℝ) / r) := by
    intro ω
    have h := Real.add_one_le_exp ((X ω : ℝ) / r - 1)
    rw [sub_add_cancel] at h
    have e2 : Real.exp ((X ω : ℝ) / r - 1) = Real.exp ((X ω : ℝ) / r) * Real.exp (-1) := by
      rw [sub_eq_add_neg, Real.exp_add]
    rw [e2] at h
    calc (X ω : ℝ) = r * ((X ω : ℝ) / r) := by field_simp
      _ ≤ r * (Real.exp ((X ω : ℝ) / r) * Real.exp (-1)) := mul_le_mul_of_nonneg_left h hr0.le
      _ = r * Real.exp (-1) * Real.exp ((X ω : ℝ) / r) := by ring
  have hXi : Integrable (fun ω => (X ω : ℝ)) P :=
    (hiE.const_mul (r * Real.exp (-1))).mono' hXm (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]; exact hpt1 ω)
  have hmean : ∫ ω, (X ω : ℝ) ∂P ≤ r + 2 := by
    have h := integral_mono hXi (hiE.const_mul (r * Real.exp (-1))) hpt1
    rw [integral_const_mul] at h
    have hk : 0 ≤ r * Real.exp (-1) := by positivity
    have h3 : r * Real.exp (-1) * Real.exp (1 + 1 / r) = r * Real.exp (1 / r) := by
      rw [mul_assoc, ← Real.exp_add, show (-1 : ℝ) + (1 + 1 / r) = 1 / r by ring]
    have h4 := exp_inv_le h1
    have h5 : r * Real.exp (1 / r) = r + r * (Real.exp (1 / r) - 1) := by ring
    calc ∫ ω, (X ω : ℝ) ∂P ≤ r * Real.exp (-1) * ∫ ω, Real.exp ((X ω : ℝ) / r) ∂P := h
      _ ≤ r * Real.exp (-1) * Real.exp (1 + 1 / r) := mul_le_mul_of_nonneg_left hE1 hk
      _ = r * Real.exp (1 / r) := h3
      _ ≤ r + 2 := by linarith
  have hpt2 : ∀ ω, (X ω : ℝ) ^ 2 ≤ 2 * r ^ 2 * Real.exp ((X ω : ℝ) / r) := by
    intro ω
    have h := Real.pow_div_factorial_le_exp ((X ω : ℝ) / r) (by positivity) 2
    have e2 : ((2 : ℕ)! : ℝ) = 2 := by norm_num [Nat.factorial]
    rw [e2] at h
    have e3 : (X ω : ℝ) ^ 2 = r ^ 2 * ((X ω : ℝ) / r) ^ 2 := by field_simp
    calc (X ω : ℝ) ^ 2 = r ^ 2 * ((X ω : ℝ) / r) ^ 2 := e3
      _ ≤ r ^ 2 * (2 * Real.exp ((X ω : ℝ) / r)) :=
          mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg r)
      _ = 2 * r ^ 2 * Real.exp ((X ω : ℝ) / r) := by ring
  have hX2i : Integrable (fun ω => (X ω : ℝ) ^ 2) P :=
    (hiE.const_mul (2 * r ^ 2)).mono' (hXm.pow 2) (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt2 ω)
  have hsq : ∫ ω, (X ω : ℝ) ^ 2 ∂P ≤ 16 * r ^ 2 := by
    have h := integral_mono hX2i (hiE.const_mul (2 * r ^ 2)) hpt2
    rw [integral_const_mul] at h
    have hk : 0 ≤ 2 * r ^ 2 := by positivity
    calc ∫ ω, (X ω : ℝ) ^ 2 ∂P ≤ 2 * r ^ 2 * ∫ ω, Real.exp ((X ω : ℝ) / r) ∂P := h
      _ ≤ 2 * r ^ 2 * 8 := mul_le_mul_of_nonneg_left ((hE1.trans hE2).trans exp_two_le) hk
      _ = 16 * r ^ 2 := by ring
  exact ⟨hiE, hE1.trans hE2, hXi, hmean, hX2i, hsq⟩

/-- The lower bound for a mean: Y ≥ D on A and Y ≥ −L everywhere, with an exponential
moment of L at 1/r. -/
lemma mean_lower {Y L : Ω → ℝ} {A : Set Ω} (hA : MeasurableSet A) {D m r : ℝ} (hr : 0 < r)
    (hYi : Integrable Y P) (hLi : Integrable (fun ω => Real.exp (L ω / r)) P)
    (hY : ∀ᵐ ω ∂P, (ω ∈ A → D ≤ Y ω) ∧ -L ω ≤ Y ω) :
    D * P.real A - m * (1 - P.real A) -
        r * Real.exp (-m / r) * ∫ ω, Real.exp (L ω / r) ∂P ≤ ∫ ω, Y ω ∂P := by
  have hind : Integrable (fun ω => A.indicator (1 : Ω → ℝ) ω) P :=
    (integrable_const (1:ℝ)).indicator hA
  have hJ : Integrable (fun ω => 1 - A.indicator (1 : Ω → ℝ) ω) P := (integrable_const 1).sub hind
  have hI1 : Integrable (fun ω => D * A.indicator (1 : Ω → ℝ) ω -
      m * (1 - A.indicator (1 : Ω → ℝ) ω)) P :=
    (hind.const_mul D).sub (hJ.const_mul m)
  have hF : Integrable (fun ω => D * A.indicator (1 : Ω → ℝ) ω -
      m * (1 - A.indicator (1 : Ω → ℝ) ω) - r * Real.exp (-m / r) * Real.exp (L ω / r)) P :=
    hI1.sub (hLi.const_mul _)
  have hle : ∀ᵐ ω ∂P, D * A.indicator (1 : Ω → ℝ) ω - m * (1 - A.indicator (1 : Ω → ℝ) ω) -
      r * Real.exp (-m / r) * Real.exp (L ω / r) ≤ Y ω := by
    filter_upwards [hY] with ω ⟨hA', hL'⟩
    have hpos : 0 ≤ r * Real.exp (-m / r) * Real.exp (L ω / r) := by positivity
    by_cases h : ω ∈ A
    · rw [Set.indicator_of_mem h, Pi.one_apply]
      have := hA' h
      linarith
    · rw [Set.indicator_of_notMem h]
      have hz := Real.add_one_le_exp ((L ω - m) / r)
      have e : Real.exp ((L ω - m) / r) = Real.exp (-m / r) * Real.exp (L ω / r) := by
        rw [← Real.exp_add]; congr 1; ring
      have h3 : L ω - m ≤ r * Real.exp ((L ω - m) / r) := by
        have h4 : (L ω - m) / r ≤ Real.exp ((L ω - m) / r) := by linarith
        calc L ω - m = r * ((L ω - m) / r) := by field_simp
          _ ≤ r * Real.exp ((L ω - m) / r) := mul_le_mul_of_nonneg_left h4 hr.le
      rw [e, ← mul_assoc] at h3
      linarith
  have hval : ∫ ω, (D * A.indicator (1 : Ω → ℝ) ω - m * (1 - A.indicator (1 : Ω → ℝ) ω) -
      r * Real.exp (-m / r) * Real.exp (L ω / r)) ∂P =
      D * P.real A - m * (1 - P.real A) - r * Real.exp (-m / r) * ∫ ω, Real.exp (L ω / r) ∂P := by
    have e1 : ∫ ω, A.indicator (1 : Ω → ℝ) ω ∂P = P.real A := integral_indicator_one hA
    rw [integral_sub hI1 (hLi.const_mul _),
      integral_sub (hind.const_mul D) (hJ.const_mul m),
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_sub (integrable_const 1) hind, e1, integral_const, probReal_univ, smul_eq_mul,
      one_mul]
  rw [← hval]
  exact integral_mono_ae hF hYi hle

lemma le_add_pow {y M : ℝ} (hy : 0 ≤ y) (hM : 0 < M) : y ≤ M + |y| ^ pe / M ^ 79 := by
  rcases le_total y M with h | h
  · have : 0 ≤ |y| ^ pe / M ^ 79 := by positivity
    linarith
  · have hyM : 1 ≤ y / M := by rw [le_div_iff₀ hM]; linarith
    have hp : 1 ≤ (y / M) ^ 79 := one_le_pow₀ hyM
    have e : |y| ^ pe / M ^ 79 = y * (y / M) ^ 79 := by
      rw [abs_of_nonneg hy]; simp only [pe]; field_simp
    rw [e]; nlinarith

/-- Markov at the 80th moment: P(2M ≤ Z) ≤ 2^{−80} ≤ 1/1000 when E|Z|^80 ≤ M^80. -/
lemma markov_two {Z : Ω → ℝ} {M : ℝ} (hM : 0 < M) (hint : Integrable (fun ω => |Z ω| ^ pe) P)
    (hmom : ∫ ω, |Z ω| ^ pe ∂P ≤ M ^ pe) : P.real {ω | 2 * M ≤ Z ω} ≤ 1 / 1000 := by
  have hmk := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω => by positivity) hint
    ((2 * M) ^ pe)
  have hsub : {ω | 2 * M ≤ Z ω} ⊆ {ω | (2 * M) ^ pe ≤ |Z ω| ^ pe} := fun ω hω =>
    pow_le_pow_left₀ (by positivity) ((show 2 * M ≤ Z ω from hω).trans (le_abs_self _)) pe
  have hMp : 0 < M ^ pe := by positivity
  have h := hmk.trans hmom
  have h7 : (1 : ℝ) / 2 ^ pe ≤ 1 / 1000 := by norm_num [pe]
  have hK : (0:ℝ) < 2 ^ pe := by positivity
  refine (measureReal_mono hsub).trans (le_trans ?_ h7)
  generalize P.real {ω | (2 * M) ^ pe ≤ |Z ω| ^ pe} = p at h ⊢
  rw [mul_pow] at h
  generalize (2:ℝ) ^ pe = K at h hK ⊢
  generalize M ^ pe = W at h hMp
  rw [le_div_iff₀ hK]
  nlinarith

end Poisson

/-! ### Two choices from one output -/

section Choices

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}

/-- "Two choices from one output" (the right choice). Under the edge profile v(u) = v0 + α|u|, for
all large l ≤ T a measurable function χ of the window film over [0, l] chooses a start site of
a path into the output 0 (its exact weight is R), with mean displacement between αl/2 and αl +
C, second moment at most C l² and expected positive shortfall from l v0 at most C M_l. -/
theorem two_choices (hc : MarkedClocks α P N B) (hα : 0 < (α:ℝ))
    (hedge : ∀ u, velocity P N (marks ∘ B) u = velocity P N (marks ∘ B) 0 + α * |u|)
    {ρ : Measure Film} [IsProbabilityMeasure ρ] (hcρ : MarkedClocks α ρ frames flags)
    {g : Ω → Film} (hg : MeasurePreserving g P ρ)
    (htape : ∀ᵐ ω ∂P, tape (g ω) = (N ω, marks (B ω))) :
    ∃ C l₀ : ℝ, 0 < C ∧ ∀ l : Time, l₀ ≤ l → ∀ T : ℝ, (l:ℝ) ≤ T →
      ∃ χ R : Film → ℤ, Measurable χ ∧ Measurable R ∧
        (∀ᵐ f ∂ρ, passage (frames f) f.val.2 0 l (χ (early l f)) 0 = ↑(R (early l f))) ∧
        let X := fun ω => (χ (early l (g ω)) : ℝ)
        let S := fun ω => max ((l:ℝ) * velocity P N (marks ∘ B) 0 - R (early l (g ω))) 0
        Integrable X P ∧ Integrable (fun ω => X ω ^ 2) P ∧ Integrable S P ∧
        (α:ℝ) * l / 2 ≤ ∫ ω, X ω ∂P ∧ ∫ ω, X ω ∂P ≤ (α:ℝ) * l + C ∧
        ∫ ω, X ω ^ 2 ∂P ≤ C * (l:ℝ) ^ 2 ∧
        ∫ ω, S ω ∂P ≤ C * Mr P N B (velocity P N (marks ∘ B) 0) T l := by
  set v0 := velocity P N (marks ∘ B) 0 with hv0
  have hα1 : (α:ℝ) ≤ 1 := α.2.2
  set ϱ : ℝ := min (1 / 32) ((α:ℝ) / 20) with hϱdef
  have hϱ0 : 0 < ϱ := lt_min (by norm_num) (by positivity)
  have hϱ : ϱ < 1 / 16 := (min_le_left _ _).trans_lt (by norm_num)
  have hϱα : ϱ ≤ (α:ℝ) / 20 := min_le_right _ _
  obtain ⟨Cρ, t₀, hCρ, hbox⟩ := box_reach hc hα hedge hϱ0 hϱ
  refine ⟨Cρ + 70, max t₀ (max 1 (1 / (α:ℝ))), by linarith, fun l hl T hT => ?_⟩
  have ht₀ : t₀ ≤ l := (le_max_left _ _).trans hl
  have h1 : (1:ℝ) ≤ l := (le_max_left _ _).trans ((le_max_right _ _).trans hl)
  have hαl : 1 ≤ (α:ℝ) * l := by
    have h2 : 1 / (α:ℝ) ≤ l := (le_max_right _ _).trans ((le_max_right _ _).trans hl)
    rw [div_le_iff₀ hα] at h2; linarith
  have hl0 : (0:ℝ) < l := by linarith
  set M := Mr P N B v0 T l with hMdef
  have hM : 0 < M := Mr_pos hl0
  set Cs : ℝ := Cρ + 4 with hCsdef
  set D : ℝ := 4 / 5 * ((α:ℝ) * l) with hDdef
  set c : ℝ := l * v0 - Cs * M with hcdef
  have hready : ∀ᵐ ω ∂P, readyFilm (g ω) := hg.quasiMeasurePreserving.ae (film_ready hcρ)
  have hgood : ∀ᵐ ω ∂P, tape (g ω) = (N ω, marks (B ω)) ∧ readyFilm (g ω) := htape.and hready
  have hgm : Measurable fun ω => early l (g ω) := (early_meas l).comp hg.measurable
  refine ⟨fun G => (choice l D c G).1, fun G => (choice l D c G).2,
    measurable_fst.comp (choice_meas l D c), measurable_snd.comp (choice_meas l D c),
    (film_ready hcρ).mono fun f hf => choice_passage hf l D c, ?_⟩
  intro X S
  have hrr : ((fraction α * (l - 0) : ℝ≥0) : ℝ) = (α:ℝ) * l := by
    rw [tsub_zero, NNReal.coe_mul]; rfl
  obtain ⟨hLe, hLE, hLi, -, hL2i, hL2⟩ :=
    pois_facts (outward_law hc (show (0:Time) ≤ l from zero_le) 0 false) hrr hαl
  obtain ⟨-, -, hRi, hRmean, hR2i, hR2⟩ :=
    pois_facts (outward_law hc (show (0:Time) ≤ l from zero_le) 0 true) hrr hαl
  -- the chosen start lies inside the reach
  have hreach : ∀ᵐ ω ∂P, -((outward false (N ω) (B ω) 0 l 0 : ℕ) : ℝ) ≤ X ω ∧
      X ω ≤ ((outward true (N ω) (B ω) 0 l 0 : ℕ) : ℝ) := by
    filter_upwards [hgood] with ω ⟨ht, hf⟩
    have hfr : frames (g ω) = N ω := congrArg Prod.fst ht
    have hv2 : (g ω).val.2 = marks (B ω) := congrArg Prod.snd ht
    have hp := choice_passage hf l D c
    rw [hfr, hv2] at hp
    have hne : canReach (N ω) (B ω) 0 l (choice l D c (early l (g ω))).1 0 := by
      show passage (N ω) (marks (B ω)) 0 l _ 0 ≠ ⊥
      rw [hp]; exact WithBot.coe_ne_bot
    obtain ⟨e1, e2⟩ := (reach_interval (hfr ▸ hf.1) (zero_le (a := l))).mp hne
    have e1' := (Int.cast_le (R := ℝ)).mpr e1
    have e2' := (Int.cast_le (R := ℝ)).mpr e2
    push_cast at e1' e2'
    show _ ≤ ((choice l D c (early l (g ω))).1 : ℝ) ∧ ((choice l D c (early l (g ω))).1 : ℝ) ≤ _
    constructor <;> linarith
  have hXmeas : Measurable X :=
    (measurable_of_countable (fun z : ℤ => (z : ℝ))).comp
      (measurable_fst.comp ((choice_meas l D c).comp hgm))
  have hRL1 : Integrable (fun ω => ((outward true (N ω) (B ω) 0 l 0 : ℕ) : ℝ) +
      ((outward false (N ω) (B ω) 0 l 0 : ℕ) : ℝ)) P := hRi.add hLi
  have hRL2 : Integrable (fun ω => ((outward true (N ω) (B ω) 0 l 0 : ℕ) : ℝ) ^ 2 +
      ((outward false (N ω) (B ω) 0 l 0 : ℕ) : ℝ) ^ 2) P := hR2i.add hL2i
  have hXi : Integrable X P := hRL1.mono' hXmeas.aestronglyMeasurable (by
    filter_upwards [hreach] with ω ⟨ha, hb⟩
    have h0 := Nat.cast_nonneg (α := ℝ) (outward false (N ω) (B ω) 0 l 0)
    have h0' := Nat.cast_nonneg (α := ℝ) (outward true (N ω) (B ω) 0 l 0)
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith)
  have hX2le : ∀ᵐ ω ∂P, X ω ^ 2 ≤ ((outward true (N ω) (B ω) 0 l 0 : ℕ) : ℝ) ^ 2 +
      ((outward false (N ω) (B ω) 0 l 0 : ℕ) : ℝ) ^ 2 := by
    filter_upwards [hreach] with ω ⟨ha, hb⟩
    have h0 := Nat.cast_nonneg (α := ℝ) (outward false (N ω) (B ω) 0 l 0)
    have h0' := Nat.cast_nonneg (α := ℝ) (outward true (N ω) (B ω) 0 l 0)
    rcases le_total 0 (X ω) with h | h <;> nlinarith
  have hX2i : Integrable (fun ω => X ω ^ 2) P :=
    hRL2.mono' (hXmeas.pow_const 2).aestronglyMeasurable (by
      filter_upwards [hX2le] with ω h
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact h)
  -- the event of a good pair
  set Aset : Set Film := {G | ∃ x q, goodP l D c G x q} with hAsetdef
  set A : Set Ω := {ω | early l (g ω) ∈ Aset} with hAdef
  have hAm : MeasurableSet A := hgm (goodSet_meas l D c)
  have hAD : ∀ ω ∈ A, D ≤ X ω := fun ω hω => (choice_good hω).1
  -- the shortfall
  have hCsM : 0 ≤ Cs * M := mul_nonneg (by linarith) hM.le
  have hS : ∀ᵐ ω ∂P, S ω ≤ Cs * M + Yr N B v0 l ω := by
    filter_upwards [hgood] with ω ⟨ht, hf⟩
    have hfr : frames (g ω) = N ω := congrArg Prod.fst ht
    have hv2 : (g ω).val.2 = marks (B ω) := congrArg Prod.snd ht
    have hY0 := Yr_nonneg (N := N) (B := B) v0 l ω
    show max ((l:ℝ) * v0 - ((choice l D c (early l (g ω))).2 : ℝ)) 0 ≤ _
    by_cases hω : ω ∈ A
    · have hcq := (choice_good hω).2.1
      refine max_le ?_ (by linarith)
      linarith
    · have htop := choice_top hf l D c hω
      rw [hfr, hv2] at htop
      have hYr : Yr N B v0 l ω = max ((l:ℝ) * v0 -
          lineScore (N ω) (marks (B ω)) 0 (initialWindow l) .output 0) 0 := rfl
      refine max_le ?_ (by linarith)
      have := le_max_left ((l:ℝ) * v0 -
        lineScore (N ω) (marks (B ω)) 0 (initialWindow l) .output 0) 0
      linarith
  -- integrability of Y_l, and its mean
  have hYm : AEMeasurable (Yr N B v0 l) P :=
    (aemeasurable_const.sub (flat_aemeas hc l 0)).max aemeasurable_const
  have hYle : ∀ ω, |Yr N B v0 l ω| ≤ |flat N B l 0 ω - l * v0| := by
    intro ω
    rw [abs_of_nonneg (Yr_nonneg _ _ _)]
    refine max_le ?_ (abs_nonneg _)
    rw [abs_sub_comm]; exact le_abs_self _
  have hYint : Integrable (Yr N B v0 l) P :=
    (flat_int hc hα l 0).abs.mono' hYm.aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hYle ω)
  have hYp : Integrable (fun ω => |Yr N B v0 l ω| ^ pe) P :=
    (flat_pow_int hc hα l 0).mono' ((continuous_abs.measurable.comp_aemeasurable hYm).pow_const
      pe).aestronglyMeasurable (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hYle ω) pe)
  have hpn := pnorm_le_Mr hc hα h1 hT
  rw [Real.toNNReal_coe] at hpn
  have hmomX : ∫ ω, |Xr N B v0 l ω| ^ pe ∂P ≤ M ^ pe := moment_le_of_pnorm_le hpn.1
  have hmomY : ∫ ω, |Yr N B v0 l ω| ^ pe ∂P ≤ M ^ pe := moment_le_of_pnorm_le hpn.2
  have hYmean : ∫ ω, Yr N B v0 l ω ∂P ≤ 2 * M := by
    have hb : Integrable (fun ω => M + |Yr N B v0 l ω| ^ pe / M ^ 79) P :=
      (integrable_const M).add (hYp.div_const _)
    have h := integral_mono hYint hb fun ω => le_add_pow (Yr_nonneg _ _ _) hM
    rw [integral_add (integrable_const _) (hYp.div_const _), integral_const, probReal_univ,
      smul_eq_mul, one_mul, integral_div] at h
    have e : M ^ pe / M ^ 79 = M := by simp only [pe]; field_simp
    have h2 : (∫ ω, |Yr N B v0 l ω| ^ pe ∂P) / M ^ 79 ≤ M ^ pe / M ^ 79 :=
      div_le_div_of_nonneg_right hmomY (by positivity)
    linarith
  -- the probability of a good pair
  have hEX := markov_two (Z := Xr N B v0 l) hM (Xr_integrable hc hα l) hmomX
  have hEY := markov_two (Z := Yr N B v0 l) hM hYp hmomY
  have hE0 : P.real {ω | ¬ (tape (g ω) = (N ω, marks (B ω)) ∧ readyFilm (g ω))} = 0 := by
    rw [measureReal_def, ae_iff.mp hgood, ENNReal.toReal_zero]
  have hE1 := hbox l ht₀ T hT (-(⌊ϱ * l⌋₊ : ℤ))
  have key := hE1.trans (measureReal_mono (μ := P) (show _ ⊆
      A ∪ {ω | 2 * M ≤ Xr N B v0 l ω} ∪ {ω | 2 * M ≤ Yr N B v0 l ω} ∪
        {ω | ¬ (tape (g ω) = (N ω, marks (B ω)) ∧ readyFilm (g ω))} from fun ω hω => by
    by_cases h0 : ¬ (tape (g ω) = (N ω, marks (B ω)) ∧ readyFilm (g ω))
    · exact Or.inr h0
    by_cases hX : 2 * M ≤ Xr N B v0 l ω
    · exact Or.inl (Or.inl (Or.inr hX))
    by_cases hY : 2 * M ≤ Yr N B v0 l ω
    · exact Or.inl (Or.inr hY)
    refine Or.inl (Or.inl (Or.inl ?_))
    simp only [not_not, not_le] at h0 hX hY
    obtain ⟨ht, hf⟩ := h0
    obtain ⟨y, hy, x, q, hxy, hpq, hq⟩ := hω
    rw [← hv0, ← hMdef] at hq
    have hfr : frames (g ω) = N ω := congrArg Prod.fst ht
    have hv2 : (g ω).val.2 = marks (B ω) := congrArg Prod.snd ht
    have hgn : good (N ω) := hfr ▸ hf.1
    have hen : exactDepth (N ω) := hfr ▸ hf.2
    have hrw : passage (frames (g ω)) (g ω).val.2 0 l = passage (N ω) (marks (B ω)) 0 l := by
      rw [hfr, hv2]
    rw [Finset.mem_Icc] at hy
    have hy0 : y ≤ 0 := by have := hy.2; omega
    have hn0 : ((⌊ϱ * l⌋₊ : ℕ) : ℝ) ≤ ϱ * l := Nat.floor_le (by positivity)
    have hϱl : ϱ * l ≤ (α:ℝ) * l / 20 := by
      calc ϱ * l ≤ (α:ℝ) / 20 * l := mul_le_mul_of_nonneg_right hϱα hl0.le
        _ = (α:ℝ) * l / 20 := by ring
    have hyr : -((α:ℝ) * l / 20) ≤ (y:ℝ) := by
      have h3 : ((-(⌊ϱ * l⌋₊ : ℤ) : ℤ) : ℝ) ≤ y := by exact_mod_cast hy.1
      push_cast at h3
      linarith only [h3, hn0, hϱl]
    have hxy' : (y:ℝ) + 9 / 10 * ((α:ℝ) * l) ≤ x := by
      have e : (0.9 : ℝ) * α * l = 9 / 10 * ((α:ℝ) * l) := by norm_num; ring
      rw [← e]; exact hxy
    have hDx : D ≤ x := by rw [hDdef]; linarith only [hxy', hyr, hαl]
    obtain ⟨⟨xw, qw, hpw, hLw⟩, -⟩ := line_top hgn hen (marks (B ω)) l 0
    have hYr : Yr N B v0 l ω = max ((l:ℝ) * v0 -
        lineScore (N ω) (marks (B ω)) 0 (initialWindow l) .output 0) 0 := rfl
    have hqw : (l:ℝ) * v0 - 2 * M < qw := by
      have := le_max_left ((l:ℝ) * v0 -
        lineScore (N ω) (marks (B ω)) 0 (initialWindow l) .output 0) 0
      rw [hLw]; linarith only [this, hY, hYr]
    have h2M : 2 * M ≤ Cs * M := by rw [hCsdef, add_mul]; linarith [mul_pos hCρ hM]
    show ∃ x q, goodP l D c (early l (g ω)) x q
    rcases le_or_gt x xw with hle | hlt
    · refine ⟨xw, qw, goodP_of hf (hDx.trans (by exact_mod_cast hle)) ?_
        (by rw [hrw]; exact hpw)⟩
      rw [hcdef]; linarith only [h2M, hqw]
    · obtain ⟨a, c', ea, ec, hsum⟩ := meet_exchange hgn (zero_le (a := l)) hy0 hlt.le hpq hpw
      have hc' := (line_top hgn hen (marks (B ω)) l y).2 xw c' ec
      have hys : y ∈ sites l := by
        simp only [sites, Finset.mem_Icc]
        have h4 : ⌊ϱ * l⌋₊ ≤ ⌊(l:ℝ)⌋₊ := Nat.floor_mono (mul_le_of_le_one_left hl0.le (by linarith))
        have h5 := hy.1
        constructor <;> omega
      have hXy : lineScore (N ω) (marks (B ω)) y (initialWindow l) .output 0 - l * v0 ≤
          Xr N B v0 l ω :=
        (le_max_left _ _).trans (Finset.le_sup' (fun y => max (flat N B l y ω - l * v0) 0) hys)
      have hs : ((q + qw : ℤ) : ℝ) ≤ ((a + c' : ℤ) : ℝ) := by exact_mod_cast hsum
      push_cast at hs
      refine ⟨x, a, goodP_of hf hDx ?_ (by rw [hrw]; exact ea)⟩
      rw [hcdef, hCsdef, add_mul]; linarith only [hq, hqw, hc', hXy, hs, hX]) (measure_ne_top _ _))
  have u1 := measureReal_union_le (μ := P) (A ∪ {ω | 2 * M ≤ Xr N B v0 l ω} ∪
    {ω | 2 * M ≤ Yr N B v0 l ω}) {ω | ¬ (tape (g ω) = (N ω, marks (B ω)) ∧ readyFilm (g ω))}
  have u2 := measureReal_union_le (μ := P) (A ∪ {ω | 2 * M ≤ Xr N B v0 l ω})
    {ω | 2 * M ≤ Yr N B v0 l ω}
  have u3 := measureReal_union_le (μ := P) A {ω | 2 * M ≤ Xr N B v0 l ω}
  rw [show (0.99 : ℝ) = 99 / 100 by norm_num] at key
  have hPA : 49 / 50 ≤ P.real A := by linarith
  have hp1 : P.real A ≤ 1 := measureReal_le_one
  -- the integrable shortfall
  have hSm : Measurable S :=
    (measurable_const.sub ((measurable_of_countable (fun z : ℤ => (z : ℝ))).comp
      (measurable_snd.comp ((choice_meas l D c).comp hgm)))).max measurable_const
  have hCY : Integrable (fun ω => Cs * M + Yr N B v0 l ω) P := (integrable_const _).add hYint
  have hSi : Integrable S P := hCY.mono' hSm.aestronglyMeasurable (by
    filter_upwards [hS] with ω h
    have h0 : 0 ≤ S ω := le_max_right _ _
    rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h)
  refine ⟨hXi, hX2i, hSi, ?_, ?_, ?_, ?_⟩
  · -- the mean is at least αl/2
    have hml := mean_lower (P := P) hAm (D := D) (m := 8 * ((α:ℝ) * l)) (r := (α:ℝ) * l)
      (by positivity) hXi hLe (by
        filter_upwards [hreach] with ω h
        exact ⟨hAD ω, h.1⟩)
    have he8 : Real.exp (-(8 * ((α:ℝ) * l)) / ((α:ℝ) * l)) = Real.exp (-8) := by
      congr 1; field_simp
    rw [he8] at hml
    have h6 : Real.exp (-8) * Real.exp 2 ≤ 1 / 54 := by
      rw [← Real.exp_add, show (-8 : ℝ) + 2 = -6 by norm_num, Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) exp_six_ge
    have h7 : (α:ℝ) * l * Real.exp (-8) *
        ∫ ω, Real.exp (((outward false (N ω) (B ω) 0 l 0 : ℕ) : ℝ) / ((α:ℝ) * l)) ∂P ≤
          (α:ℝ) * l / 54 := by
      calc _ ≤ (α:ℝ) * l * Real.exp (-8) * Real.exp 2 :=
            mul_le_mul_of_nonneg_left hLE (by positivity)
        _ = (α:ℝ) * l * (Real.exp (-8) * Real.exp 2) := by ring
        _ ≤ (α:ℝ) * l * (1 / 54) := mul_le_mul_of_nonneg_left h6 (by positivity)
        _ = (α:ℝ) * l / 54 := by ring
    have hD0 : 0 ≤ D := by positivity
    have h8 : D * (49 / 50) ≤ D * P.real A := mul_le_mul_of_nonneg_left hPA hD0
    have h9 : 8 * ((α:ℝ) * l) * (1 - P.real A) ≤ 8 * ((α:ℝ) * l) * (1 / 50) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hr0 : 0 ≤ (α:ℝ) * l := by positivity
    linarith
  · -- the mean is at most αl + C
    have h := integral_mono_ae hXi hRi (by filter_upwards [hreach] with ω h; exact h.2)
    linarith
  · -- the second moment
    have h := integral_mono_ae hX2i hRL2 hX2le
    rw [integral_add hR2i hL2i] at h
    have hal : ((α:ℝ) * l) ^ 2 ≤ (l:ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by nlinarith) 2
    have hCl : 0 ≤ Cρ * (l:ℝ) ^ 2 := mul_nonneg hCρ.le (sq_nonneg _)
    have e : (Cρ + 70) * (l:ℝ) ^ 2 = Cρ * (l:ℝ) ^ 2 + 70 * (l:ℝ) ^ 2 := by ring
    have hR2' : ∫ ω, ((outward true (N ω) (B ω) 0 l 0 : ℕ) : ℝ) ^ 2 ∂P ≤
        16 * ((α:ℝ) * l) ^ 2 := hR2
    have hL2' : ∫ ω, ((outward false (N ω) (B ω) 0 l 0 : ℕ) : ℝ) ^ 2 ∂P ≤
        16 * ((α:ℝ) * l) ^ 2 := hL2
    rw [e]
    refine (h.trans (add_le_add hR2' hL2')).trans ?_
    linarith [sq_nonneg (l:ℝ)]
  · -- the shortfall
    have h := integral_mono_ae hSi hCY hS
    rw [integral_add (integrable_const _) hYint, integral_const, probReal_univ, smul_eq_mul,
      one_mul] at h
    have hCM : 0 ≤ Cρ * M := mul_nonneg hCρ.le hM.le
    have e1 : Cs * M = Cρ * M + 4 * M := by rw [hCsdef]; ring
    have e2 : (Cρ + 70) * M = Cρ * M + 70 * M := by ring
    rw [e2]
    refine h.trans ?_
    linarith

omit [IsProbabilityMeasure P] in
lemma transfer {ρ : Measure Film} {g₁ g₂ : Ω → Film} (h₁ : MeasurePreserving g₁ P ρ)
    (h₂ : MeasurePreserving g₂ P ρ) {Φ : Film → ℝ} (hΦ : Measurable Φ) :
    ∫ ω, Φ (g₁ ω) ∂P = ∫ ω, Φ (g₂ ω) ∂P ∧
      (Integrable (fun ω => Φ (g₁ ω)) P ↔ Integrable (fun ω => Φ (g₂ ω)) P) := by
  have hi : ∀ g' : Ω → Film, MeasurePreserving g' P ρ →
      ∫ ω, Φ (g' ω) ∂P = ∫ f, Φ f ∂ρ := fun g' hg' => by
    rw [← hg'.map_eq, integral_map hg'.measurable.aemeasurable hΦ.aestronglyMeasurable]
  have hj : ∀ g' : Ω → Film, MeasurePreserving g' P ρ →
      (Integrable (fun ω => Φ (g' ω)) P ↔ Integrable Φ ρ) := fun g' hg' => by
    rw [← hg'.map_eq, integrable_map_measure hΦ.aestronglyMeasurable hg'.measurable.aemeasurable]
    rfl
  exact ⟨(hi g₁ h₁).trans (hi g₂ h₂).symm, (hj g₁ h₁).trans (hj g₂ h₂).symm⟩

/-- "Reflection gives a choice of mean −m*": the left choice, through the measure-preserving
spatial reflection of films. -/
theorem two_choices_left (hc : MarkedClocks α P N B) (hα : 0 < (α:ℝ))
    (hedge : ∀ u, velocity P N (marks ∘ B) u = velocity P N (marks ∘ B) 0 + α * |u|)
    {ρ : Measure Film} [IsProbabilityMeasure ρ] (hcρ : MarkedClocks α ρ frames flags)
    {g : Ω → Film} (hg : MeasurePreserving g P ρ)
    (htape : ∀ᵐ ω ∂P, tape (g ω) = (N ω, marks (B ω))) :
    ∃ C l₀ : ℝ, 0 < C ∧ ∀ l : Time, l₀ ≤ l → ∀ T : ℝ, (l:ℝ) ≤ T →
      ∃ χ R : Film → ℤ, Measurable χ ∧ Measurable R ∧
        (∀ᵐ f ∂ρ, passage (frames f) f.val.2 0 l (χ (early l f)) 0 = ↑(R (early l f))) ∧
        let X := fun ω => (χ (early l (g ω)) : ℝ)
        let S := fun ω => max ((l:ℝ) * velocity P N (marks ∘ B) 0 - R (early l (g ω))) 0
        Integrable X P ∧ Integrable (fun ω => X ω ^ 2) P ∧ Integrable S P ∧
        ∫ ω, X ω ∂P ≤ -((α:ℝ) * l / 2) ∧ -((α:ℝ) * l + C) ≤ ∫ ω, X ω ∂P ∧
        ∫ ω, X ω ^ 2 ∂P ≤ C * (l:ℝ) ^ 2 ∧
        ∫ ω, S ω ∂P ≤ C * Mr P N B (velocity P N (marks ∘ B) 0) T l := by
  obtain ⟨C, l₀, hC, h⟩ := two_choices hc hα hedge hcρ hg htape
  refine ⟨C, l₀, hC, fun l hl T hT => ?_⟩
  obtain ⟨χ, R, hχ, hR, hae, hrest⟩ := h l hl T hT
  dsimp only at hrest
  obtain ⟨hXi, hX2i, hSi, hlo, hup, hsq, hsh⟩ := hrest
  have hfl := flip_mp hcρ
  have hg2 : MeasurePreserving (fun ω => flipFilm (g ω)) P ρ := hfl.comp hg
  set v0 := velocity P N (marks ∘ B) 0
  have hΦ : Measurable fun f => (χ (early l f) : ℝ) :=
    (measurable_of_countable (fun z : ℤ => (z : ℝ))).comp (hχ.comp (early_meas l))
  have hΦ2 : Measurable fun f => (χ (early l f) : ℝ) ^ 2 := hΦ.pow_const 2
  have hΨ : Measurable fun f => max ((l:ℝ) * v0 - R (early l f)) 0 :=
    (measurable_const.sub ((measurable_of_countable (fun z : ℤ => (z : ℝ))).comp
      (hR.comp (early_meas l)))).max measurable_const
  obtain ⟨e1, i1⟩ := transfer hg2 hg hΦ
  obtain ⟨e2, i2⟩ := transfer hg2 hg hΦ2
  obtain ⟨e3, i3⟩ := transfer hg2 hg hΨ
  refine ⟨fun G => -χ (flipFilm G), fun G => R (flipFilm G),
    (measurable_of_countable (fun z : ℤ => -z)).comp (hχ.comp flipFilm_meas),
    hR.comp flipFilm_meas, ?_, ?_⟩
  · filter_upwards [hfl.quasiMeasurePreserving.ae hae] with f hf
    rw [flip_early, flip_passage, neg_zero] at hf
    exact hf
  intro X S
  have hX : X = fun ω => -((χ (early l (flipFilm (g ω))) : ℤ) : ℝ) := by
    funext ω
    show ((-χ (flipFilm (early l (g ω))) : ℤ) : ℝ) = _
    rw [flip_early, Int.cast_neg]
  have hS : S = fun ω => max ((l:ℝ) * v0 - R (early l (flipFilm (g ω)))) 0 := by
    funext ω
    show max ((l:ℝ) * v0 - R (flipFilm (early l (g ω)))) 0 = _
    rw [flip_early]
  have hX2 : (fun ω => X ω ^ 2) = fun ω => ((χ (early l (flipFilm (g ω))) : ℤ) : ℝ) ^ 2 := by
    funext ω; rw [hX, neg_sq]
  rw [hX2]
  rw [hX, hS]
  refine ⟨(i1.mpr hXi).neg, i2.mpr hX2i, i3.mpr hSi, ?_, ?_, ?_, ?_⟩
  · rw [integral_neg, e1]; linarith
  · rw [integral_neg, e1]; linarith
  · rw [e2]; exact hsq
  · rw [e3]; exact hsh

end Choices

end TetrominoDeposition.Cell.Edge
