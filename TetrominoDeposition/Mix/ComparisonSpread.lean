/-
Le Chen. L:tt-directions (Cell/Direction*) with two scales, a loss b and
a displacement w. In sticky units b is A/√α and w is A², so all constants are common to all
fractions. The selector, the exchange of paths and the reflection are used unchanged. Book,
Chapter 19.
-/
module

public import TetrominoDeposition.Cell.DirectionClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Mix.Comparison.Spread

open Graphical Shells.Variables Cell Cell.Direction

/-! ### Slopes and displaced outputs -/

section Offset

variable {C c A η b w h : ℝ} {i y z : ℤ} {p : Budget C c A η}

/-- Conditions on a deterministic slope and displaced output. -/
structure Tilted (p : Budget C c A η) (b w h : ℝ) (y : ℤ) : Prop where
  slope : |h| = p.J * b / w
  lower : p.J * (10 * p.D) * b ≤ h * y
  upper : h * y ≤ p.J * (10 * p.D + 1) * b

def place (p : Budget C c A η) (w : ℝ) : ℤ := ⌈10 * p.D * w⌉

lemma right (p : Budget C c A η) (hb : 0 < b) (hw : 1 ≤ w) :
    Tilted p b w (p.J * b / w) (place p w) := by
  have hj := p.jp
  have hp := zero_lt_one.trans_le hw
  have hm : 0 < p.J * b / w := by positivity
  refine ⟨abs_of_pos hm, ?_, ?_⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (Int.le_ceil (10 * p.D * w)) hm.le)
    exact le_of_eq (by field_simp)
  have hh : (place p w : ℝ) ≤ (10 * p.D + 1) * w := by
    unfold place
    nlinarith [Int.ceil_lt_add_one (10 * p.D * w)]
  exact (mul_le_mul_of_nonneg_left hh hm.le).trans_eq (by field_simp)

lemma left (p : Budget C c A η) (hb : 0 < b) (hw : 1 ≤ w) :
    Tilted p b w (-(p.J * b / w)) (-(place p w)) := by
  have h := right p hb hw
  exact ⟨by rw [abs_neg, h.slope], by simpa using h.lower, by simpa using h.upper⟩

lemma Tilted.pos (h₀ : Tilted p b w h y) (hb : 0 < b) : 0 < h * y := by
  have hd := p.dp
  have hj := p.jp
  exact lt_of_lt_of_le (by positivity) h₀.lower

lemma Tilted.control (h₀ : Tilted p b w h y) (hb : 0 < b) (hw : 0 < w)
    (hi : |(i:ℝ) - y| ≤ 4 * p.D * w) (hz : |(z:ℝ) - 0| ≤ 4 * p.D * w) :
    (4 * p.D * b) / 4 ≤ h * ((i:ℝ) - z) ∧ h * ((i:ℝ) - z) ≤ p.loss * b := by
  have hj := p.jp
  have h₁ (x : ℝ) (hx : |x| ≤ 4 * p.D * w) : |h * x| ≤ p.J * (4 * p.D) * b := by
    rw [abs_mul, h₀.slope]
    exact (mul_le_mul_of_nonneg_left hx (by positivity)).trans_eq (by field_simp)
  have g := abs_le.mp (h₁ _ hi)
  have f := abs_le.mp (h₁ _ hz)
  simp only [mul_sub, sub_zero] at g f
  rw [mul_sub]
  constructor
  · have ht := mul_le_mul_of_nonneg_right p.J4.le (mul_pos p.dp hb).le
    linarith [h₀.lower, mul_pos p.dp hb]
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right p.H (p.J * (18 * p.D + 1))) hb.le)
    linarith [h₀.upper]

lemma Tilted.width (h₀ : Tilted p b w h y) (hb : 0 < b) (hw : 0 < w) {r : ℝ}
    (hr : 4 * p.D * b / 4 ≤ |h| * r) : p.D / p.J * w ≤ r := by
  have hj := p.jp
  rw [h₀.slope] at hr
  refine le_of_mul_le_mul_left ?_ (show 0 < p.J * b / w by positivity)
  exact le_trans (le_of_eq (by field_simp)) hr

end Offset

/-! ### The exceptional event -/

variable {Ω : Type*} {N : Ω → Counts} {M : Ω → Bits} {t : Time} {v b w u : ℝ} {x y z q k : ℤ}

/-- The flat score at y is farther than ub from t v, or a path to y exceeds t v by ub less the
penalty |x - y| b / (2w). -/
def bad (N : Ω → Counts) (M : Ω → Bits) (t : Time) (v b w : ℝ) (y : ℤ) (u : ℝ) : Set Ω :=
  {ω | u * b < |scoreFromZero N (marks ∘ M) .output 0 y t ω - (t:ℝ) * v|} ∪
    {ω | ∃ x q : ℤ, q ∈ weightsAt (N ω) (marks (M ω)) 0 t x y ∧
      u * b < (q:ℝ) - (t:ℝ) * v + |(x:ℝ) - y| * (b / (2 * w))}

lemma outside {ω : Ω} (h : ω ∉ bad N M t v b w y u) :
    |height (N ω) (marks (M ω)) t 0 y - (t:ℝ) * v| ≤ u * b ∧
    ∀ x q : ℤ, q ∈ weightsAt (N ω) (marks (M ω)) 0 t x y →
      (q:ℝ) - (t:ℝ) * v + |(x:ℝ) - y| * (b / (2 * w)) ≤ u * b := by
  constructor
  · rw [ht_zero]
    exact le_of_not_gt fun hh => h (Or.inl hh)
  · exact fun i k hi => le_of_not_gt fun hh => h (Or.inr ⟨i, k, hi, hh⟩)

lemma displace {ω : Ω} (h : ω ∉ bad N M t v b w y u) (hb : 0 < b) (hw : 0 < w)
    (hq : q ∈ weightsAt (N ω) (marks (M ω)) 0 t x y)
    {a : ℝ} (hl : height (N ω) (marks (M ω)) t 0 y ≤ (q:ℝ) + a * b) :
    (t:ℝ) * v - q ≤ (u + a) * b ∧ |(x:ℝ) - y| ≤ (4 * u + 2 * a) * w := by
  obtain ⟨hf, hj⟩ := outside h
  have hd : (t:ℝ) * v - q ≤ (u + a) * b := by linarith [(abs_le.mp hf).1]
  have hg := hj _ _ hq
  have he : |(x:ℝ) - y| * (b / (2 * w)) ≤ (2 * u + a) * b := by linarith
  refine ⟨hd, le_of_mul_le_mul_right (he.trans_eq ?_) (show 0 < b / (2 * w) by positivity)⟩
  field_simp
  ring

lemma locate {ω : Ω} (h : ω ∉ bad N M t v b w y u) (hb : 0 < b) (hw : 0 < w)
    (hq : q ∈ weightsAt (N ω) (marks (M ω)) 0 t x y)
    (he : (q:ℝ) = height (N ω) (marks (M ω)) t 0 y) : |(x:ℝ) - y| ≤ 4 * u * w := by
  simpa only [mul_zero, add_zero] using (displace h hb hw hq (a := 0) (by simp [he])).2

/-! ### The width -/

variable {h C c A η : ℝ} {p : Budget C c A η} {ω : Ω}

def miss (N : Ω → Counts) (M : Ω → Bits) (t : Time) (v b w : ℝ) (p : Budget C c A η) (h : ℝ)
    (y : ℤ) : Set Ω :=
  bad N M t v b w y p.D ∪ {ω | p.H * b < diff (N ω) (marks (M ω)) t h y}

lemma wide_side (hn : good (N ω)) (hd : exactDepth (N ω)) (hb : 0 < b) (hw : 0 < w)
    (ho : Tilted p b w h y) (h₀ : ω ∉ bad N M t v b w 0 p.D) (hg : ω ∉ miss N M t v b w p h y)
    (hz : k ∈ weightsAt (N ω) (marks (M ω)) 0 t z 0)
    (hk : (k:ℝ) = height (N ω) (marks (M ω)) t 0 0)
    (hr : 4 * p.D * b / 4 < height (N ω) (marks (M ω)) t h 0 -
      height (N ω) (marks (M ω)) t 0 0 - h * z) :
    p.D / p.J * w ≤ widthAt N M t (p.loss * b) ω := by
  obtain ⟨i, q, hi, hq⟩ := flat_winner hn (marks (M ω)) t y
  have hz' := locate h₀ hb hw hz hk
  push_cast at hz'
  have hi' := locate (show ω ∉ bad N M t v b w y p.D from fun hh => hg (.inl hh)) hb hw hi hq
  obtain ⟨h₁, h₂⟩ := ho.control hb hw hi' hz'
  have hdif : diff (N ω) (marks (M ω)) t h y ≤ p.loss * b :=
    le_trans (le_of_not_gt (fun hh => hg (.inr hh)))
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hb.le)
  obtain ⟨j, r, hj, hl, hg'⟩ := other_path hn (ho.pos hb) hz hk hi hq hr h₁ h₂ hdif
  have ha := (mul_pos p.lp hb).le
  have hs := selected hn hd (marks (M ω)) t ha
  exact ho.width hb hw (hg'.trans (separation (hs false) (hs true) hj hl hz
    (hk.ge.trans (le_add_of_nonneg_right ha))))

def trouble (N : Ω → Counts) (M : Ω → Bits) (t : Time) (v b w : ℝ) (p : Budget C c A η) : Set Ω :=
  bad N M t v b w 0 p.D ∪ (miss N M t v b w p (p.J * b / w) (place p w) ∪
    miss N M t v b w p (-(p.J * b / w)) (-(place p w)))

lemma wide (hn : good (N ω)) (hd : exactDepth (N ω)) (hb : 0 < b) (hw : 1 ≤ w)
    (hh : ω ∈ high N M t v (p.J * b / w) (4 * p.D * b)) (hg : ω ∉ trouble N M t v b w p) :
    p.D / p.J * w ≤ widthAt N M t (p.loss * b) ω := by
  have hw' := zero_lt_one.trans_le hw
  have h₀ : ω ∉ bad N M t v b w 0 p.D := fun he => hg (.inl he)
  have hf := (abs_le.mp (outside h₀).1).2
  obtain ⟨z, k, hz, hk⟩ := flat_winner hn (marks (M ω)) t 0
  let f := fun h => height (N ω) (marks (M ω)) t h 0
  have ht : 2 * f 0 + (4 * p.D * b) / 2 < f (p.J * b / w) + f (-(p.J * b / w)) := by
    have hh' : 4 * p.D * b < f (p.J * b / w) + f (-(p.J * b / w)) - 2 * (t:ℝ) * v := by
      simpa only [high, mem_ofPred_eq, f, ht_origin, scoreFromZero, comp_apply] using hh
    unfold f at *
    linarith
  rcases signed_gain (h := p.J * b / w) (z := z) ht with he | he
  · exact wide_side hn hd hb hw' (right p hb hw) h₀ (fun h => hg (.inr (.inl h))) hz hk he
  · exact wide_side hn hd hb hw' (left p hb hw) h₀ (fun h => hg (.inr (.inr h))) hz hk
      (by rw [neg_mul, sub_neg_eq_add]; exact he)

/-! ### Probabilities -/

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {α : unitInterval}
  {a d : ℝ}

def Rare (P : Measure Ω) (N : Ω → Counts) (M : Ω → Bits) (t : Time) (v b w C c : ℝ) : Prop :=
  ∀ u : ℝ, 1 ≤ u → ∀ y : ℤ, P.real (bad N M t v b w y u) ≤ 2 * C * Real.exp (-(c * u))

lemma miss_bound (hp : MarkedClocks α P N M) (ht : Rare P N M t v b w C c)
    (hb : 0 < b) (ho : Tilted p b w h y) :
    P.real (miss N M t v b w p h y) ≤ 3 * (η / 32) := by
  have h₀ := ht p.D p.D1 y
  have h₁ : h * y ≤ η / 32 * (p.H * b) := by
    rw [← mul_assoc]
    exact ho.upper.trans (mul_le_mul_of_nonneg_right p.markov hb.le)
  have h₂ := diff_tail hp t (ho.pos hb) (mul_pos p.Hp hb) h₁
  apply (measureReal_union_le _ _).trans
  linarith [p.tail]

lemma probability (p : Budget C c A η) (hp : MarkedClocks α P N M)
    (ht : Rare P N M t v b w C c) (hb : 0 < b) (hw : 1 ≤ w)
    (hh : η < P.real (high N M t v (p.J * b / w) (4 * p.D * b))) :
    η / 2 ≤ P.real {ω | p.D / p.J * w ≤ widthAt N M t (p.loss * b) ω} := by
  let s := {ω | p.D / p.J * w ≤ widthAt N M t (p.loss * b) ω}
  have hu : P.real (high N M t v (p.J * b / w) (4 * p.D * b)) ≤
      P.real s + P.real (trouble N M t v b w p) := by
    refine le_trans (real_mono_ae ?_) (measureReal_union_le _ _)
    filter_upwards [search_event hp.1] with ω hω
    exact fun he => or_iff_not_imp_right.mpr (wide hω.1 hω.2 hb hw he)
  have he : P.real (trouble N M t v b w p) ≤ 8 * (η / 32) := by
    refine (measureReal_union_le _ _).trans ((add_le_add
      (ht p.D p.D1 0) ((measureReal_union_le _ _).trans
        (add_le_add (miss_bound hp ht hb (right p hb hw))
          (miss_bound hp ht hb (left p hb hw))))).trans ?_)
    linarith [p.tail]
  change η / 2 ≤ P.real s
  linarith [p.ep]

/-! ### The cost -/

/-- Joint cost in the units of the two scales. -/
def expense (N : Ω → Counts) (M : Ω → Bits) (t : Time) (v b w a : ℝ) (τ : Bool) (ω : Ω) : ℝ :=
  |start N M t (a * b) τ ω| / w + max 0 ((t:ℝ) * v - reward N M t (a * b) τ ω) / b

omit [IsProbabilityMeasure P] in
lemma expense_meas (hp : MarkedClocks α P N M) (t : Time) (v b w a : ℝ) (τ : Bool) :
    Measurable (expense N M t v b w a τ) := by
  have h₁ := start_meas hp t (a * b) τ
  have h₂ : Measurable (reward N M t (a * b) τ) :=
    (measurable_of_countable (fun x : ℤ => (x:ℝ))).comp (chosen_meas hp t (a * b) τ).snd
  unfold expense
  fun_prop

lemma expense_tail (hp : MarkedClocks α P N M) (hx : Rare P N M t v b w C c)
    (hb : 0 < b) (hw : 0 < w) (ha : 0 < a) (τ : Bool) (hu : 1 ≤ u) :
    P.real {ω | u < expense N M t v b w a τ ω / (5 + 3 * a)} ≤ 2 * C * Real.exp (-(c * u)) := by
  refine le_trans (real_mono_ae ?_) (hx u hu 0)
  filter_upwards [search_event hp.1] with ω hω
  intro h
  by_contra hg
  have hq : Extreme (N ω) (marks (M ω)) t (a * b) τ (chosen N M t (a * b) τ ω) :=
    selected hω.1 hω.2 _ _ (mul_pos ha hb).le _
  obtain ⟨hr, hs⟩ := displace hg hb hw hq.actual hq.close
  rw [Int.cast_zero, sub_zero] at hs
  have h₁ : |start N M t (a * b) τ ω| / w ≤ 4 * u + 2 * a := (div_le_iff₀ hw).mpr hs
  have h₂ : max 0 ((t:ℝ) * v - reward N M t (a * b) τ ω) / b ≤ u + a :=
    (div_le_iff₀ hb).mpr (max_le (mul_nonneg (add_nonneg (zero_le_one.trans hu) ha.le) hb.le) hr)
  apply (show u < expense N M t v b w a τ ω / (5 + 3 * a) from h).not_ge
  apply (div_le_iff₀ (by positivity : 0 < 5 + 3 * a)).mpr
  unfold expense
  nlinarith

lemma priced (hp : MarkedClocks α P N M) (hx : Rare P N M t v b w C c)
    (hC : 0 < C) (hc : 0 < c) (hb : 0 < b) (hw : 0 < w) (ha : 0 < a)
    (hd : 0 < d) (hd' : d ≤ c / 2 / (5 + 3 * a)) (τ : Bool) :
    Integrable (start N M t (a * b) τ) P ∧
    let E := fun ω => Real.exp (d * expense N M t v b w a τ ω)
    Integrable E P ∧ (∫ ω, E ω ∂P) ≤ 2 * C + Real.exp c + 1 := by
  let f := expense N M t v b w a τ
  let g := fun ω => Real.exp (d * f ω)
  have hm : Measurable f := expense_meas hp t v _ _ _ τ
  have hl (ω : Ω) : |start N M t (a * b) τ ω| / w ≤ f ω :=
    le_add_of_nonneg_right (div_nonneg (le_max_left _ _) hb.le)
  have hn (ω : Ω) : 0 ≤ f ω := le_trans (div_nonneg (abs_nonneg _) hw.le) (hl ω)
  have hg := exp_moment (show 0 < 2 * C by positivity) hc
    (hm.aemeasurable.div_const (5 + 3 * a))
    (fun ω => div_nonneg (hn ω) (by positivity))
    (fun _ hu => expense_tail hp hx hb hw ha τ hu)
  have hle (ω : Ω) : g ω ≤ Real.exp (c / 2 * (f ω / (5 + 3 * a))) := by
    apply Real.exp_le_exp.mpr
    rw [← mul_div_assoc, ← div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_right hd' (hn ω)
  have hi : Integrable g P := hg.1.mono' (hm.const_mul d).exp.aestronglyMeasurable
    (Eventually.of_forall fun ω => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact hle ω)
  refine ⟨?_, hi, (integral_mono hi hg.1 hle).trans hg.2⟩
  refine (hi.const_mul (w / d)).mono' (start_meas hp t _ τ).aestronglyMeasurable ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs]
  change |start N M t (a * b) τ ω| ≤ w / d * g ω
  have hu : d * (|start N M t (a * b) τ ω| / w) ≤ g ω :=
    (mul_le_mul_of_nonneg_left (hl ω) hd.le).trans
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  rw [← mul_div_assoc, div_le_iff₀ hw] at hu
  rw [div_mul_eq_mul_div, le_div_iff₀ hd]
  linarith

/-- The two signed means each receive half the mean width. -/
lemma signed_mean (p : Budget C c A η) (hp : MarkedClocks α P N M)
    (ht : Rare P N M t v b w C c) (hb : 0 < b) (hw : 1 ≤ w)
    (hh : η < P.real (high N M t v (p.J * b / w) (4 * p.D * b)))
    (hi : ∀ τ, Integrable (start N M t (p.loss * b) τ) P)
    (hd : d ≤ p.D / p.J * (η / 4)) (τ : Bool) :
    d * w ≤ (if τ then 1 else -1) * ∫ ω, start N M t (p.loss * b) τ ω ∂P := by
  have hw' := zero_lt_one.trans_le hw
  have ha := (mul_pos p.lp hb).le
  have ho := opposite hp t ha
  have hp' := probability p hp ht hb hw hh
  have hq := mul_meas_ge_le_integral_of_nonneg (ordered hp t ha)
    (show Integrable (widthAt N M t (p.loss * b)) P from (hi true).sub (hi false)) (p.D / p.J * w)
  have hg := (mul_le_mul_of_nonneg_left hp'
    (mul_nonneg (div_pos p.dp p.jp).le hw'.le)).trans hq
  unfold widthAt at hg
  rw [integral_sub (hi true) (hi false)] at hg
  have hr := mul_le_mul_of_nonneg_right hd hw'.le
  cases τ <;> simp only [Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul] <;> linarith

end TetrominoDeposition.Mix.Comparison.Spread
