/-
Le Chen. One attempt with j windows: except at cost C e^{-κj} the two paths start in reversed
order and lose at most Kj in units of the scale. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.TwoProfiles.Search.PathTail
public import TetrominoDeposition.Cell.TwoProfiles.Search.PathRoute
public import TetrominoDeposition.Cell.TwoProfiles.Search.Chernoff
public import TetrominoDeposition.Ring.Join.Target
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Real

namespace TetrominoDeposition.Cell.TwoProfiles

open Graphical Cell

universe u

/-- The sign of the mean displacement of each choice. -/
abbrev side (τ : Bool) : ℝ := if τ then 1 else -1

/-- The shortfall of one step in units of the scale, times the rate c. -/
def shortfall (c b K : ℝ) (zq : ℤ × ℤ) : ℝ := c * (max 0 (K - zq.2) / b)

/-- The facts of `Ring.Join.Directions` at duration s on the enlarged space,
with b the scale at s. -/
def StepFacts {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (N : Ω → Counts) (M : Ω → Bits)
    (F : Bool → Catalogue × ℝ → ℤ × ℤ) (s : Time) (v b c C : ℝ) : Prop :=
  (∀ τ, Measurable (F τ)) ∧
  (∀ τ x x' θ, atCut s x = atCut s x' → F τ (x, θ) = F τ (x', θ)) ∧
  (∀ᵐ p ∂(P.prod coins), ∀ τ, (F τ (readStep N M 0 p)).2 ∈
    weightsAt (N p.1) (marks (M p.1)) 0 s (F τ (readStep N M 0 p)).1 0) ∧
  ∀ τ, Integrable (fun p => ((F τ (readStep N M 0 p)).1 : ℝ)) (P.prod coins) ∧
    c * b ^ 2 ≤ side τ * ∫ p, ((F τ (readStep N M 0 p)).1 : ℝ) ∂(P.prod coins) ∧
    Integrable (fun p => exp (c * (|((F τ (readStep N M 0 p)).1 : ℝ)| / b ^ 2 +
      max 0 ((s:ℝ) * v - (F τ (readStep N M 0 p)).2) / b))) (P.prod coins) ∧
    (∫ p, exp (c * (|((F τ (readStep N M 0 p)).1 : ℝ)| / b ^ 2 +
      max 0 ((s:ℝ) * v - (F τ (readStep N M 0 p)).2) / b)) ∂(P.prod coins)) ≤ C

/-- The two choices at every large duration, read on the enlarged space. -/
lemma directions_facts {α : unitInterval} {v : ℝ} {B : ℝ → ℝ}
    (h : Ring.Join.Directions.{u} α v B) :
    ∃ c C t₁ : ℝ, 0 < c ∧ 0 < C ∧ ∀ s : Time, t₁ ≤ (s:ℝ) →
      ∃ F : Bool → Catalogue × ℝ → ℤ × ℤ,
        ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (N : Ω → Counts) (M : Ω → Bits), MarkedClocks α P N M →
          StepFacts P N M F s v (B s) c C := by
  obtain ⟨c, C, t₁, hc, hC, h⟩ := h
  refine ⟨c, C, t₁, hc, hC, fun s hs => ?_⟩
  obtain ⟨F, hF, hloc, hall⟩ := h s hs
  refine ⟨F, fun Ω _ P _ N M hm => ?_⟩
  have hi : IndepFun (fun p : Ω × (ℕ → ℝ) => (N p.1, M p.1)) (fun p => p.2 0) (P.prod coins) :=
    (coins_indep_clocks hm).comp measurable_id (measurable_pi_apply 0)
  obtain ⟨hr, hf⟩ := hall (Ω × (ℕ → ℝ)) (P.prod coins) (N ∘ Prod.fst) (M ∘ Prod.fst)
    (fun p => p.2 0) (extend_clocks hm) (coin_law 0) hi
  exact ⟨hF, hloc, hr, hf⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval}
  {F : Bool → Catalogue × ℝ → ℤ × ℤ} {s : Time} {v b c C : ℝ}

/-- The displacement of a path in its own direction exceeds m/2 except at an
exponentially small cost, for m at most (c/2) j b². -/
lemma displacement_tail (hm : MarkedClocks α P N M) (hc : 0 < c) (hC : 0 < C) (hb : 0 < b)
    (hF : StepFacts P N M F s v b c C) {l : ℝ} (hl : 0 < l) (hla : l ≤ c / 2)
    (hlc : l ≤ c * c ^ 2 / (52 * C)) (g : ℤ × ℤ → ℝ) (τ : Bool) (j : ℕ) (y : ℤ) {m : ℝ}
    (hmj : m ≤ c / 2 * j * b ^ 2) :
    (P.prod coins).real {p | side τ * ((onSpace (F τ) s g N M j y p).1 - y) ≤ m / 2} ≤
      exp (-(l * c / 4 * j)) := by
  obtain ⟨hFm, hloc, hr, hf⟩ := hF
  obtain ⟨hZ, hmean, hE, hEC⟩ := hf τ
  have hb2 : 0 < b ^ 2 := by positivity
  have hsq : side τ * side τ = 1 := by cases τ <;> simp [side]
  have habs : |side τ| = 1 := by cases τ <;> simp [side]
  let Y : Ω × (ℕ → ℝ) → ℝ := fun p => side τ / b ^ 2 * ((F τ (readStep N M 0 p)).1 : ℝ)
  have hYi : Integrable Y (P.prod coins) := hZ.const_mul _
  have hYa : ∀ p, |Y p| = |((F τ (readStep N M 0 p)).1 : ℝ)| / b ^ 2 := fun p => by
    simp only [Y]
    rw [abs_mul, abs_div, habs, abs_of_pos hb2]
    ring
  have hYm : c ≤ ∫ p, Y p ∂(P.prod coins) := by
    simp only [Y]
    rw [integral_const_mul, div_mul_eq_mul_div, le_div_iff₀ hb2]
    exact hmean
  have hle : ∀ p, exp (c * |Y p|) ≤ exp (c * (|((F τ (readStep N M 0 p)).1 : ℝ)| / b ^ 2 +
      max 0 ((s:ℝ) * v - (F τ (readStep N M 0 p)).2) / b)) := fun p => by
    rw [hYa]
    have : 0 ≤ max 0 ((s:ℝ) * v - (F τ (readStep N M 0 p)).2) / b := by positivity
    gcongr
    linarith
  have hYE : Integrable (fun p => exp (c * |Y p|)) (P.prod coins) :=
    hE.mono' ((hYi.abs.aemeasurable.const_mul c).exp.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]; exact hle p)
  obtain ⟨n1, n2⟩ := neg_exp_moment hc hc hC hYi hYm hYE
    ((integral_mono hYE hE hle).trans hEC) hl hla hlc
  set a : ℝ := -(l * (side τ / b ^ 2)) with ha
  have hfun : (fun p => exp (-(l * Y p))) =
      fun p => exp ((fun zq : ℤ × ℤ => a * zq.1) (F τ (readStep N M 0 p))) := by
    funext p; simp only [Y, ha]; congr 1; ring
  have hr1 : 1 - l * c / 2 ≤ exp (-(l * c / 2)) := by
    linarith [add_one_le_exp (-(l * c / 2))]
  rw [hfun] at n1 n2
  have ht := path_tail (g := fun zq : ℤ × ℤ => a * zq.1) hm (hFm τ) (hloc τ)
    (hr.mono fun p h => h τ) n1 (n2.trans hr1) j y (-(l * m / (2 * b ^ 2)))
  refine (measureReal_mono fun p hp => ?_).trans (ht.trans ?_)
  · have hp' : side τ * ((onSpace (F τ) s g N M j y p).1 - y) ≤ m / 2 := hp
    show -(l * m / (2 * b ^ 2)) ≤ (onSpace (F τ) s (fun zq => a * zq.1) N M j y p).2
    have e1 : (onSpace (F τ) s (fun zq => a * zq.1) N M j y p).2 =
        a * ((onSpace (F τ) s (fun zq => a * zq.1) N M j y p).1 - y) := path_displacement ..
    have e2 : (onSpace (F τ) s (fun zq => a * zq.1) N M j y p).1 =
        (onSpace (F τ) s g N M j y p).1 := path_fst ..
    rw [e1, e2, ha]
    have h1 := mul_le_mul_of_nonneg_left hp' (show 0 ≤ l / b ^ 2 by positivity)
    have h2 : l / b ^ 2 * (m / 2) = l * m / (2 * b ^ 2) := by field_simp
    have h3 : -(l * (side τ / b ^ 2)) * ((onSpace (F τ) s g N M j y p).1 - y) =
      -(l / b ^ 2 * (side τ * ((onSpace (F τ) s g N M j y p).1 - y))) := by ring
    rw [h3]
    linarith
  · rw [neg_neg, ← exp_natCast_mul, ← exp_add]
    apply exp_le_exp.mpr
    have h1 : l * m / (2 * b ^ 2) ≤ l * c / 4 * j := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hmj hl.le]
    linarith

/-- The accumulated shortfall exceeds (C+1)j with probability at most e^{-j}. -/
lemma shortfall_tail (hm : MarkedClocks α P N M) (hc : 0 < c) (hC : 0 < C) (hb : 0 < b)
    (hF : StepFacts P N M F s v b c C) (τ : Bool) (j : ℕ) (y : ℤ) :
    (P.prod coins).real
      {p | (C + 1) * j ≤ (onSpace (F τ) s (shortfall c b (s * v)) N M j y p).2} ≤
      exp (-(j:ℝ)) := by
  obtain ⟨hFm, hloc, hr, hf⟩ := hF
  obtain ⟨-, -, hE, hEC⟩ := hf τ
  have hle : ∀ p, exp (shortfall c b (s * v) (F τ (readStep N M 0 p))) ≤
      exp (c * (|((F τ (readStep N M 0 p)).1 : ℝ)| / b ^ 2 +
        max 0 ((s:ℝ) * v - (F τ (readStep N M 0 p)).2) / b)) := fun p => by
    unfold shortfall
    have : 0 ≤ |((F τ (readStep N M 0 p)).1 : ℝ)| / b ^ 2 := by positivity
    gcongr
    linarith
  have hmeas : Measurable (fun p : Ω × (ℕ → ℝ) =>
      exp (shortfall c b (s * v) (F τ (readStep N M 0 p)))) :=
    measurable_exp.comp ((measurable_of_countable (shortfall c b (s * v))).comp
      ((hFm τ).comp (cat_coin_preserving hm 0).measurable))
  have hi := hE.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun p => by
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]; exact hle p)
  refine (path_tail hm (hFm τ) (hloc τ) (hr.mono fun p h => h τ) hi
    ((integral_mono hi hE hle).trans hEC) j y ((C + 1) * j)).trans ?_
  have h1 : C ^ j ≤ exp (j * C) := by
    rw [exp_natCast_mul]
    exact pow_le_pow_left₀ hC.le (by linarith [add_one_le_exp C]) j
  calc exp (-((C + 1) * j)) * C ^ j ≤ exp (-((C + 1) * j)) * exp (j * C) := by gcongr
    _ = exp (-(j:ℝ)) := by rw [← exp_add]; congr 1; ring

/-- Success with j windows: the rightward path from 0 starts at or to the
right of the leftward path from m, and both lose at most (C+1)j. -/
def hit (F : Bool → Catalogue × ℝ → ℤ × ℤ) (s : Time) (v b c C : ℝ) (N : Ω → Counts)
    (M : Ω → Bits) (m j : ℕ) : Set (Ω × (ℕ → ℝ)) :=
  let g := shortfall c b (s * v)
  {p | (onSpace (F false) s g N M j m p).1 ≤ (onSpace (F true) s g N M j 0 p).1 ∧
    (onSpace (F true) s g N M j 0 p).2 ≤ (C + 1) * j ∧
    (onSpace (F false) s g N M j m p).2 ≤ (C + 1) * j}

lemma hit_meas (hm : MarkedClocks α P N M) (hF : ∀ τ, Measurable (F τ)) (m j : ℕ) :
    MeasurableSet (hit F s v b c C N M m j) := by
  have h1 := onSpace_meas (s := s) (g := shortfall c b (s * v)) hm (hF true) j 0
  have h2 := onSpace_meas (s := s) (g := shortfall c b (s * v)) hm (hF false) j m
  exact (measurableSet_le h2.fst h1.fst).inter
    ((measurableSet_le h1.snd measurable_const).inter (measurableSet_le h2.snd measurable_const))

/-- The rate depends only on the two constants of the choices. -/
lemma attempt (hc : 0 < c) (hC : 0 < C) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval}
      {F : Bool → Catalogue × ℝ → ℤ × ℤ} {s : Time} {v b : ℝ},
      MarkedClocks α P N M → 0 < b → StepFacts P N M F s v b c C →
      ∀ m j : ℕ, (m:ℝ) ≤ c / 2 * j * b ^ 2 →
        (P.prod coins).real (hit F s v b c C N M m j)ᶜ ≤ 4 * exp (-(κ * j)) := by
  set l := min (c / 2) (c * c ^ 2 / (52 * C)) with hl
  have hl0 : 0 < l := lt_min (by positivity) (by positivity)
  refine ⟨min (l * c / 4) 1, lt_min (by positivity) one_pos, ?_⟩
  intro Ω _ P _ N M α F s v b hm hb hF m j hmj
  set g := shortfall c b (s * v) with hg
  have hj : (0:ℝ) ≤ j := Nat.cast_nonneg j
  have d (τ : Bool) (y : ℤ) := (displacement_tail hm hc hC hb hF hl0 (min_le_left _ _)
    (min_le_right _ _) g τ j y hmj).trans
    (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left (l * c / 4) 1) hj)))
  have q (τ : Bool) (y : ℤ) := (shortfall_tail hm hc hC hb hF τ j y).trans
    (exp_le_exp.mpr (show -(j:ℝ) ≤ -(min (l * c / 4) 1 * j) by
      nlinarith [min_le_right (l * c / 4) 1]))
  have hsub : (hit F s v b c C N M m j)ᶜ ⊆
      (({p | side true * ((onSpace (F true) s g N M j 0 p).1 - (0:ℤ)) ≤ (m:ℝ) / 2} ∪
        {p | side false * ((onSpace (F false) s g N M j m p).1 - (m:ℤ)) ≤ (m:ℝ) / 2}) ∪
        {p | (C + 1) * j ≤ (onSpace (F true) s g N M j 0 p).2}) ∪
        {p | (C + 1) * j ≤ (onSpace (F false) s g N M j m p).2} := by
    intro p hp
    by_contra hn
    simp only [mem_union, not_or] at hn
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hn
    have h1' : (m:ℝ) / 2 < side true * ((onSpace (F true) s g N M j 0 p).1 - (0:ℤ)) :=
      lt_of_not_ge h1
    have h2' : (m:ℝ) / 2 < side false * ((onSpace (F false) s g N M j m p).1 - (m:ℤ)) :=
      lt_of_not_ge h2
    have h3' : (onSpace (F true) s g N M j 0 p).2 < (C + 1) * j := lt_of_not_ge h3
    have h4' : (onSpace (F false) s g N M j m p).2 < (C + 1) * j := lt_of_not_ge h4
    simp only [side, ite_true, Bool.false_eq_true, ite_false] at h1' h2'
    push_cast at h1' h2'
    refine hp ⟨?_, h3'.le, h4'.le⟩
    have : ((onSpace (F false) s g N M j m p).1 : ℝ) ≤ (onSpace (F true) s g N M j 0 p).1 := by
      linarith
    exact_mod_cast this
  have u1 := measureReal_union_le (μ := P.prod coins)
    (({p | side true * ((onSpace (F true) s g N M j 0 p).1 - (0:ℤ)) ≤ (m:ℝ) / 2} ∪
        {p | side false * ((onSpace (F false) s g N M j m p).1 - (m:ℤ)) ≤ (m:ℝ) / 2}) ∪
        {p | (C + 1) * j ≤ (onSpace (F true) s g N M j 0 p).2})
    {p | (C + 1) * j ≤ (onSpace (F false) s g N M j m p).2}
  have u2 := measureReal_union_le (μ := P.prod coins)
    ({p | side true * ((onSpace (F true) s g N M j 0 p).1 - (0:ℤ)) ≤ (m:ℝ) / 2} ∪
        {p | side false * ((onSpace (F false) s g N M j m p).1 - (m:ℤ)) ≤ (m:ℝ) / 2})
    {p | (C + 1) * j ≤ (onSpace (F true) s g N M j 0 p).2}
  have u3 := measureReal_union_le (μ := P.prod coins)
    {p | side true * ((onSpace (F true) s g N M j 0 p).1 - (0:ℤ)) ≤ (m:ℝ) / 2}
    {p | side false * ((onSpace (F false) s g N M j m p).1 - (m:ℤ)) ≤ (m:ℝ) / 2}
  have h0 := measureReal_mono (μ := P.prod coins) hsub
  linarith [d true 0, d false m, q true 0, q false m]

end TetrominoDeposition.Cell.TwoProfiles
