/-
Le Chen. Proof of L:mix-a35, second part: a route between two points,
with constants common to all fractions. The stages of `Stages` end at a sticky age h above the
lower end, and a direct walk on E, whose sticky rate is one, does the rest. The weight of the
direct walk is not priced here. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Joins.Stages
public import TetrominoDeposition.Ring.Join.Routes
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped ENNReal NNReal

namespace TetrominoDeposition.Mix.Joins

open Graphical Cell Ring.Join
open Ages (Diagram)

universe v

/-- The width left to the last stage is small against its length, from an age H on that is common
to all scales with these ratios. -/
lemma last_width {t₀ a b R D : ℝ} (ht : 1 ≤ t₀) (ha : 0 < a) (hab : a < b) (hb : b < 1/2)
    (hR : 1 ≤ R) (hD : 0 ≤ D) : ∃ H : ℝ, t₀ ≤ H ∧ ∀ B : ℝ → ℝ, Ratios B t₀ a b R →
      B t₀ ≤ √t₀ → ∀ h, H ≤ h → D * B h ^ 2 ≤ h / 2 := by
  have h0 : 0 < t₀ := by linarith
  have hs : 0 < √t₀ := Real.sqrt_pos.2 h0
  let E : ℝ → ℝ := fun h => R * √t₀ * (h / t₀) ^ b
  have pos (t : ℝ) (h : t₀ ≤ t) : 0 < E t := by
    have : 0 < t / t₀ := div_pos (by linarith) h0
    have := Real.rpow_pos_of_pos this b
    positivity
  have rat (s t : ℝ) (h : t₀ ≤ s) (k : s ≤ t) : E t / E s = (t / s) ^ b := by
    have h1 : 0 < s := by linarith
    have h2 : 0 < t := by linarith
    have h3 := (Real.rpow_pos_of_pos (div_pos h1 h0) b).ne'
    have e : t / t₀ = t / s * (s / t₀) := by field_simp
    simp only [E]
    rw [e, Real.mul_rpow (by positivity) (by positivity)]
    field_simp
  have hE : Ratios E t₀ a b 1 := by
    refine ⟨ht, ha, hab, hb, le_rfl, pos, fun s h t _ k => ?_, fun s t h k => ?_⟩
    · simp only [E]
      have h1 : 0 ≤ s / t₀ := div_nonneg (h0.le.trans h) h0.le
      have h2 := Real.rpow_le_rpow h1 (div_le_div_of_nonneg_right k h0.le)
        (by linarith : 0 ≤ b)
      exact mul_le_mul_of_nonneg_left h2 (by positivity)
    · have h1 : 0 < s := by linarith
      have h2 : 1 ≤ t / s := (one_le_div h1).2 k
      rw [rat s t h k, div_one, one_mul, Real.sqrt_eq_rpow]
      exact ⟨Real.rpow_le_rpow_of_exponent_le h2 hab.le, le_rfl,
        Real.rpow_le_rpow_of_exponent_le h2 hb.le⟩
  obtain ⟨H, h1, h2⟩ := last_scale hE one_pos hD
  refine ⟨H, h1, fun B hB h3 h h4 => ?_⟩
  have h5 := h1.trans h4
  have h6 := (hB.2.2.2.2.2.2.2 t₀ h le_rfl h5).2.1
  rw [div_le_iff₀ (hB.2.2.2.2.2.1 t₀ le_rfl)] at h6
  have h7 : B h ≤ E h := h6.trans (by
    simp only [E]
    have : 0 ≤ (h / t₀) ^ b := Real.rpow_nonneg (div_nonneg (by linarith) h0.le) _
    calc R * (h / t₀) ^ b * B t₀ ≤ R * (h / t₀) ^ b * √t₀ := by gcongr
      _ = _ := by ring)
  have h8 := (hB.2.2.2.2.2.1 h h5).le
  calc D * B h ^ 2 ≤ D * E h ^ 2 := by gcongr
    _ ≤ 1 * h / 2 := h2 h h4
    _ = h / 2 := by ring

section OneDiagram

variable {S : Type v} [MeasurableSpace S] (X : Diagram S)

lemma len_coe {s : ℝ} (hs : 0 ≤ s) : ((len X s : Time) : ℝ) = s / X.α :=
  Real.coe_toNNReal _ (div_nonneg hs X.pos.le)

/-- The clocks and all their shifts are good, almost surely. -/
lemma good_ae : ∀ᵐ ω ∂X.law, good (X.N ω) ∧ ∀ p, good (shift p (X.N ω)) := by
  filter_upwards [search_event X.clocks.1,
    ae_all_iff.mpr fun p => (depth_and_good (shifted_inputs X.clocks p).1).2] with ω h1 h2
  exact ⟨h1.1, h2⟩

/-- The first K steps of the staged walk are one route of the clocks, whose weight is at least the
sum of the levels less the cost of the walk. -/
lemma stages_route {c C t₀ : ℝ} {B : ℝ → ℝ} {F : ℝ → Bool → Catalogue × ℝ → ℤ × ℤ}
    (hA : ∀ s, t₀ ≤ s → IsScale X s (B s)) (hF : Rules.{v} X.α c C t₀ B F) {U : ℕ → S → ℝ}
    (hUm : ∀ j, Measurable (U j)) (hUl : ∀ j, HasLaw (U j) unif X.law)
    (hXU : IndepFun (fun ω => (X.N ω, X.B ω)) (fun ω j => U j ω) X.law) {C₁ k₁ u t : ℝ}
    (hm : ∀ j, 1 ≤ stageCount C₁ k₁ u j) {top : Time} (y : ℝ) (x : ℤ) {J : ℕ}
    (hJ : ∀ j < J, t₀ ≤ stepLen t C₁ k₁ u j)
    (hfit : ∑ i ∈ Finset.range (cumul (stageCount C₁ k₁ u) J),
      len X (stepLen t C₁ k₁ u (stageOf hm i)) ≤ top) :
    let K := cumul (stageCount C₁ k₁ u) J
    let ls := fun k => len X (stepLen t C₁ k₁ u (stageOf hm k))
    ∀ᵐ ω ∂X.law, ∃ cs r, Route (X.N ω) (marks (X.B ω)) (stepEnd top ls K) x
        (Ioc (stepEnd top ls K) top) cs
        (staged X F hm t top y x K (record X.N X.B ω, fun i => U i ω)).1 r ∧
      (∑ i ∈ Finset.range K, level X (stepLen t C₁ k₁ u (stageOf hm i))) -
        (staged X F hm t top y x K (record X.N X.B ω, fun i => U i ω)).2 ≤ r := by
  intro K ls
  have steps : ∀ᵐ ω ∂X.law, ∀ k < K, ∀ p,
      (resumeAt (cut top ls k) (shiftCat p (record X.N X.B ω)), U k ω) ∈
        routeSet (F (stepLen t C₁ k₁ u (stageOf hm k))) (ls k) := by
    refine ae_all_iff.mpr fun k => ?_
    by_cases hk : k < K
    · have h := hJ _ (stageOf_lt hm hk)
      filter_upwards [ae_all_iff.mpr fun p => step_route_ae (hF.step _ h) rfl (hA _ h) (hUm k)
        (hUl k) (hXU.comp measurable_id (measurable_pi_apply k)) p (cut top ls k)] with ω hω _ p
      exact hω p
    · exact Eventually.of_forall fun ω h => (hk h).elim
  filter_upwards [good_ae X, steps] with ω h1 h2
  exact glue_walk h1.1 h1.2 K hfit h2

/-- The last stage: from a site within h/2 of y at the sticky age h above a, the clocks have a
route to y at a, except with a probability that is exponentially small in h. -/
lemma last_direct (a : Time) {h : ℝ} (hh : 0 < h) (Z : S → ℤ) (y : ℤ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hρh : ρ ≤ h / 2) :
    X.law {ω | |(Z ω : ℝ) - y| ≤ ρ ∧ ¬ ∃ cs r, Route (X.N ω) (marks (X.B ω)) a (Z ω)
        (Ioc a (a + len X h)) cs y r ∧ 0 ≤ r} ≤
      ENNReal.ofReal (2 * ρ + 1) * ENNReal.ofReal (exp (-(h / 8))) := by
  have hl : 0 < len X h := Real.toNNReal_pos.2 (div_pos hh X.pos)
  have e : ((fraction X.α * len X h : ℝ≥0) : ℝ) = h := by
    rw [NNReal.coe_mul, len_coe X hh.le]
    exact mul_div_cancel₀ _ X.pos.ne'
  refine sites_union X.law Z (fun z => {ω | ¬ ∃ cs r, Route (X.N ω)
    (marks (X.B ω)) a z (Ioc a (a + len X h)) cs y r ∧ 0 ≤ r}) y hρ _ fun z hz => ?_
  have k := last_fail X.clocks a hl z y (by rw [e, abs_sub_comm]; linarith)
  rwa [e] at k

end OneDiagram

/-- L:mix-a35, the route of one pair. From the output x at the sticky age t above s to the input y
at s there are, except with probability Cst exp(-u), a route over the stages, whose cost is at most
K₂ B(t) u^k₁ in the unit 1 / d, and a route of weight at least 0 over the last stage,
from a site within h/2 of y. The length h
of the last stage lies between u ts and 2 m_J ts. All constants come before the fraction. -/
theorem pair_path {a b R c C D t₀ : ℝ} (ht₀ : 1 ≤ t₀) (ha : 0 < a) (hab : a < b) (hb2 : b < 1/2)
    (hR1 : 1 ≤ R) (hc : 0 < c) (hC : 1 ≤ C) (hD : 1 ≤ D) :
    ∃ C₁ K₂ Cst ts : ℝ, 1 ≤ C₁ ∧ 0 ≤ K₂ ∧ 0 ≤ Cst ∧ 16 ≤ ts ∧ t₀ ≤ ts ∧
      ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (B : ℝ → ℝ)
        (F : ℝ → Bool → Catalogue × ℝ → ℤ × ℤ) (U : ℕ → S → ℝ),
        Ratios B t₀ a b R → B t₀ ≤ √t₀ → (∀ s, t₀ ≤ s → IsScale X s (B s)) →
        Rules.{v} X.α c C t₀ B F → (∀ j, Measurable (U j)) → (∀ j, HasLaw (U j) unif X.law) →
        iIndepFun U X.law →
        IndepFun (fun ω => (X.N ω, X.B ω)) (fun ω j => U j ω) X.law →
        ∀ (u t : ℝ) (s : Time) (x y : ℤ), 1 ≤ u → u * ts ≤ t → |(y : ℝ) - x| ≤ D * B t ^ 2 →
          ∃ J : ℕ, u * ts ≤ stageLen t J ∧
            stageLen t J < 2 * stageCount C₁ (2 * a)⁻¹ u J * ts ∧
            X.law {ω | ¬ ∃ (z : ℤ) (cs₁ cs₂ : List ℤ) (r₁ r₂ : ℤ),
                Route (X.N ω) (marks (X.B ω)) (s + len X (stageLen t J)) x
                  (Ioc (s + len X (stageLen t J)) (s + len X t)) cs₁ z r₁ ∧
                Route (X.N ω) (marks (X.B ω)) s z (Ioc s (s + len X (stageLen t J))) cs₂ y r₂ ∧
                level X (t - stageLen t J) - K₂ * B t * u ^ (2 * a)⁻¹ / X.d ≤ r₁ ∧ 0 ≤ r₂ ∧
                |(z : ℝ) - y| ≤ stageLen t J / 2} ≤
              ENNReal.ofReal (Cst * exp (-u)) := by
  obtain ⟨C₁, K₂, Cst, hC₁, hK₂, hCst, near⟩ := stages_near.{v} ha hab hb2 hR1 hc hC hD
  obtain ⟨H, hH0, hH⟩ := last_width ht₀ ha hab hb2 hR1 (by linarith : 0 ≤ D)
  have hk₁ : 1 ≤ (2 * a)⁻¹ := (one_le_inv₀ (by linarith)).mpr (by linarith)
  have hk0 : (0 : ℝ) ≤ (2 * a)⁻¹ := by linarith
  refine ⟨C₁, K₂, Cst + 16, max H 16, hC₁, hK₂, by linarith, le_max_right _ _,
    hH0.trans (le_max_left _ _), ?_⟩
  set ts := max H 16
  have hts16 : 16 ≤ ts := le_max_right _ _
  have hts0 : t₀ ≤ ts := hH0.trans (le_max_left _ _)
  intro S _ X B F U hR hB0 hA hF hUm hUl hUi hXU u t s x y hu ht hxy
  have hm : ∀ j, 1 ≤ stageCount C₁ (2 * a)⁻¹ u j := stageCount_pos hC₁ hk0 hu
  have htsu : ts ≤ u * ts := le_mul_of_one_le_left (by linarith) hu
  have htt : 0 ≤ t := by linarith
  obtain ⟨J, hJ1, -, hJ3⟩ := last_stage hC₁ hk0 hu htt (by linarith : 0 < ts)
  have hlen := stage_len_low hC₁ hk₁ hu (by linarith : 0 ≤ ts) ht hJ1
  refine ⟨J, hlen, hJ3, ?_⟩
  set h := stageLen t J with hhdef
  have hh0 : 0 < h := by linarith
  have hJ : ∀ j < J, t₀ ≤ stepLen t C₁ (2 * a)⁻¹ u j := fun j hj => hts0.trans (hJ1 j hj)
  have hstep : ∀ j, 0 ≤ stepLen t C₁ (2 * a)⁻¹ u j := fun j => by
    unfold stepLen stageLen; positivity
  have hα : (0:ℝ) < X.α := X.pos
  have hd := X.d_pos
  set K := cumul (stageCount C₁ (2 * a)⁻¹ u) J
  set ls : ℕ → Time := fun k => len X (stepLen t C₁ (2 * a)⁻¹ u (stageOf hm k))
  have total : ∑ i ∈ Finset.range K, stepLen t C₁ (2 * a)⁻¹ u (stageOf hm i) = t - h := by
    rw [sum_stages hm (fun j => stepLen t C₁ (2 * a)⁻¹ u j) J, hhdef, ← stages_used t J]
    exact Finset.sum_congr rfl fun j _ => stage_fill hC₁ hk0 hu t j
  have hsum : ∑ i ∈ Finset.range K, ((ls i : Time) : ℝ) = (t - h) / X.α := by
    rw [← total, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => len_coe X (hstep _)
  have hht : h ≤ t := by
    have : 0 ≤ ∑ i ∈ Finset.range K, stepLen t C₁ (2 * a)⁻¹ u (stageOf hm i) :=
      Finset.sum_nonneg fun i _ => hstep _
    linarith
  have htop : ((s + len X t : Time) : ℝ) = s + t / X.α := by rw [NNReal.coe_add, len_coe X htt]
  have hfit : ∑ i ∈ Finset.range K, ls i ≤ s + len X t := by
    rw [← NNReal.coe_le_coe, NNReal.coe_sum, hsum, htop]
    have := div_le_div_of_nonneg_right (show t - h ≤ t by linarith) hα.le
    linarith [s.coe_nonneg]
  have hend : stepEnd (s + len X t) ls K = s + len X h := by
    rw [← NNReal.coe_inj, stepEnd, NNReal.coe_sub hfit, NNReal.coe_sum, hsum, htop,
      NNReal.coe_add, len_coe X hh0.le]
    ring
  have hlev : ∑ i ∈ Finset.range K, level X (stepLen t C₁ (2 * a)⁻¹ u (stageOf hm i)) =
      level X (t - h) := by
    simp only [level]
    rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, total]
  have hρ := hH B hR hB0 h ((le_max_left _ _).trans (htsu.trans hlen))
  have hρ0 : 0 ≤ D * B h ^ 2 := by positivity
  set Z : S → ℤ := fun ω => (staged X F hm t (s + len X t) y x K
    (record X.N X.B ω, fun i => U i ω)).1
  have one := near S X t₀ B F U hR hA hF hUm hUl hUi hXU u t (s + len X t) J x y hm hu
    (hts0.trans (htsu.trans ht)) (by rw [htop]; linarith [s.coe_nonneg]) hJ hxy
  have two := last_direct X s hh0 Z y hρ0 hρ
  have rt := stages_route X hA hF hUm hUl hXU hm (y : ℝ) x hJ hfit
  refine (measure_mono_ae ?_).trans ((measure_union_le _ _).trans (add_le_add one two)) |>.trans ?_
  · filter_upwards [rt] with ω hω hbad
    by_contra hgood
    apply hbad
    simp only [mem_union, not_or] at hgood
    obtain ⟨g1, g2⟩ := hgood
    have g1' := not_not.1 g1
    obtain ⟨cs₂, r₂, q1, q2⟩ : ∃ cs r, Route (X.N ω) (marks (X.B ω)) s (Z ω)
        (Ioc s (s + len X h)) cs y r ∧ 0 ≤ r := by
      by_contra q
      exact g2 ⟨by rw [abs_sub_comm]; exact g1'.1, q⟩
    obtain ⟨cs₁, r₁, p1, p2⟩ := hω
    rw [hend] at p1
    rw [hlev] at p2
    exact ⟨Z ω, cs₁, cs₂, r₁, r₂, p1, q1, (sub_le_sub_left g1'.2 _).trans p2, q2,
      (abs_sub_comm _ _).trans_le (g1'.1.trans hρ)⟩
  · rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e1 : (2 * (D * B h ^ 2) + 1) * exp (-(h / 8)) ≤ 16 * exp (-u) :=
      calc _ ≤ (h + 1) * exp (-(h / 8)) :=
            mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le
        _ ≤ 16 * exp (-(h / 16)) := exp_absorb h
        _ ≤ 16 * exp (-u) := by
            gcongr
            nlinarith
    linarith

end TetrominoDeposition.Mix.Joins
