/-
Le Chen. The choices of `UniformDirections`, read on the clocks with
coins, are steps of the search with two scales. The weight of a step is that of the best path
from its start. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.ComparisonTarget
public import TetrominoDeposition.Mix.ComparisonScale
public import TetrominoDeposition.Mix.ComparisonSearch
public import TetrominoDeposition.Cell.DirectionSelect
public import TetrominoDeposition.Ages.BandCurvature

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Real

namespace TetrominoDeposition.Mix.Comparison

open Graphical Cell Endgame Cell.TwoProfiles
open Ages (Diagram)

universe v

/-! ### The weight of the best path from a site -/

/-- The best weights of the paths from x to 0 over (0,s]. -/
def best (s : Time) (x : ℤ) (r : Catalogue) (q : ℤ) : Prop :=
  routeOK s (x, q) (atCut s r) ∧ ∀ q', routeOK s (x, q') (atCut s r) → q' ≤ q

def weight (s : Time) (x : ℤ) (r : Catalogue) : ℤ := Graphical.pick (best s x r) id 0

lemma weight_meas (s : Time) (x : ℤ) : Measurable (weight s x) := by
  have h (q : ℤ) : MeasurableSet {r | routeOK s (x, q) (atCut s r)} :=
    (atCut_meas s) (probe_meas _ _ _ _)
  exact measurable_pick (p := best s x) (f := fun _ => id) (a := fun _ => 0)
    (fun q => (h q).inter (test_forall fun q' => test_imp (h q') (test_const (q' ≤ q))))
    (fun _ => measurable_const) measurable_const

lemma weight_local {s : Time} {r r' : Catalogue} (h : atCut s r = atCut s r') (x : ℤ) :
    weight s x r = weight s x r' := by
  have e : best s x r = best s x r' := by
    funext q
    simp only [best, h]
  rw [weight, weight, e]

lemma weight_eq {s : Time} {x k : ℤ} {n : Counts} {b : Marks} (hn : good n)
    (h : passage n b 0 s x 0 = k) : weight s x (n, b) = k ∧ k ∈ weightsAt n b 0 s x 0 := by
  obtain ⟨a, ha, hw⟩ := optimal_weight hn (zero_le (a := s)) (h ▸ WithBot.coe_ne_bot)
  obtain rfl : a = k := WithBot.coe_injective (ha.symm.trans h)
  have ok (q : ℤ) : routeOK s (x, q) (atCut s (n, b)) ↔ q ≤ a := by
    rw [routeOK_local (x, q) (atCut_atCut s (n, b))]
    refine (probe_iff (w := Cell.TwoProfiles.window s) hn).trans ⟨fun ⟨c, hc, hq⟩ => hq.trans ?_, fun hq =>
      ⟨a, hw, hq⟩⟩
    exact ((passage_coe hn (zero_le (a := s))).mp h).2 hc
  refine ⟨Graphical.pick_eq _ _ ⟨⟨(ok a).2 le_rfl, fun q hq => (ok q).1 hq⟩, fun q hq =>
    le_antisymm ((ok q).1 hq.1) (hq.2 a ((ok a).2 le_rfl))⟩, hw⟩

attribute [local irreducible] weight

/-- A choice of a start with the weight of its best path. -/
def step (F : Bool → Catalogue × ℝ → ℤ) (s : Time) (τ : Bool) (q : Catalogue × ℝ) : ℤ × ℤ :=
  (F τ q, weight s (F τ q) q.1)

lemma step_meas {F : Bool → Catalogue × ℝ → ℤ} (hF : ∀ τ, Measurable (F τ)) (s : Time) (τ : Bool) :
    Measurable (step F s τ) := by
  have h : Measurable (Function.uncurry (weight s)) :=
    measurable_from_prod_countable_right (weight_meas s)
  have h' : Measurable fun q : Catalogue × ℝ => weight s (F τ q) q.1 :=
    h.comp ((hF τ).prodMk measurable_fst)
  exact (hF τ).prodMk h'

/-! ### The diagram with coins -/

variable {S : Type v} [MeasurableSpace S]

/-- The same clocks with a sequence of independent coins. -/
def withCoins (X : Diagram S) : Diagram (S × (ℕ → ℝ)) :=
  ⟨X.α, X.pos, X.law.prod coins, inferInstance, X.N ∘ Prod.fst, X.B ∘ Prod.fst,
    extend_clocks X.clocks⟩

lemma coins_scale {X : Diagram S} {s A : ℝ} (h : IsScale X s A) : IsScale (withCoins X) s A := by
  rw [IsScale, Diagram.speed_same (withCoins X) X rfl]
  exact h

/-- The speed at slope zero in physical units. -/
def rate (X : Diagram S) : ℝ := (X.speed 0 + X.drift) * X.α / X.d

lemma physical_coe (X : Diagram S) {s : ℝ} (hs : 0 ≤ s) : ((X.physical s : Time) : ℝ) = s / X.α :=
  Real.coe_toNNReal _ (div_nonneg hs X.pos.le)

lemma physical_rate (X : Diagram S) {s : ℝ} (hs : 0 ≤ s) :
    X.d * ((X.physical s : ℝ) * rate X) = s * X.speed 0 + X.drift * s := by
  have := X.pos.ne'
  have := X.d_pos.ne'
  rw [physical_coe X hs, rate]
  field_simp

lemma slab_zero (X : Diagram S) (s : ℝ) : X.slab 0 s = initialWindow (X.physical s) := by
  apply Subtype.ext
  simp [Diagram.slab, moveWindow, initialWindow, Diagram.physical]

/-- **The steps.** The constant v₁ of the displacement and the rate are joined to one. -/
theorem wide_facts {c C v₁ s A : ℝ} (hs : 0 ≤ s) (X : Diagram S)
    (hA : IsScale X s A) {F : Bool → Catalogue × ℝ → ℤ} (hF : ∀ τ, Measurable (F τ))
    (hloc : ∀ τ x x' θ, atCut (X.physical s) x = atCut (X.physical s) x' → F τ (x, θ) = F τ (x', θ))
    (h : ∀ τ : Bool,
      let Y := withCoins X
      let Z := fun ω => F τ ((Y.N ω, marks (Y.B ω)), ω.2 0)
      ∃ Q : S × (ℕ → ℝ) → ℝ, (∀ᵐ ω ∂Y.law, Y.HasScore 0 s 0 (Z ω) 0 ω (Q ω)) ∧
        Integrable (fun ω => (Z ω : ℝ)) Y.law ∧
        v₁ * A ^ 2 ≤ (if τ then 1 else -1) * ∫ ω, (Z ω : ℝ) ∂Y.law ∧
        let E := fun ω => exp (c * (|(Z ω : ℝ)| / A ^ 2 + max 0 (s * Y.speed 0 - Q ω) / A))
        Integrable E Y.law ∧ ∫ ω, E ω ∂Y.law ≤ C) :
    WideFacts X.law X.N X.B (step F (X.physical s)) (X.physical s) (rate X) (A ^ 2) (A / X.d)
      (min c v₁) C := by
  have hA0 := hA.pos
  have hd := X.d_pos
  have hg : ∀ᵐ p ∂X.law.prod coins, good (X.N p.1) :=
    Measure.quasiMeasurePreserving_fst.ae (depth_and_good X.clocks.1).2
  have key (τ : Bool) {Q : S × (ℕ → ℝ) → ℝ} (hQ : ∀ᵐ ω ∂(withCoins X).law,
      (withCoins X).HasScore 0 s 0 (F τ (((withCoins X).N ω, marks ((withCoins X).B ω)), ω.2 0)) 0
        ω (Q ω)) : ∀ᵐ p ∂X.law.prod coins,
      (step F (X.physical s) τ (readStep X.N X.B 0 p)).2 ∈ weightsAt (X.N p.1) (marks (X.B p.1)) 0
        (X.physical s) (step F (X.physical s) τ (readStep X.N X.B 0 p)).1 0 ∧
      max 0 ((X.physical s : ℝ) * rate X - (step F (X.physical s) τ (readStep X.N X.B 0 p)).2) /
        (A / X.d) = max 0 (s * (withCoins X).speed 0 - Q p) / A := by
    filter_upwards [hQ, hg] with p hp hn
    obtain ⟨k, hk, hq⟩ := hp
    rw [slab_zero] at hk
    obtain ⟨w1, w2⟩ := weight_eq (s := X.physical s) hn hk
    have e : (step F (X.physical s) τ (readStep X.N X.B 0 p)).2 = k := w1
    rw [e]
    refine ⟨w2, ?_⟩
    have h1 : s * (withCoins X).speed 0 - Q p = X.d * ((X.physical s : ℝ) * rate X - k) := by
      rw [mul_sub, physical_rate X hs, hq, Diagram.speed_same (withCoins X) X rfl]
      change _ - (X.d * k - X.drift * s + _) = _
      ring
    rw [h1, ← mul_zero X.d, ← mul_max_of_nonneg _ _ hd.le, mul_zero]
    field_simp
  refine ⟨step_meas hF _, fun τ x x' θ he => ?_, ?_, fun τ => ?_⟩
  · simp only [step, hloc τ x x' θ he, weight_local he]
  · obtain ⟨Q, hQ, -⟩ := h true
    obtain ⟨Q', hQ', -⟩ := h false
    filter_upwards [key true hQ, key false hQ'] with p h1 h2 τ
    cases τ
    · exact h2.1
    · exact h1.1
  · obtain ⟨Q, hQ, hZ, hm, hE, hC⟩ := h τ
    have hle : ∀ᵐ p ∂X.law.prod coins, exp (min c v₁ *
        (|((step F (X.physical s) τ (readStep X.N X.B 0 p)).1 : ℝ)| / A ^ 2 +
          max 0 ((X.physical s : ℝ) * rate X - (step F (X.physical s) τ (readStep X.N X.B 0 p)).2) /
            (A / X.d))) ≤ exp (c * (|(F τ (((withCoins X).N p, marks ((withCoins X).B p)), p.2 0) :
          ℝ)| / A ^ 2 + max 0 (s * (withCoins X).speed 0 - Q p) / A)) := by
      filter_upwards [key τ hQ] with p hp
      rw [hp.2]
      refine exp_le_exp.2 (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
    have hstep := (step_meas hF (X.physical s) τ).comp (cat_coin_preserving X.clocks 0).measurable
    have hi := hE.mono' (f := fun p => exp (min c v₁ *
        (|((step F (X.physical s) τ (readStep X.N X.B 0 p)).1 : ℝ)| / A ^ 2 +
          max 0 ((X.physical s : ℝ) * rate X - (step F (X.physical s) τ (readStep X.N X.B 0 p)).2) /
            (A / X.d))))
      ((measurable_of_countable fun z : ℤ × ℤ => exp (min c v₁ * (|(z.1 : ℝ)| / A ^ 2 +
        max 0 ((X.physical s : ℝ) * rate X - z.2) / (A / X.d)))).comp hstep).aestronglyMeasurable
      (hle.mono fun p hp => by rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]; exact hp)
    refine ⟨hZ, (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg A)).trans hm, hi,
      (integral_mono_ae hi hE hle).trans hC⟩

end TetrominoDeposition.Mix.Comparison
