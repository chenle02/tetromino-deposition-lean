/-
Le Chen. One step of the steered path. The start chosen by E:mix-11 is
paired with the reward of its best path, as a measurable function of the record of the
interval, in the physical units of the clocks. The constants are common to all fractions.
Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.JoinsTarget
public import TetrominoDeposition.Ring.Join.Routes
public import TetrominoDeposition.Exchange.PriceTable.PassageMeas
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter

namespace TetrominoDeposition.Mix.Joins

open Graphical Cell Ring.Join
open Ages (Diagram)

universe v

/-- The value of the best path from x to 0 over (0,l], read measurably from the record of (0,l]. -/
theorem reward_reader (l : Time) : ∃ R : ℤ → Catalogue → ℤ, (∀ x, Measurable (R x)) ∧
    (∀ x z z', atCut l z = atCut l z' → R x z = R x z') ∧
    ∀ n b, good n → ∀ x q : ℤ, passage n b 0 l x 0 = q → R x (n, b) = q := by
  obtain ⟨U, hC, hU⟩ := passageComposition
  obtain ⟨read, hr, he⟩ := hC 0 l 0
  set V : ℤ → ℕ → Catalogue → ℝ := fun x k z =>
    read (atCut l z, fun j : ℤ => if j = x then (0:ℝ) else -(k:ℝ)) with hV
  have mV (x : ℤ) (k : ℕ) : Measurable (V x k) :=
    hr.comp ((atCut_meas l).prodMk measurable_const)
  refine ⟨fun x z => ⌊liminf (fun k => V x k z) atTop⌋,
    fun x => (Measurable.liminf (mV x)).floor, fun x z z' h => ?_,
    fun n b hn x q hq => ?_⟩
  · simp only [hV, h]
  · obtain ⟨hfin, -, -, hmax, -⟩ := (hU n hn b).2 0 l zero_le 0
    obtain ⟨K, hK⟩ := Exchange.PriceTable.U_ev_of_passage hn zero_le hmax hfin hq
    have ht : Tendsto (fun k => V x k (n, b)) atTop (nhds (q:ℝ)) :=
      tendsto_const_nhds.congr' ((eventually_ge_atTop K).mono fun k hk => by
        rw [← hK k hk, he]; rfl)
    change ⌊liminf (fun k => V x k (n, b)) atTop⌋ = q
    rw [ht.liminf_eq, Int.floor_intCast]

/-- One step of the path over the sticky age s, in physical units. The rule F gives the start and
the reward of its best path to 0, from the record of (0,s] and a coin. The displacement is
measured by A² and the loss by A/d. -/
structure StepRule (α : unitInterval) (c C s A : ℝ) (F : Bool → Catalogue × ℝ → ℤ × ℤ) :
    Prop where
  meas : ∀ τ, Measurable (F τ)
  cut : ∀ τ x x' θ, atCut (s / (α:ℝ)).toNNReal x = atCut (s / (α:ℝ)).toNNReal x' →
    F τ (x, θ) = F τ (x', θ)
  reads : ∀ τ n b θ, good n → ∀ q : ℤ,
    passage n b 0 (s / (α:ℝ)).toNNReal (F τ ((n, b), θ)).1 0 = q → (F τ ((n, b), θ)).2 = q
  law : ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (U : S → ℝ), X.α = α →
    IsScale X s A → HasLaw U (volume.restrict (Icc (0:ℝ) 1)) X.law →
    IndepFun (fun ω => (X.N ω, X.B ω)) U X.law →
      let D := fun τ ω => F τ (record X.N X.B ω, U ω)
      (∀ᵐ ω ∂X.law, ∀ τ, passage (X.N ω) (marks (X.B ω)) 0 (X.physical s) (D τ ω).1 0 =
        ((D τ ω).2 : WithBot ℤ)) ∧
      ∀ τ, Integrable (fun ω => ((D τ ω).1 : ℝ)) X.law ∧
        c * A ^ 2 ≤ (if τ then 1 else -1) * ∫ ω, ((D τ ω).1 : ℝ) ∂X.law ∧
        let E := fun ω => Real.exp (c * (|((D τ ω).1 : ℝ)| / A ^ 2 +
          max 0 ((s * X.speed 0 + X.drift * s) / X.d - (D τ ω).2) / (A / X.d)))
        Integrable E X.law ∧ ∫ ω, E ω ∂X.law ≤ C

/-- E:mix-11 in the form used by the walk. -/
theorem step_rule (h : UniformDirections.{v}) :
    ∃ c C s₀ : ℝ, 0 < c ∧ 1 ≤ C ∧ 1 ≤ s₀ ∧ ∀ α : unitInterval, 0 < (α:ℝ) → ∀ s A : ℝ, s₀ ≤ s →
      ∃ F : Bool → Catalogue × ℝ → ℤ × ℤ, StepRule.{v} α c C s A F := by
  obtain ⟨v₁, c, C, s₀, hv, hc, hC, hs₀, h⟩ := h
  refine ⟨min v₁ c, max C 1, s₀, lt_min hv hc, le_max_right _ _, hs₀, fun α hα s A hs => ?_⟩
  obtain ⟨G, hG, hcut, hlaw⟩ := h α hα s A hs
  obtain ⟨R, hR, hRc, hRv⟩ := reward_reader (s / (α:ℝ)).toNNReal
  have hs0 : 0 ≤ s := by linarith
  have hF : ∀ τ, Measurable fun p : Catalogue × ℝ => (G τ p, R (G τ p) p.1) := fun τ => by
    have m : Measurable fun q : (Catalogue × ℝ) × ℤ => R q.2 q.1.1 :=
      measurable_from_prod_countable_left fun x => (hR x).comp measurable_fst
    exact (hG τ).prodMk (m.comp (measurable_id.prodMk (hG τ)))
  refine ⟨fun τ p => (G τ p, R (G τ p) p.1), hF, fun τ x x' θ hx => ?_,
    fun τ n b θ hn q hq => hRv n b hn _ q hq, ?_⟩
  · simp only [hcut τ x x' θ hx, hRc _ x x' hx]
  intro S _ X U hX hA hU hI D
  subst hX
  have hd := X.d_pos
  have pass (τ : Bool) : ∀ᵐ ω ∂X.law, passage (X.N ω) (marks (X.B ω)) 0 (X.physical s)
      (D τ ω).1 0 = ((D τ ω).2 : WithBot ℤ) := by
    obtain ⟨Q, hQ, -⟩ := hlaw S X U rfl hA hU hI τ
    filter_upwards [hQ, search_event X.clocks.1] with ω ⟨k, hk, _⟩ hn
    rw [X.slab_start, X.slab_finish le_rfl hs0, zero_add,
      show X.physical 0 = 0 by simp [Diagram.physical]] at hk
    exact hk.trans (congrArg _ (hRv _ _ hn.1 _ k hk).symm)
  refine ⟨ae_all_iff.2 pass, fun τ => ?_⟩
  obtain ⟨Q, hQ, hi, hm, hE, hb⟩ := hlaw S X U rfl hA hU hI τ
  have hUm := hU.aemeasurable
  have hD : AEMeasurable (D τ) X.law := (hF τ).comp_aemeasurable
    ((record_meas X.clocks).aemeasurable.prodMk hUm)
  refine ⟨hi, (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg A)).trans hm, ?_⟩
  intro E
  have hle : ∀ᵐ ω ∂X.law, E ω ≤ Real.exp (c * (|((D τ ω).1 : ℝ)| / A ^ 2 +
      max 0 (s * X.speed 0 - Q ω) / A)) := by
    filter_upwards [hQ, pass τ] with ω ⟨k, hk, hq⟩ hp
    rw [X.slab_start, X.slab_finish le_rfl hs0, zero_add,
      show X.physical 0 = 0 by simp [Diagram.physical]] at hk
    have e : (D τ ω).2 = k := WithBot.coe_injective (hp.symm.trans hk)
    have e2 : max 0 (s * X.speed 0 - Q ω) / A =
        max 0 ((s * X.speed 0 + X.drift * s) / X.d - (D τ ω).2) / (A / X.d) := by
      have : s * X.speed 0 - Q ω =
          X.d * ((s * X.speed 0 + X.drift * s) / X.d - (D τ ω).2) := by
        rw [hq, e]; field_simp; ring
      rw [this, ← mul_zero X.d, ← mul_max_of_nonneg _ _ hd.le, mul_zero]
      field_simp
    rw [e2]
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (min_le_right _ _) ?_)
    have : 0 < A := zero_lt_one.trans_le hA.1
    positivity
  have hEm : AEStronglyMeasurable E X.law :=
    ((measurable_of_countable fun o : ℤ × ℤ => Real.exp (min v₁ c * (|(o.1 : ℝ)| / A ^ 2 +
      max 0 ((s * X.speed 0 + X.drift * s) / X.d - o.2) / (A / X.d)))).comp_aemeasurable
        hD).aestronglyMeasurable
  have hEi : Integrable E X.law := hE.mono' hEm (hle.mono fun ω h => by
    rwa [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)])
  exact ⟨hEi, ((integral_mono_ae hEi hE hle).trans hb).trans (le_max_left _ _)⟩

/-- The paths over (a,a+l] from p + x to p are those of the record restarted at a and seen
from p. -/
lemma step_weights {n : Counts} (hn : good n) (b : Marks) (a l : Time) (p x : ℤ) :
    weightsAt n b a (a + l) (p + x) p =
      weightsAt (resumeAt a (shiftCat p (n, b))).1 (resumeAt a (shiftCat p (n, b))).2 0 l x 0 := by
  ext q
  refine exists_congr fun cs => ?_
  have h2 := (resume_routes hn a b).2 (win l) p cs (p + x) q
  simp only [win, add_zero] at h2
  rw [← h2]
  constructor <;> intro h
  · have e1 : shift (-p) (resumeAt a (shiftCat p (n, b))).1 = (resumeAt a (n, b)).1 := by
      funext i t; simp [shift, resumeAt, shiftCat]
    have e2 : shiftMarks (-p) (resumeAt a (shiftCat p (n, b))).2 = (resumeAt a (n, b)).2 := by
      funext i; simp [shiftMarks, resumeAt, shiftCat, shift]
    have k := route_shift (n := (resumeAt a (shiftCat p (n, b))).1)
      (b := (resumeAt a (shiftCat p (n, b))).2) (-p) (by rw [e1, e2]; exact h)
    simpa using k
  · have := route_shift (n := (resumeAt a (n, b)).1) (b := (resumeAt a (n, b)).2) p h
    simpa [add_comm] using this

/-- The reward of a transported step is the value of the best path of the clocks. -/
lemma step_passage {α : unitInterval} {c C s A : ℝ} {F : Bool → Catalogue × ℝ → ℤ × ℤ}
    (hF : StepRule.{v} α c C s A F) {n : Counts} {b : Marks} (hn : good n) {p : ℤ}
    (hp : good (shift p n)) (a : Time) (θ : ℝ) (τ : Bool)
    (h : (resumeAt a (shiftCat p (n, b)), θ) ∈ routeSet F (s / (α:ℝ)).toNNReal) :
    passage n b a (a + (s / (α:ℝ)).toNNReal) (p + (F τ (resumeAt a (shiftCat p (n, b)), θ)).1) p =
      ((F τ (resumeAt a (shiftCat p (n, b)), θ)).2 : WithBot ℤ) := by
  have hg : good (resumeAt a (shiftCat p (n, b))).1 := elapsed_good hp a
  obtain ⟨q, hq, -⟩ := (probe_iff (b := (resumeAt a (shiftCat p (n, b))).2) hg).mp (h τ)
  obtain ⟨k, hk⟩ := WithBot.ne_bot_iff_exists.1 (Exchange.PriceTable.wt_ne_bot hq)
  have e : passage n b a (a + (s / (α:ℝ)).toNNReal)
      (p + (F τ (resumeAt a (shiftCat p (n, b)), θ)).1) p =
      passage (resumeAt a (shiftCat p (n, b))).1 (resumeAt a (shiftCat p (n, b))).2 0
        (s / (α:ℝ)).toNNReal (F τ (resumeAt a (shiftCat p (n, b)), θ)).1 0 := by
    unfold passage
    rw [step_weights hn]
  rw [e]
  exact hk.symm.trans (congrArg _ (hF.reads τ _ _ θ hg k hk.symm).symm)

end TetrominoDeposition.Mix.Joins
