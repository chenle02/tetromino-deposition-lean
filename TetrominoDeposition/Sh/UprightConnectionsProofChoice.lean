/-
Le Chen. T:sh-order, I10c. P:sh-bar-count III.1, Chapter 20. I9b on stopped records.
Adapted from this repository, Ring.Join.OnePair (selector and selector_moments).
-/
module

public import TetrominoDeposition.Sh.UprightConnectionsProofWord

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace TetrominoDeposition.Sh.Upright.Joins

open Graphical Cell Ring.Join

universe w

/-- A selector that records the physical bar reward and carries a route
on the unmarked clock. The uniform auxiliary coordinate is ignored by
the choices constructed below. -/
def WeightedSelector.{w'} (α : unitInterval) (v : ℝ) (B : ℝ → ℝ) (c C t₁ : ℝ)
    (F : Time → Bool → Cell.Catalogue × ℝ → ℤ × ℤ) : Prop :=
  ∀ t : Time, t₁ ≤ (t : ℝ) →
    (∀ τ, Measurable (F t τ)) ∧
    (∀ τ x x' θ, Cell.atCut t x = Cell.atCut t x' → F t τ (x, θ) = F t τ (x', θ)) ∧
    ∀ (Ω : Type w') [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (M : Ω → Cell.Bits) (U : Ω → ℝ),
      MarkedClocks α P N M → HasLaw U (volume.restrict (Icc (0:ℝ) 1)) P →
      IndepFun (fun ω => (N ω, M ω)) U P →
      let Z := fun τ ω => (F t τ ((N ω, Cell.marks (M ω)), U ω)).1
      let Q := fun τ ω => (F t τ ((N ω, Cell.marks (M ω)), U ω)).2
      (∀ᵐ ω ∂P, marks (M ω) = marks full ∧ ∀ τ,
        ∃ cs, WeightedRoute (N ω) (marks full) 0 0 (Ioc 0 t) cs (Z τ ω) (Q τ ω)) ∧
      ∀ τ : Bool, Integrable (fun ω => (Z τ ω : ℝ)) P ∧
        c * B t ^ 2 ≤ (if τ then 1 else -1) * ∫ ω, (Z τ ω : ℝ) ∂P ∧
        let E := fun ω => Real.exp (c * (|(Z τ ω : ℝ)| / B t ^ 2 +
          max 0 ((t : ℝ) * v - Q τ ω) / B t))
        Integrable E P ∧ ∫ ω, E ω ∂P ≤ C

def Choices.{u} (α : unitInterval) (v : ℝ) (B : ℝ → ℝ) : Prop :=
  ∃ c C t₁ : ℝ, ∃ F : Time → Bool → Catalogue × ℝ → ℤ × ℤ,
    0 < c ∧ 0 < C ∧ WeightedSelector.{u} α v B c C t₁ F

/-- Moving from book scores to integer scores multiplies the cost by
four. Decreasing the moment parameter also weakens the drift requirement. -/
lemma choices {v : ℝ} {S : Shells.Variables.Scales} {g : ℝ → ℝ}
    (hP : S.Physical g) (h : Steering.{w} v S.B) : Choices.{w} 1 (4*v) S.B := by
  obtain ⟨c,C,t₁,hc,hC,ht₁,h⟩ := h
  choose! f h using h
  let F : Time → Bool → Catalogue × ℝ → ℤ × ℤ := fun t d r =>
    let w := f t d (atCut t r.1).1
    (w.sum,units w)
  refine ⟨c/4,C,t₁,F,by positivity,hC,?_⟩
  intro t ht
  obtain ⟨hm,hf⟩ := h t ht
  have hFm (d : Bool) : Measurable (F t d) := by
    intro A _
    have he : F t d ⁻¹' A = {r | ∃ l : List ℤ,
        f t d (atCut t r.1).1 = l ∧ (l.sum,units l) ∈ A} := by
      ext r
      simp [F]
    rw [he]
    apply test_exists
    intro l
    rw [ofPred_and]
    exact (((atCut_meas t).comp measurable_fst).fst (hm d l)).inter (test_const _)
  refine ⟨hFm,?_,?_⟩
  · intro d x y θ he
    simp only [F,he]
  intro Ω _ P _ N M U hN _ _
  obtain ⟨hw,hi,hplus,hminus,he⟩ := hf Ω P N hN.1
  let L (d : Bool) (ω : Ω) := f t d (fun i r => N ω i (min r t))
  have hb := hP.pos _ (ht₁.trans_le ht)
  constructor
  · filter_upwards [hw,(endpoints hN).2 rfl] with ω hω hM
    exact ⟨congrArg marks (funext hM),fun d => ⟨L d ω,(hω d).1,rfl⟩⟩
  intro d
  refine ⟨hi d,?_,?_⟩
  · change c/4 * S.B t ^ 2 ≤ (if d then (1:ℝ) else -1) * ∫ ω, ((L d ω).sum : ℝ) ∂P
    have hle : c / 4 * S.B t ^ 2 ≤ c * S.B t ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    refine hle.trans ?_
    cases d
    · simp only [Bool.false_eq_true,↓reduceIte,neg_one_mul]
      exact le_neg.mpr hminus
    · simpa only [↓reduceIte,one_mul] using hplus
  let E := fun ω => exp (c/4 * (|((L d ω).sum : ℝ)| / S.B t ^ 2 +
    max 0 ((t:ℝ)*(4*v) - (units (L d ω) : ℝ)) / S.B t))
  let G := fun ω => exp (c * (|((L d ω).sum : ℝ)| / S.B t ^ 2 +
    max ((t:ℝ)*v - reward (3/4) (L d ω)) 0 / S.B t))
  have hle (ω) : E ω ≤ G ω := by
    apply exp_le_exp.mpr
    rw [units_real,show (t:ℝ)*(4*v) - 4 * reward (3/4) (L d ω) =
      4 * ((t:ℝ)*v - reward (3/4) (L d ω)) by ring,
      max_comm (0:ℝ),← mul_zero (4:ℝ),← mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 4),mul_zero,mul_div_assoc (4:ℝ)]
    have hx : 0 ≤ c * (|((L d ω).sum : ℝ)| / S.B t ^ 2) := by positivity
    linarith
  have hE : Measurable E := by
    have m : Measurable (fun ω => F t d ((N ω,marks (M ω)),U ω)) := by
      have e : (fun ω => F t d ((N ω,marks (M ω)),U ω)) =
          fun ω => F t d ((N ω,marks full),0) := rfl
      rw [e]
      exact (hFm d).comp ((hN.1.1.prodMk measurable_const).prodMk measurable_const)
    exact (measurable_of_countable (fun r : ℤ × ℤ => exp (c/4 * (|(r.1 : ℝ)| / S.B t ^ 2 +
      max 0 ((t:ℝ)*(4*v) - (r.2:ℝ)) / S.B t)))).comp m
  have hEi : Integrable E P := (he d).1.mono_nonneg hE.aestronglyMeasurable
    (Filter.Eventually.of_forall fun _ => (exp_pos _).le) (Filter.Eventually.of_forall hle)
  exact ⟨hEi,(integral_mono hEi (show Integrable G P from (he d).1) hle).trans (he d).2⟩

/-- The moments of a selector at a duration l ≥ t₁ on Ω × coins (as in
`follow_directions`): the displacement in units B(l)² and the cost at rate c/B(l). -/
lemma choice_moments {Ω : Type w} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {α : unitInterval} {N : Ω → Counts} {M : Ω → Cell.Bits} (h : MarkedClocks α P N M)
    {v : ℝ} {B : ℝ → ℝ} {c C t₁ : ℝ} {F : Time → Bool → Cell.Catalogue × ℝ → ℤ × ℤ}
    (hS : WeightedSelector.{w} α v B c C t₁ F) {l : Time} (hl : t₁ ≤ (l : ℝ)) (hB : 0 < B l)
    (hc : 0 ≤ c) (k : ℕ) (τ : Bool) :
    (Integrable (fun q : Ω × (ℕ → ℝ) => ((F l τ (record (fun q : Ω × (ℕ → ℝ) => N q.1)
        (fun q => M q.1) q, q.2 k)).1 : ℝ)) (P.prod coins) ∧
      c * B l ^ 2 ≤ (if τ then (1:ℝ) else -1) * ∫ q, ((F l τ (record (fun q : Ω × (ℕ → ℝ) => N q.1)
        (fun q => M q.1) q, q.2 k)).1 : ℝ) ∂(P.prod coins) ∧
      Integrable (fun q : Ω × (ℕ → ℝ) => exp (c * (|((F l τ (record (fun q : Ω × (ℕ → ℝ) => N q.1)
        (fun q => M q.1) q, q.2 k)).1 : ℝ)| / B l ^ 2))) (P.prod coins) ∧
      ∫ q, exp (c * (|((F l τ (record (fun q : Ω × (ℕ → ℝ) => N q.1)
        (fun q => M q.1) q, q.2 k)).1 : ℝ)| / B l ^ 2)) ∂(P.prod coins) ≤ C) ∧
    (Integrable (fun q : Ω × (ℕ → ℝ) => exp (c / B l * max 0 ((l : ℝ) * v -
        ((F l τ (record (fun q : Ω × (ℕ → ℝ) => N q.1) (fun q => M q.1) q, q.2 k)).2 : ℝ))))
        (P.prod coins) ∧
      ∫ q, exp (c / B l * max 0 ((l : ℝ) * v -
        ((F l τ (record (fun q : Ω × (ℕ → ℝ) => N q.1) (fun q => M q.1) q, q.2 k)).2 : ℝ)))
        ∂(P.prod coins) ≤ C) := by
  obtain ⟨hM, hUm, hUi, hUl, hXU⟩ := coin_space (P := P) h
  obtain ⟨hFm, -, hsp⟩ := hS l hl
  have hW : 0 < B l ^ 2 := by positivity
  have mo : Measurable fun q : Ω × (ℕ → ℝ) =>
      F l τ (record (fun q : Ω × (ℕ → ℝ) => N q.1) (fun q => M q.1) q, q.2 k) :=
    (hFm τ).comp ((record_meas hM).prodMk (hUm k))
  have dk := hsp (Ω × (ℕ → ℝ)) (P.prod coins) (fun q => N q.1) (fun q => M q.1)
    (fun q => q.2 k) hM (hUl k) (hXU.comp measurable_id (measurable_pi_apply k))
  have mom := dir_moments (P := P.prod coins) (W := B l ^ 2) (Bt := B l)
    (L := (l : ℝ) * v) hW hB hc
    ((measurable_of_countable fun o : ℤ × ℤ => (o.1 : ℝ)).comp mo).aestronglyMeasurable
    ((measurable_of_countable fun o : ℤ × ℤ => (o.2 : ℝ)).comp mo).aestronglyMeasurable
    (dk.2 τ).2.2.1 (dk.2 τ).2.2.2
  exact ⟨⟨(dk.2 τ).1, (dk.2 τ).2.1, mom.1⟩, mom.2⟩

end TetrominoDeposition.Sh.Upright.Joins
