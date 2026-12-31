/-
Le Chen. The gain with endpoint prices (row 4, unit 4G): for one fixed set of exterior
launches, splitting the arcs never lowers the mean of `top` (L:rc-split, `ringSplitting`), and
a gap of the distribution functions on an interval gives a gap of the means; integrating over
the exterior. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ArcGain.Bound
public import TetrominoDeposition.Ring.ArcGain.Layer
public import TetrominoDeposition.Ring.SplittingClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function

namespace TetrominoDeposition.Ring

open Graphical Lift TwoChances

namespace ArcGain

variable {L : ℕ} [NeZero L]

lemma fixedOutside_filter {M : ℕ} {A : Set (ZMod M)} {T : Time} {D : List (Background M)}
    (h : fixedOutside A T D) (p : Background M → Bool) : fixedOutside A T (D.filter p) :=
  ⟨h.1, h.2.1.filter p, fun d hd => h.2.2 d (List.mem_of_mem_filter hd)⟩

universe u

variable {α : unitInterval}

/-- L:rc-split for fixed exterior launches: the win events of both paired
words are measurable, and splitting wins at least as often. -/
lemma split_wins {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} {K : Ω → Cell.Bits} (hm : MarkedClocks α P N K) (hL : 6 ≤ L) (r : Time)
    (D : List (Background (2*L))) (hD : fixedOutside (arcs L) r D)
    (f g : Surface (2*L)) (s : ℝ) :
    MeasurableSet {ω | wins none f g s (paired D r (N ω) (bitsOf false) (rowsFor (2*L) false (K ω)))} ∧
    MeasurableSet {ω | wins none f g s (paired D r (N ω) (bitsOf true) (rowsFor (2*L) true (K ω)))} ∧
    P {ω | wins none f g s (paired D r (N ω) (bitsOf false) (rowsFor (2*L) false (K ω)))} ≤
      P {ω | wins none f g s (paired D r (N ω) (bitsOf true) (rowsFor (2*L) true (K ω)))} := by
  classical
  have hle : channelProb false ≤ channelProb true := by
    simp only [channelProb, Bool.false_eq_true, ite_false, ite_true]
    exact unitInterval.nonneg'
  exact ringSplitting.{u}.2.2 L (Cell.cellLaw α) r (arcs L)
    (D.filter fun d => decide (d.1 ≤ r)) (fixedOutside_filter hD _) none
    (Or.inl ⟨by omega, rfl⟩) f g s _ _ hle Ω P N _ _ (endpoint_inputs (2*L) false hm)
    Ω P N _ _ (endpoint_inputs (2*L) true hm)

/-- For fixed exterior launches, a gap of the two distribution functions of
`top` on [a, a + ℓ] gives a gap of the means; with no gap, the means are ordered. -/
lemma section_gap {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} {K : Ω → Cell.Bits} (hm : MarkedClocks α P N K) (hL : 6 ≤ L) (r : Time)
    (D : List (Background (2*L))) (hD : fixedOutside (arcs L) r D)
    (f g : Surface (2*L)) (Pr : ℝ) (hf : ∀ z, f z ∈ Icc (-Pr) 0) (hg : ∀ z, g z ∈ Icc (-Pr) 0)
    (hX : Integrable (fun ω =>
      top f g (paired D r (N ω) (bitsOf false) (rowsFor (2*L) false (K ω)))) P)
    (hY : Integrable (fun ω =>
      top f g (paired D r (N ω) (bitsOf true) (rowsFor (2*L) true (K ω)))) P)
    (a ℓ κ : ℝ) (hℓ : 0 ≤ ℓ)
    (hgap : ∀ s ∈ Icc a (a + ℓ), κ ≤
      P.real {ω | ¬ wins none f g s (paired D r (N ω) (bitsOf false) (rowsFor (2*L) false (K ω)))} -
      P.real {ω | ¬ wins none f g s (paired D r (N ω) (bitsOf true) (rowsFor (2*L) true (K ω)))}) :
    κ * ℓ ≤ (∫ ω, top f g (paired D r (N ω) (bitsOf true) (rowsFor (2*L) true (K ω))) ∂P) -
      ∫ ω, top f g (paired D r (N ω) (bitsOf false) (rowsFor (2*L) false (K ω))) ∂P := by
  have hset (e : Bool) (s : ℝ) :
      {ω | top f g (paired D r (N ω) (bitsOf e) (rowsFor (2*L) e (K ω))) ≤ s} =
        {ω | ¬ wins none f g s (paired D r (N ω) (bitsOf e) (rowsFor (2*L) e (K ω)))} := by
    ext ω; exact top_le_iff f g _ s
  refine gap_of_levels hX hY (2 * Pr)
    (fun ω => neg_le_top f g _ Pr (fun z => (hf z).1) (fun z => (hg z).1))
    (fun ω => neg_le_top f g _ Pr (fun z => (hf z).1) (fun z => (hg z).1)) ?_ a ℓ κ hℓ ?_
  · intro s
    rw [hset, hset]
    obtain ⟨m₁, m₂, hle⟩ := split_wins hm hL r D hD f g s
    rw [← compl_ofPred, ← compl_ofPred, probReal_compl_eq_one_sub m₁,
      probReal_compl_eq_one_sub m₂]
    have : P.real {ω | wins none f g s (paired D r (N ω) (bitsOf false) (rowsFor (2*L) false (K ω)))} ≤
        P.real {ω | wins none f g s (paired D r (N ω) (bitsOf true) (rowsFor (2*L) true (K ω)))} :=
      ENNReal.toReal_mono (measure_ne_top _ _) hle
    linarith
  · intro s hs
    rw [hset, hset]
    exact hgap s hs

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Integrating the gap over the exterior: a.e. nonnegative inner gap, and at
least c on S, give at least c P(S). -/
lemma integrate_gap {F G : Ω × Ω → ℝ} (hF : Integrable F (P.prod P))
    (hG : Integrable G (P.prod P)) (S : Set Ω) (hS : MeasurableSet S) (c : ℝ)
    (h : ∀ᵐ ω' ∂P, Integrable (fun ω => F (ω', ω)) P → Integrable (fun ω => G (ω', ω)) P →
      0 ≤ (∫ ω, G (ω', ω) ∂P) - ∫ ω, F (ω', ω) ∂P ∧
      (ω' ∈ S → c ≤ (∫ ω, G (ω', ω) ∂P) - ∫ ω, F (ω', ω) ∂P)) :
    c * P.real S ≤ (∫ q, G q ∂(P.prod P)) - ∫ q, F q ∂(P.prod P) := by
  rw [integral_prod G hG, integral_prod F hF, ← integral_sub hG.integral_prod_left
    hF.integral_prod_left]
  have e : c * P.real S = ∫ ω', S.indicator (fun _ => c) ω' ∂P := by
    rw [integral_indicator_const c hS, smul_eq_mul, mul_comm]
  rw [e]
  refine integral_mono_ae ((integrable_const c).indicator hS)
    (hG.integral_prod_left.sub hF.integral_prod_left) ?_
  filter_upwards [h, hF.prod_right_ae, hG.prod_right_ae] with ω' h₁ h₂ h₃
  obtain ⟨h₄, h₅⟩ := h₁ h₂ h₃
  by_cases hω : ω' ∈ S
  · rw [indicator_of_mem hω]; exact h₅ hω
  · rw [indicator_of_notMem hω]; exact h₄

end ArcGain

end TetrominoDeposition.Ring
