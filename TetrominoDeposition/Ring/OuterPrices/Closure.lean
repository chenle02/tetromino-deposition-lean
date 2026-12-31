/-
Le Chen. The prices from the two outer intervals of a duplicated block. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.OuterPrices.Bounds
public import TetrominoDeposition.Ring.OuterPrices.Windows
public import TetrominoDeposition.Ring.ConditionalArray.Closure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Ring

open Graphical Lift Returns OuterPrices

attribute [local instance] Lift.wordSpace Lift.wordSingleton

/-- Every set of words, or of pairs of words, is measurable. -/
lemma OuterPrices.words_set {L : ℕ} [NeZero L] (S : Set (List (Letter L))) : MeasurableSet S :=
  MeasurableSet.of_discrete

lemma OuterPrices.pairs_set {L : ℕ} [NeZero L] (S : Set (List (Letter L) × List (Letter L))) :
    MeasurableSet S :=
  (Set.to_countable S).measurableSet

/-- The outer-price step of P:rc-speed. -/
theorem outerPrices.{u} : OuterPrices.{u} := by
  intro α hα
  obtain ⟨hex, hca⟩ := conditionalArray.{u} α hα
  refine ⟨hex, ?_⟩
  intro B t₀ a b R F c hB hab hb hR hF hc C p hC hp ε hε
  obtain ⟨-, hall⟩ := hca B t₀ a b R F c hB hab hb hR hF hc C p hC hp
  obtain ⟨L₀, K₁, hL₀, hK₁, hK⟩ := hall (ε/2) (by linarith)
  refine ⟨L₀, 2*K₁, hL₀, by linarith, ?_⟩
  intro Ω _ P _ N M hm v hpen hjoin L _ hL T hT hBT s₀ s₁ s₂ s₃ h01 h12 h23 hT1 hT3 piece A G
  have ht₀ : (1:ℝ) ≤ t₀ := hB.1
  have hTpos : 0 < T := by linarith
  have hbT : 0 < B T := hB.2.2.2.1 T hT
  have hA : B T = A := by
    change B T = Real.sqrt (L:ℝ)
    rw [← hBT, Real.sqrt_sq hbT.le]
  -- (rc-all) on the two outer windows, each at ε/2.
  have hl := hK Ω P N M hm hpen hjoin L hL T hT hBT s₀ s₁ h01
  have hr := hK Ω P N M hm hpen hjoin L hL T hT hBT s₂ s₃ h23
  simp only [hT1, hT3] at hl hr
  obtain ⟨-, mHl, -, pHl⟩ := hl (by linarith) le_rfl
  obtain ⟨-, mHr, -, pHr⟩ := hr (by linarith) le_rfl
  set Hl := {ω | Passages.allPairs (doubled ((word L (N ω) (M ω) s₁).drop
    (total (sites L (N ω)) s₀))) (v*T) (K₁ * B T)} with hHl
  set Hr := {ω | Passages.allPairs (doubled ((word L (N ω) (M ω) s₃).drop
    (total (sites L (N ω)) s₂))) (v*T) (K₁ * B T)} with hHr
  have hsub : Hl ∩ Hr ⊆ G := by
    rintro ω ⟨h1, h2⟩ f g x
    have := prices_window h1 h2 f g x
    rw [hA] at this
    change -(2*K₁*A) ≤ _ ∧ _ ∧ -(2*K₁*A) ≤ _ ∧ _
    rw [show 2*K₁*A = 2*(K₁*A) by ring]
    exact this
  -- G depends on ω only through the two outer words.
  have mpiece (s t : Time) : Measurable (piece s t) :=
    (measurable_from_top (f := doubled (L := L))).comp (slice_meas L hm s t)
  have mG : MeasurableSet G := by
    have e : G = (fun ω => (piece s₀ s₁ ω, piece s₂ s₃ ω)) ⁻¹'
        {q | ∀ (f g : Surface (2*L)) (x : ZMod (2*L)),
          -(2*K₁ * A) ≤ normalize (enter q.1 g) x ∧ normalize (enter q.1 g) x ≤ 0 ∧
          -(2*K₁ * A) ≤ normalize (leave q.2 f) x ∧ normalize (leave q.2 f) x ≤ 0} := rfl
    rw [e]
    exact ((mpiece s₀ s₁).prodMk (mpiece s₂ s₃)) (OuterPrices.pairs_set _)
  refine ⟨mG, ?_, ?_⟩
  · have hu := measureReal_union_add_inter (μ := P) (s := Hl) mHr
    have h1 : P.real (Hl ∪ Hr) ≤ 1 := measureReal_le_one
    have h2 : P.real (Hl ∩ Hr) ≤ P.real G := measureReal_mono hsub
    linarith
  · intro S S'
    have hi := (OuterPrices.outer_indep L hm h01 h12 h23).comp
      (measurable_of_countable (fun q : List (Letter L) × List (Letter L) =>
        (doubled q.1, doubled q.2)))
      (measurable_of_countable (doubled (L := L)))
    exact hi.measure_inter_preimage_eq_mul S S' (OuterPrices.pairs_set S)
      (OuterPrices.words_set S')

end TetrominoDeposition.Ring
