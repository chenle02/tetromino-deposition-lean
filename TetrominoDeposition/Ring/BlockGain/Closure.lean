/-
Le Chen. Ring 4J, plan step 3: from the duplicated block to the hybrid block (duplicated outer
pieces, independent middle), by conditioning on the outer pieces. Book, Chapter 17 (the outer
intervals fix the prices of the middle one; with probability at least 1 − ε these prices lie
in 4I's window, where the middle gains c √L, and the middle never loses).
-/
module

public import TetrominoDeposition.Ring.BlockGain.Restrict
public import TetrominoDeposition.Ring.BlockGain.Price
public import TetrominoDeposition.Ring.BlockGain.Rest
public import TetrominoDeposition.Ring.SplitMean.Closure
public import TetrominoDeposition.Ring.ArcGain.Restart

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Ring.BlockGain

open Graphical Lift ArcGain OuterPrices Returns

/-- Conditioning on an independent coordinate: if the inner mean of Φ(x, Y) is
at least c on S and nonnegative everywhere, then E Φ(X, Y) ≥ P(X ∈ S) · c. -/
lemma cond_lower {Ω α β : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [Countable β] [MeasurableSingletonClass β]
    {X : Ω → α} {Y : Ω → β} (hX : Measurable X) (hY : Measurable Y) (hXY : IndepFun X Y P)
    (Φ : α → β → ℝ) (hint : Integrable (fun ω => Φ (X ω) (Y ω)) P) (S : Set α) {c q : ℝ}
    (hc : 0 ≤ c) (hgood : ∀ x ∈ S, c ≤ ∫ ω, Φ x (Y ω) ∂P)
    (hnn : ∀ x, 0 ≤ ∫ ω, Φ x (Y ω) ∂P) (hq : q ≤ P.real (X ⁻¹' S)) :
    q * c ≤ ∫ ω, Φ (X ω) (Y ω) ∂P := by
  have hXYm : Measurable (fun ω => (X ω, Y ω)) := hX.prodMk hY
  have hmap : P.map (fun ω => (X ω, Y ω)) = (P.map X).prod (P.map Y) :=
    (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).1 hXY
  let Ψ : α × β → ℝ := fun p => Φ p.1 p.2
  have hΨm : Measurable Ψ := measurable_of_countable _
  have hint' : Integrable Ψ ((P.map X).prod (P.map Y)) := by
    rw [← hmap, integrable_map_measure hΨm.aestronglyMeasurable hXYm.aemeasurable]
    exact hint
  have hinner (x : α) : ∫ y, Ψ (x, y) ∂(P.map Y) = ∫ ω, Φ x (Y ω) ∂P :=
    integral_map hY.aemeasurable (measurable_of_countable _).aestronglyMeasurable
  have h1 : ∫ ω, Φ (X ω) (Y ω) ∂P = ∫ x, (∫ ω, Φ x (Y ω) ∂P) ∂(P.map X) := by
    rw [show ∫ ω, Φ (X ω) (Y ω) ∂P = ∫ p, Ψ p ∂(P.map fun ω => (X ω, Y ω)) from
      (integral_map hXYm.aemeasurable hΨm.aestronglyMeasurable).symm, hmap,
      integral_prod _ hint']
    simp only [hinner]
  have hh : Integrable (fun x => ∫ ω, Φ x (Y ω) ∂P) (P.map X) :=
    hint'.integral_prod_left.congr (Filter.Eventually.of_forall hinner)
  have : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  have hS : MeasurableSet S := S.to_countable.measurableSet
  have h2 : ∫ x, S.indicator (fun _ => c) x ∂(P.map X) ≤
      ∫ x, (∫ ω, Φ x (Y ω) ∂P) ∂(P.map X) := by
    refine integral_mono ((integrable_const c).indicator hS) hh fun x => ?_
    by_cases hx : x ∈ S
    · simp only [Set.indicator_of_mem hx]
      exact hgood x hx
    · simp only [Set.indicator_of_notMem hx]
      exact hnn x
  rw [integral_indicator_const _ hS, smul_eq_mul, map_measureReal_apply hX hS] at h2
  rw [h1]
  exact (mul_le_mul_of_nonneg_right hq hc).trans h2

variable {L : ℕ} [NeZero L]

/-- Prices enter the top only through their normalized forms and peaks. -/
lemma top_norm (F G : Surface (2*L)) (w : List (Letter (2*L))) :
    ArcGain.top F G w = ArcGain.top (normalize F) (normalize G) w + peak F + peak G := by
  have hF : F = fun x => normalize F x + peak F := by
    funext x
    simp [OuterPrices.normalize]
  have hG : G = fun x => normalize G x + peak G := by
    funext x
    simp [OuterPrices.normalize]
  conv_lhs => rw [hF, hG]
  exact top_shift _ _ _ _ _

/-- The gain of the hybrid block over the duplicated one, for fixed outer
pieces (a, b) and middle pieces (m, m₂), in normalized prices. -/
def blockGap (f g : Surface (2*L)) (x : List (Letter L) × List (Letter L))
    (y : List (Letter L) × List (Letter (2*L))) : ℝ :=
  let F := normalize (leave (doubled x.2) f)
  let G := normalize (enter (doubled x.1) g)
  ArcGain.top F G y.2 - ArcGain.top F G (doubled y.1)

lemma blockGap_eq (f g : Surface (2*L)) (a b m : List (Letter L))
    (m₂ : List (Letter (2*L))) :
    blockGap f g (a, b) (m, m₂) =
      ArcGain.top f g (doubled a ++ m₂ ++ doubled b) -
        ArcGain.top f g (doubled a ++ doubled m ++ doubled b) := by
  rw [top_append, top_append, top_norm _ _ m₂, top_norm _ _ (doubled m)]
  simp only [blockGap]
  ring

attribute [local instance] Lift.wordSpace Lift.wordSingleton

/-- Plan step 3: duplicated → hybrid. The middle gain `hmid` for prices in
4I's window and the no-loss `hnn` for all prices enter as hypotheses on the
mean of the difference (supplied by `middle_gain`, `middle_nonneg` and
`piece_restart`); `hG` is 4I's event G at ε = 1/10 with K = Kp. -/
theorem dup_hybrid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} {K : Ω → Cell.Bits} {α : unitInterval} (hm : MarkedClocks α P N K)
    {s₀ s₁ s₂ s₃ : Time} (h01 : s₀ ≤ s₁) (h12 : s₁ ≤ s₂) (h23 : s₂ ≤ s₃)
    (f g : Surface (2*L)) {c Kp : ℝ} (hc : 0 ≤ c)
    (hmid : ∀ F G : Surface (2*L), (∀ z, F z ∈ Icc (-(Kp * Real.sqrt L)) 0) →
      (∀ z, G z ∈ Icc (-(Kp * Real.sqrt L)) 0) →
      c * Real.sqrt L ≤ ∫ ω, (ArcGain.top F G (piece (2*L) (N ω) (K ω) s₁ s₂) -
        ArcGain.top F G (doubled (piece L (N ω) (K ω) s₁ s₂))) ∂P)
    (hnn : ∀ F G : Surface (2*L),
      0 ≤ ∫ ω, (ArcGain.top F G (piece (2*L) (N ω) (K ω) s₁ s₂) -
        ArcGain.top F G (doubled (piece L (N ω) (K ω) s₁ s₂))) ∂P)
    (hG : 9/10 ≤ P.real {ω | ∀ (f g : Surface (2*L)) (x : ZMod (2*L)),
      -(Kp * Real.sqrt L) ≤ normalize (enter (doubled (piece L (N ω) (K ω) s₀ s₁)) g) x ∧
      normalize (enter (doubled (piece L (N ω) (K ω) s₀ s₁)) g) x ≤ 0 ∧
      -(Kp * Real.sqrt L) ≤ normalize (leave (doubled (piece L (N ω) (K ω) s₂ s₃)) f) x ∧
      normalize (leave (doubled (piece L (N ω) (K ω) s₂ s₃)) f) x ≤ 0})
    (hint : Integrable (fun ω =>
      ArcGain.top f g (doubled (piece L (N ω) (K ω) s₀ s₁) ++ piece (2*L) (N ω) (K ω) s₁ s₂ ++
        doubled (piece L (N ω) (K ω) s₂ s₃)) -
      ArcGain.top f g (doubled (piece L (N ω) (K ω) s₀ s₁) ++
        doubled (piece L (N ω) (K ω) s₁ s₂) ++ doubled (piece L (N ω) (K ω) s₂ s₃))) P) :
    9/10 * (c * Real.sqrt L) ≤
      ∫ ω, (ArcGain.top f g (doubled (piece L (N ω) (K ω) s₀ s₁) ++
          piece (2*L) (N ω) (K ω) s₁ s₂ ++ doubled (piece L (N ω) (K ω) s₂ s₃)) -
        ArcGain.top f g (doubled (piece L (N ω) (K ω) s₀ s₁) ++
          doubled (piece L (N ω) (K ω) s₁ s₂) ++ doubled (piece L (N ω) (K ω) s₂ s₃))) ∂P := by
  let X := fun ω => (piece L (N ω) (K ω) s₀ s₁, piece L (N ω) (K ω) s₂ s₃)
  let Y := fun ω => (piece L (N ω) (K ω) s₁ s₂, piece (2*L) (N ω) (K ω) s₁ s₂)
  have hX : Measurable X := (slice_meas L hm s₀ s₁).prodMk (slice_meas L hm s₂ s₃)
  have hY : Measurable Y := (slice_meas L hm s₁ s₂).prodMk (slice_meas (2*L) hm s₁ s₂)
  have heq : (fun ω => blockGap f g (X ω) (Y ω)) = fun ω =>
      ArcGain.top f g (doubled (piece L (N ω) (K ω) s₀ s₁) ++ piece (2*L) (N ω) (K ω) s₁ s₂ ++
        doubled (piece L (N ω) (K ω) s₂ s₃)) -
      ArcGain.top f g (doubled (piece L (N ω) (K ω) s₀ s₁) ++
        doubled (piece L (N ω) (K ω) s₁ s₂) ++ doubled (piece L (N ω) (K ω) s₂ s₃)) := by
    funext ω
    exact blockGap_eq f g _ _ _ _
  let S : Set (List (Letter L) × List (Letter L)) := {x | ∀ (f g : Surface (2*L))
      (z : ZMod (2*L)),
      -(Kp * Real.sqrt L) ≤ normalize (enter (doubled x.1) g) z ∧
      normalize (enter (doubled x.1) g) z ≤ 0 ∧
      -(Kp * Real.sqrt L) ≤ normalize (leave (doubled x.2) f) z ∧
      normalize (leave (doubled x.2) f) z ≤ 0}
  have h := cond_lower hX hY (outer_pair_indep hm L h01 h12 h23) (blockGap f g)
    (heq ▸ hint) S (mul_nonneg hc (Real.sqrt_nonneg _))
    (fun x hx => hmid _ _ (fun z => ⟨(hx f g z).2.2.1, (hx f g z).2.2.2⟩)
      (fun z => ⟨(hx f g z).1, (hx f g z).2.1⟩))
    (fun x => hnn _ _) hG
  rwa [heq] at h

/-! ### Plan step 4: hybrid → split, the two outer replacements -/

/-- No loss on any window, for any real prices: the C_{2L} piece beats the
doubled C_L piece in mean (`dup_le_split` at the record restarted at s, by
`piece_restart` a.s. on regular records). -/
lemma window_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} {K : Ω → Cell.Bits} {α : unitInterval} (hm : MarkedClocks α P N K)
    (hL : 6 ≤ L) {s s' : Time} (h : s ≤ s') (F G : Surface (2*L)) :
    0 ≤ ∫ ω, (ArcGain.top F G (piece (2*L) (N ω) (K ω) s s') -
      ArcGain.top F G (doubled (piece L (N ω) (K ω) s s'))) ∂P := by
  obtain ⟨hi1, hi2, hle⟩ := dup_le_split splitMean (restart_marked hm s) hL (s' - s) F G
  have hreg : ∀ᵐ ω ∂P, regular (N ω) := by
    filter_upwards [(depth_and_good (Cell.cell_inputs hm).1).2] with ω hω
    exact hω.1
  have e : (fun ω => ArcGain.top F G (piece (2*L) (N ω) (K ω) s s') -
      ArcGain.top F G (doubled (piece L (N ω) (K ω) s s'))) =ᵐ[P] fun ω =>
      ArcGain.top F G (word (2*L) (shiftCounts s (N ω)) (shiftBits s (N ω) (K ω)) (s' - s)) -
      ArcGain.top F G (doubled (word L (shiftCounts s (N ω)) (shiftBits s (N ω) (K ω))
        (s' - s))) := by
    filter_upwards [hreg] with ω hω
    rw [piece_restart hω _ h, piece_restart hω _ h]
  rw [integral_congr_ae e, integral_sub hi2 hi1]
  linarith

/-- The right window at size 2L is independent of the left and middle ones. -/
lemma right_indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} {K : Ω → Cell.Bits} {α : unitInterval} (hm : MarkedClocks α P N K)
    (M : ℕ) [NeZero M] {s₀ s₁ s₂ s₃ : Time} (h01 : s₀ ≤ s₁) (h12 : s₁ ≤ s₂) (h23 : s₂ ≤ s₃) :
    IndepFun (fun ω => (piece M (N ω) (K ω) s₀ s₁, piece M (N ω) (K ω) s₁ s₂))
      (fun ω => piece M (N ω) (K ω) s₂ s₃) P := by
  have h1 := (OuterPrices.left_indep M hm h01 h12 h23).comp
    (φ := id) (ψ := Prod.swap) measurable_id measurable_swap
  exact OuterPrices.outer_of_chain (slice_meas M hm s₀ s₁) (slice_meas M hm s₂ s₃)
    (slice_meas M hm s₁ s₂) h1 (Passages.slice_indep M hm h12 h23).symm

/-- Replacing the left piece, for fixed (m₂, b). -/
def gapLeft (f g : Surface (2*L)) (x : List (Letter (2*L)) × List (Letter L))
    (y : List (Letter L) × List (Letter (2*L))) : ℝ :=
  ArcGain.top (leave (x.1 ++ doubled x.2) f) (enter [] g) y.2 -
    ArcGain.top (leave (x.1 ++ doubled x.2) f) (enter [] g) (doubled y.1)

lemma gapLeft_eq (f g : Surface (2*L)) (a : List (Letter L)) (a₂ m₂ : List (Letter (2*L)))
    (b : List (Letter L)) :
    gapLeft f g (m₂, b) (a, a₂) = ArcGain.top f g (a₂ ++ m₂ ++ doubled b) -
      ArcGain.top f g (doubled a ++ m₂ ++ doubled b) := by
  have h1 := top_append f g [] a₂ (m₂ ++ doubled b)
  have h2 := top_append f g [] (doubled a) (m₂ ++ doubled b)
  simp only [List.nil_append] at h1 h2
  rw [List.append_assoc, List.append_assoc, h1, h2]
  rfl

/-- Replacing the right piece, for fixed (a₂, m₂). -/
def gapRight (f g : Surface (2*L)) (x : List (Letter (2*L)) × List (Letter (2*L)))
    (y : List (Letter L) × List (Letter (2*L))) : ℝ :=
  ArcGain.top (leave [] f) (enter (x.1 ++ x.2) g) y.2 -
    ArcGain.top (leave [] f) (enter (x.1 ++ x.2) g) (doubled y.1)

lemma gapRight_eq (f g : Surface (2*L)) (a₂ m₂ : List (Letter (2*L))) (b : List (Letter L))
    (b₂ : List (Letter (2*L))) :
    gapRight f g (a₂, m₂) (b, b₂) = ArcGain.top f g (a₂ ++ m₂ ++ b₂) -
      ArcGain.top f g (a₂ ++ m₂ ++ doubled b) := by
  have h1 := top_append f g (a₂ ++ m₂) b₂ []
  have h2 := top_append f g (a₂ ++ m₂) (doubled b) []
  simp only [List.append_nil] at h1 h2
  rw [h1, h2]
  rfl

/-- Plan step 4: hybrid → split. The left and then the right doubled C_L
piece are replaced by the C_{2L} piece of the same window, each without loss
in mean (`window_nonneg`), conditioning on the other two pieces
(`left_indep`, `right_indep` at size 2L, through `piece_restrict`). The
integrability of the two differences enters as hypotheses (plan step 5). -/
theorem hybrid_split {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} {K : Ω → Cell.Bits} {α : unitInterval} (hm : MarkedClocks α P N K)
    (hL : 6 ≤ L) {s₀ s₁ s₂ s₃ : Time} (h01 : s₀ ≤ s₁) (h12 : s₁ ≤ s₂) (h23 : s₂ ≤ s₃)
    (f g : Surface (2*L))
    (hint1 : Integrable (fun ω =>
      ArcGain.top f g (piece (2*L) (N ω) (K ω) s₀ s₁ ++ piece (2*L) (N ω) (K ω) s₁ s₂ ++
        doubled (piece L (N ω) (K ω) s₂ s₃)) -
      ArcGain.top f g (doubled (piece L (N ω) (K ω) s₀ s₁) ++ piece (2*L) (N ω) (K ω) s₁ s₂ ++
        doubled (piece L (N ω) (K ω) s₂ s₃))) P)
    (hint2 : Integrable (fun ω =>
      ArcGain.top f g (piece (2*L) (N ω) (K ω) s₀ s₁ ++ piece (2*L) (N ω) (K ω) s₁ s₂ ++
        piece (2*L) (N ω) (K ω) s₂ s₃) -
      ArcGain.top f g (piece (2*L) (N ω) (K ω) s₀ s₁ ++ piece (2*L) (N ω) (K ω) s₁ s₂ ++
        doubled (piece L (N ω) (K ω) s₂ s₃))) P) :
    0 ≤ ∫ ω, (ArcGain.top f g (piece (2*L) (N ω) (K ω) s₀ s₁ ++
        piece (2*L) (N ω) (K ω) s₁ s₂ ++ piece (2*L) (N ω) (K ω) s₂ s₃) -
      ArcGain.top f g (doubled (piece L (N ω) (K ω) s₀ s₁) ++
        piece (2*L) (N ω) (K ω) s₁ s₂ ++ doubled (piece L (N ω) (K ω) s₂ s₃))) ∂P := by
  have hreg : ∀ᵐ ω ∂P, regular (N ω) := by
    filter_upwards [(depth_and_good (Cell.cell_inputs hm).1).2] with ω hω
    exact hω.1
  -- the left replacement
  let X1 := fun ω => (piece (2*L) (N ω) (K ω) s₁ s₂, piece L (N ω) (K ω) s₂ s₃)
  let Y1 := fun ω => (piece L (N ω) (K ω) s₀ s₁, piece (2*L) (N ω) (K ω) s₀ s₁)
  have hX1 : Measurable X1 := (slice_meas (2*L) hm s₁ s₂).prodMk (slice_meas L hm s₂ s₃)
  have hY1 : Measurable Y1 := (slice_meas L hm s₀ s₁).prodMk (slice_meas (2*L) hm s₀ s₁)
  have hi1 : IndepFun X1 Y1 P := by
    have hc := (OuterPrices.left_indep (2*L) hm h01 h12 h23).symm.comp
      (φ := fun p : List (Letter (2*L)) × List (Letter (2*L)) => (p.1, p.2.filterMap (keep L)))
      (ψ := fun a : List (Letter (2*L)) => (a.filterMap (keep L), a))
      (measurable_of_countable _) (measurable_of_countable _)
    refine hc.congr ?_ ?_
    · filter_upwards [hreg] with ω hω
      show (piece (2*L) (N ω) (K ω) s₁ s₂,
        (piece (2*L) (N ω) (K ω) s₂ s₃).filterMap (keep L)) = _
      rw [← piece_restrict hω _ h23]
    · filter_upwards [hreg] with ω hω
      show ((piece (2*L) (N ω) (K ω) s₀ s₁).filterMap (keep L),
        piece (2*L) (N ω) (K ω) s₀ s₁) = _
      rw [← piece_restrict hω _ h01]
  have heq1 : (fun ω => gapLeft f g (X1 ω) (Y1 ω)) = fun ω =>
      ArcGain.top f g (piece (2*L) (N ω) (K ω) s₀ s₁ ++ piece (2*L) (N ω) (K ω) s₁ s₂ ++
        doubled (piece L (N ω) (K ω) s₂ s₃)) -
      ArcGain.top f g (doubled (piece L (N ω) (K ω) s₀ s₁) ++ piece (2*L) (N ω) (K ω) s₁ s₂ ++
        doubled (piece L (N ω) (K ω) s₂ s₃)) := by
    funext ω
    exact gapLeft_eq f g _ _ _ _
  have g1 := cond_lower hX1 hY1 hi1 (gapLeft f g) (heq1 ▸ hint1) univ le_rfl
    (fun x _ => window_nonneg hm hL h01 _ _) (fun x => window_nonneg hm hL h01 _ _)
    measureReal_nonneg
  rw [heq1, zero_mul] at g1
  -- the right replacement
  let X2 := fun ω => (piece (2*L) (N ω) (K ω) s₀ s₁, piece (2*L) (N ω) (K ω) s₁ s₂)
  let Y2 := fun ω => (piece L (N ω) (K ω) s₂ s₃, piece (2*L) (N ω) (K ω) s₂ s₃)
  have hX2 : Measurable X2 := (slice_meas (2*L) hm s₀ s₁).prodMk (slice_meas (2*L) hm s₁ s₂)
  have hY2 : Measurable Y2 := (slice_meas L hm s₂ s₃).prodMk (slice_meas (2*L) hm s₂ s₃)
  have hi2 : IndepFun X2 Y2 P := by
    have hc := (right_indep hm (2*L) h01 h12 h23).comp
      (φ := id) (ψ := fun a : List (Letter (2*L)) => (a.filterMap (keep L), a))
      measurable_id (measurable_of_countable _)
    refine hc.congr Filter.EventuallyEq.rfl ?_
    filter_upwards [hreg] with ω hω
    show ((piece (2*L) (N ω) (K ω) s₂ s₃).filterMap (keep L),
      piece (2*L) (N ω) (K ω) s₂ s₃) = _
    rw [← piece_restrict hω _ h23]
  have heq2 : (fun ω => gapRight f g (X2 ω) (Y2 ω)) = fun ω =>
      ArcGain.top f g (piece (2*L) (N ω) (K ω) s₀ s₁ ++ piece (2*L) (N ω) (K ω) s₁ s₂ ++
        piece (2*L) (N ω) (K ω) s₂ s₃) -
      ArcGain.top f g (piece (2*L) (N ω) (K ω) s₀ s₁ ++ piece (2*L) (N ω) (K ω) s₁ s₂ ++
        doubled (piece L (N ω) (K ω) s₂ s₃)) := by
    funext ω
    exact gapRight_eq f g _ _ _ _
  have g2 := cond_lower hX2 hY2 hi2 (gapRight f g) (heq2 ▸ hint2) univ le_rfl
    (fun x _ => window_nonneg hm hL h23 _ _) (fun x => window_nonneg hm hL h23 _ _)
    measureReal_nonneg
  rw [heq2, zero_mul] at g2
  -- the two together
  have hsum := integral_add hint2 hint1
  have e : (fun ω => (ArcGain.top f g (piece (2*L) (N ω) (K ω) s₀ s₁ ++
        piece (2*L) (N ω) (K ω) s₁ s₂ ++ piece (2*L) (N ω) (K ω) s₂ s₃) -
      ArcGain.top f g (doubled (piece L (N ω) (K ω) s₀ s₁) ++
        piece (2*L) (N ω) (K ω) s₁ s₂ ++ doubled (piece L (N ω) (K ω) s₂ s₃)))) =
      fun ω => (ArcGain.top f g (piece (2*L) (N ω) (K ω) s₀ s₁ ++
          piece (2*L) (N ω) (K ω) s₁ s₂ ++ piece (2*L) (N ω) (K ω) s₂ s₃) -
        ArcGain.top f g (piece (2*L) (N ω) (K ω) s₀ s₁ ++ piece (2*L) (N ω) (K ω) s₁ s₂ ++
          doubled (piece L (N ω) (K ω) s₂ s₃))) +
        (ArcGain.top f g (piece (2*L) (N ω) (K ω) s₀ s₁ ++ piece (2*L) (N ω) (K ω) s₁ s₂ ++
          doubled (piece L (N ω) (K ω) s₂ s₃)) -
        ArcGain.top f g (doubled (piece L (N ω) (K ω) s₀ s₁) ++
          piece (2*L) (N ω) (K ω) s₁ s₂ ++ doubled (piece L (N ω) (K ω) s₂ s₃))) := by
    funext ω
    ring
  rw [e, hsum]
  linarith

/-! ### Plan step 5: integrability of the three differences -/

omit [NeZero L] in
lemma doubled_length (w : List (Letter L)) : (doubled w).length = 2 * w.length := by
  induction w with
  | nil => simp [doubled]
  | cons a w ih =>
    simp only [doubled, List.flatMap_cons, List.length_append] at ih ⊢
    simp only [List.length_cons, List.length_nil] at ih ⊢
    omega

lemma piece_length (M : ℕ) [NeZero M] (n : Counts) (b : Cell.Bits) (s s' : Time) :
    (piece M n b s s').length ≤ total (sites M n) s' := by
  simp only [piece, word, List.length_drop, List.length_map, List.length_range]
  omega

lemma total_le_two (n : Counts) (t : Time) :
    total (sites L n) t ≤ total (sites (2*L) n) t := by
  rw [total_range, total_range]
  exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 (by omega))

/-- |top f g w| is at most a price constant plus four times the length of w. -/
lemma top_abs_le (hL : 3 ≤ L) (f g : Surface (2*L)) (w : List (Letter (2*L))) :
    |ArcGain.top f g w| ≤ |f 0 + g 0| + |peak f + peak g| + 4 * (w.length : ℝ) := by
  obtain ⟨lo, hi⟩ := SplitMean.top_bounds (SplitMean.fits hL w) f g
  have h1 := neg_abs_le (f 0 + g 0)
  have h2 := le_abs_self (peak f + peak g)
  have h3 := abs_nonneg (peak f + peak g)
  have h4 : (0 : ℝ) ≤ w.length := Nat.cast_nonneg _
  rw [abs_le]
  constructor <;> linarith [abs_nonneg (f 0 + g 0)]

/-- The six window pieces of a block. -/
abbrev Six (L : ℕ) [NeZero L] := List (Letter L) × List (Letter L) × List (Letter L) ×
  List (Letter (2*L)) × List (Letter (2*L)) × List (Letter (2*L))

/-- The total length of the six pieces. -/
def sixLength (z : Six L) : ℕ :=
  z.1.length + z.2.1.length + z.2.2.1.length + z.2.2.2.1.length + z.2.2.2.2.1.length +
    z.2.2.2.2.2.length

/-- Any word built from the six pieces of a block, at most twice as long as
they are together, has an integrable priced maximum. -/
lemma integrable_word {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} {K : Ω → Cell.Bits} {α : unitInterval} (hm : MarkedClocks α P N K)
    (hL : 3 ≤ L) (s₀ s₁ s₂ s₃ : Time) (f g : Surface (2*L)) (W : Six L → List (Letter (2*L)))
    (hW : ∀ z, (W z).length ≤ 2 * sixLength z) :
    Integrable (fun ω => ArcGain.top f g (W (piece L (N ω) (K ω) s₀ s₁,
      piece L (N ω) (K ω) s₁ s₂, piece L (N ω) (K ω) s₂ s₃, piece (2*L) (N ω) (K ω) s₀ s₁,
      piece (2*L) (N ω) (K ω) s₁ s₂, piece (2*L) (N ω) (K ω) s₂ s₃))) P := by
  let Z := fun ω => (piece L (N ω) (K ω) s₀ s₁,
      piece L (N ω) (K ω) s₁ s₂, piece L (N ω) (K ω) s₂ s₃, piece (2*L) (N ω) (K ω) s₀ s₁,
      piece (2*L) (N ω) (K ω) s₁ s₂, piece (2*L) (N ω) (K ω) s₂ s₃)
  have hZ : Measurable Z := (slice_meas L hm s₀ s₁).prodMk ((slice_meas L hm s₁ s₂).prodMk
    ((slice_meas L hm s₂ s₃).prodMk ((slice_meas (2*L) hm s₀ s₁).prodMk
      ((slice_meas (2*L) hm s₁ s₂).prodMk (slice_meas (2*L) hm s₂ s₃)))))
  have hX : Measurable (fun ω => ArcGain.top f g (W (Z ω))) :=
    (measurable_of_countable (fun z => ArcGain.top f g (W z))).comp hZ
  have hT (t : Time) : Integrable (fun ω => (total (sites (2*L) (N ω)) t : ℝ)) P := by
    have mr : Measurable (fun ω => total (sites (2*L) (N ω)) t) :=
      ((total_meas (2*L)).comp ((sites_meas (2*L)).comp hm.1.1)).eval
    exact (poisson_memLp mr (total_law (2*L) hm.1 t)).integrable one_le_two
  let c := |f 0 + g 0| + |peak f + peak g|
  refine ((integrable_const c).add (((hT s₁).add ((hT s₂).add (hT s₃))).const_mul 16)).mono'
    hX.aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
  change ‖ArcGain.top f g (W (Z ω))‖ ≤ c + 16 * ((total (sites (2*L) (N ω)) s₁ : ℝ) +
    ((total (sites (2*L) (N ω)) s₂ : ℝ) + (total (sites (2*L) (N ω)) s₃ : ℝ)))
  have l1 := (piece_length L (N ω) (K ω) s₀ s₁).trans (total_le_two (N ω) s₁)
  have l2 := (piece_length L (N ω) (K ω) s₁ s₂).trans (total_le_two (N ω) s₂)
  have l3 := (piece_length L (N ω) (K ω) s₂ s₃).trans (total_le_two (N ω) s₃)
  have l4 := piece_length (2*L) (N ω) (K ω) s₀ s₁
  have l5 := piece_length (2*L) (N ω) (K ω) s₁ s₂
  have l6 := piece_length (2*L) (N ω) (K ω) s₂ s₃
  have hl : (W (Z ω)).length ≤ 4 * (total (sites (2*L) (N ω)) s₁ +
      (total (sites (2*L) (N ω)) s₂ + total (sites (2*L) (N ω)) s₃)) := by
    have := hW (Z ω)
    simp only [sixLength, Z] at this ⊢
    omega
  have hl' : ((W (Z ω)).length : ℝ) ≤ 4 * ((total (sites (2*L) (N ω)) s₁ : ℝ) +
      ((total (sites (2*L) (N ω)) s₂ : ℝ) + (total (sites (2*L) (N ω)) s₃ : ℝ))) := by
    exact_mod_cast hl
  rw [Real.norm_eq_abs]
  linarith [top_abs_le hL f g (W (Z ω))]

/-- `hint` of `dup_hybrid`. -/
theorem hint_dup_hybrid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} {K : Ω → Cell.Bits} {α : unitInterval} (hm : MarkedClocks α P N K)
    (hL : 3 ≤ L) (s₀ s₁ s₂ s₃ : Time) (f g : Surface (2*L)) :
    Integrable (fun ω =>
      ArcGain.top f g (doubled (piece L (N ω) (K ω) s₀ s₁) ++ piece (2*L) (N ω) (K ω) s₁ s₂ ++
        doubled (piece L (N ω) (K ω) s₂ s₃)) -
      ArcGain.top f g (doubled (piece L (N ω) (K ω) s₀ s₁) ++
        doubled (piece L (N ω) (K ω) s₁ s₂) ++ doubled (piece L (N ω) (K ω) s₂ s₃))) P :=
  (integrable_word hm hL s₀ s₁ s₂ s₃ f g
    (fun z => doubled z.1 ++ z.2.2.2.2.1 ++ doubled z.2.2.1)
    (fun z => by simp only [List.length_append, doubled_length, sixLength]; omega)).sub
  (integrable_word hm hL s₀ s₁ s₂ s₃ f g
    (fun z => doubled z.1 ++ doubled z.2.1 ++ doubled z.2.2.1)
    (fun z => by simp only [List.length_append, doubled_length, sixLength]; omega))

/-- `hint1` of `hybrid_split`. -/
theorem hint_left {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} {K : Ω → Cell.Bits} {α : unitInterval} (hm : MarkedClocks α P N K)
    (hL : 3 ≤ L) (s₀ s₁ s₂ s₃ : Time) (f g : Surface (2*L)) :
    Integrable (fun ω =>
      ArcGain.top f g (piece (2*L) (N ω) (K ω) s₀ s₁ ++ piece (2*L) (N ω) (K ω) s₁ s₂ ++
        doubled (piece L (N ω) (K ω) s₂ s₃)) -
      ArcGain.top f g (doubled (piece L (N ω) (K ω) s₀ s₁) ++ piece (2*L) (N ω) (K ω) s₁ s₂ ++
        doubled (piece L (N ω) (K ω) s₂ s₃))) P :=
  (integrable_word hm hL s₀ s₁ s₂ s₃ f g
    (fun z => z.2.2.2.1 ++ z.2.2.2.2.1 ++ doubled z.2.2.1)
    (fun z => by simp only [List.length_append, doubled_length, sixLength]; omega)).sub
  (integrable_word hm hL s₀ s₁ s₂ s₃ f g
    (fun z => doubled z.1 ++ z.2.2.2.2.1 ++ doubled z.2.2.1)
    (fun z => by simp only [List.length_append, doubled_length, sixLength]; omega))

/-- `hint2` of `hybrid_split`. -/
theorem hint_right {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} {K : Ω → Cell.Bits} {α : unitInterval} (hm : MarkedClocks α P N K)
    (hL : 3 ≤ L) (s₀ s₁ s₂ s₃ : Time) (f g : Surface (2*L)) :
    Integrable (fun ω =>
      ArcGain.top f g (piece (2*L) (N ω) (K ω) s₀ s₁ ++ piece (2*L) (N ω) (K ω) s₁ s₂ ++
        piece (2*L) (N ω) (K ω) s₂ s₃) -
      ArcGain.top f g (piece (2*L) (N ω) (K ω) s₀ s₁ ++ piece (2*L) (N ω) (K ω) s₁ s₂ ++
        doubled (piece L (N ω) (K ω) s₂ s₃))) P :=
  (integrable_word hm hL s₀ s₁ s₂ s₃ f g
    (fun z => z.2.2.2.1 ++ z.2.2.2.2.1 ++ z.2.2.2.2.2)
    (fun z => by simp only [List.length_append, sixLength]; omega)).sub
  (integrable_word hm hL s₀ s₁ s₂ s₃ f g
    (fun z => z.2.2.2.1 ++ z.2.2.2.2.1 ++ doubled z.2.2.1)
    (fun z => by simp only [List.length_append, doubled_length, sixLength]; omega))

end TetrominoDeposition.Ring.BlockGain
