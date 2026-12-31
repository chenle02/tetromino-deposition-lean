/-
Le Chen. Ring 4J · BlockGain, proved: the gain k √L in expectation from splitting the clocks
of one block, for every pair of real end prices. Book, Chapter 17: 4I (OuterPrices) at ε =
1/10 for the outer prices, 4G (ArcGain) and 4L (SplitRest) for the middle, SplitMean for no
loss on the failure event and on the outer intervals.
-/
module

public import TetrominoDeposition.Ring.BlockGain.Target
public import TetrominoDeposition.Ring.BlockGain.Closure
public import TetrominoDeposition.Ring.BlockGain.Middle
public import TetrominoDeposition.Ring.BlockGain.Pieces
public import TetrominoDeposition.Ring.ArcGain.Closure
public import TetrominoDeposition.Ring.OuterPrices.Closure
public import TetrominoDeposition.Ring.SplitRest.Closure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Ring.BlockGain

open Graphical Lift ArcGain OuterPrices Returns TwoChances ExteriorModel

universe u

variable {L : ℕ} [NeZero L]

/-- A window's difference of means in the words of the record restarted at
its start (`piece_restart` a.s. on regular records). -/
lemma window_diff {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} {K : Ω → Cell.Bits} {α : unitInterval} (hm : MarkedClocks α P N K)
    (hL : 6 ≤ L) {s s' : Time} (h : s ≤ s') (F G : Surface (2*L)) :
    ∫ ω, (ArcGain.top F G (piece (2*L) (N ω) (K ω) s s') -
      ArcGain.top F G (doubled (piece L (N ω) (K ω) s s'))) ∂P =
    (∫ ω, ArcGain.top F G (word (2*L) (shiftCounts s (N ω)) (shiftBits s (N ω) (K ω))
        (s' - s)) ∂P) -
      ∫ ω, ArcGain.top F G (doubled (word L (shiftCounts s (N ω)) (shiftBits s (N ω) (K ω))
        (s' - s))) ∂P := by
  obtain ⟨hi1, hi2, -⟩ := dup_le_split splitMean (restart_marked hm s) hL (s' - s) F G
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

/-- The block step for one model and fixed cuts: the middle gain `hmid` in
4I's window and 4I's event `hG` give the gain 9/10 · c √L of the C_{2L}
block over the doubled C_L block, chaining dup → hybrid (`dup_hybrid`) and
hybrid → split (`hybrid_split`); both means are integrable. -/
theorem block_step {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} {K : Ω → Cell.Bits} {α : unitInterval} (hm : MarkedClocks α P N K)
    (hL : 6 ≤ L) {s₀ s₁ s₂ s₃ : Time} (h01 : s₀ ≤ s₁) (h12 : s₁ ≤ s₂) (h23 : s₂ ≤ s₃)
    (f g : Surface (2*L)) {c Kp : ℝ} (hc : 0 ≤ c)
    (hmid : ∀ F G : Surface (2*L), (∀ z, F z ∈ Icc (-(Kp * Real.sqrt L)) 0) →
      (∀ z, G z ∈ Icc (-(Kp * Real.sqrt L)) 0) →
      c * Real.sqrt L ≤ ∫ ω, (ArcGain.top F G (piece (2*L) (N ω) (K ω) s₁ s₂) -
        ArcGain.top F G (doubled (piece L (N ω) (K ω) s₁ s₂))) ∂P)
    (hG : 9/10 ≤ P.real {ω | ∀ (f g : Surface (2*L)) (x : ZMod (2*L)),
      -(Kp * Real.sqrt L) ≤ normalize (enter (doubled (piece L (N ω) (K ω) s₀ s₁)) g) x ∧
      normalize (enter (doubled (piece L (N ω) (K ω) s₀ s₁)) g) x ≤ 0 ∧
      -(Kp * Real.sqrt L) ≤ normalize (leave (doubled (piece L (N ω) (K ω) s₂ s₃)) f) x ∧
      normalize (leave (doubled (piece L (N ω) (K ω) s₂ s₃)) f) x ≤ 0}) :
    Integrable (fun ω => ArcGain.top f g (piece (2*L) (N ω) (K ω) s₀ s₃)) P ∧
    Integrable (fun ω => ArcGain.top f g (doubled (piece L (N ω) (K ω) s₀ s₃))) P ∧
    9/10 * (c * Real.sqrt L) ≤
      (∫ ω, ArcGain.top f g (piece (2*L) (N ω) (K ω) s₀ s₃) ∂P) -
        ∫ ω, ArcGain.top f g (doubled (piece L (N ω) (K ω) s₀ s₃)) ∂P := by
  have hL3 : 3 ≤ L := by omega
  have hreg : ∀ᵐ ω ∂P, regular (N ω) := by
    filter_upwards [(depth_and_good (Cell.cell_inputs hm).1).2] with ω hω
    exact hω.1
  -- the three words of the chain, each integrable
  have iS := integrable_word hm hL3 s₀ s₁ s₂ s₃ f g
    (fun z => z.2.2.2.1 ++ z.2.2.2.2.1 ++ z.2.2.2.2.2)
    (fun z => by simp only [List.length_append, sixLength]; omega)
  have iH := integrable_word hm hL3 s₀ s₁ s₂ s₃ f g
    (fun z => doubled z.1 ++ z.2.2.2.2.1 ++ doubled z.2.2.1)
    (fun z => by simp only [List.length_append, doubled_length, sixLength]; omega)
  have iD := integrable_word hm hL3 s₀ s₁ s₂ s₃ f g
    (fun z => doubled z.1 ++ doubled z.2.1 ++ doubled z.2.2.1)
    (fun z => by simp only [List.length_append, doubled_length, sixLength]; omega)
  have iL := integrable_word hm hL3 s₀ s₁ s₂ s₃ f g
    (fun z => z.2.2.2.1 ++ z.2.2.2.2.1 ++ doubled z.2.2.1)
    (fun z => by simp only [List.length_append, doubled_length, sixLength]; omega)
  simp only at iS iH iD iL
  have eS : (fun ω => ArcGain.top f g (piece (2*L) (N ω) (K ω) s₀ s₃)) =ᵐ[P] fun ω =>
      ArcGain.top f g (piece (2*L) (N ω) (K ω) s₀ s₁ ++ piece (2*L) (N ω) (K ω) s₁ s₂ ++
        piece (2*L) (N ω) (K ω) s₂ s₃) := by
    filter_upwards [hreg] with ω hω
    rw [block_pieces hω _ h01 h12 h23]
  have eD : (fun ω => ArcGain.top f g (doubled (piece L (N ω) (K ω) s₀ s₃))) =ᵐ[P] fun ω =>
      ArcGain.top f g (doubled (piece L (N ω) (K ω) s₀ s₁) ++
        doubled (piece L (N ω) (K ω) s₁ s₂) ++ doubled (piece L (N ω) (K ω) s₂ s₃)) := by
    filter_upwards [hreg] with ω hω
    rw [doubled_pieces hω _ h01 h12 h23]
  refine ⟨iS.congr eS.symm, iD.congr eD.symm, ?_⟩
  have hd := dup_hybrid hm h01 h12 h23 f g hc hmid (fun F G => window_nonneg hm hL h12 F G) hG
    (hint_dup_hybrid hm hL3 s₀ s₁ s₂ s₃ f g)
  have hs := hybrid_split hm hL h01 h12 h23 f g (hint_left hm hL3 s₀ s₁ s₂ s₃ f g)
    (hint_right hm hL3 s₀ s₁ s₂ s₃ f g)
  rw [integral_sub iH iD] at hd
  rw [integral_sub iS iH] at hs
  rw [integral_congr_ae eS, integral_congr_ae eD]
  linarith

/-- 4G's middle gain at the cut s₁, in the words of the pieces: 4G's
conclusion at the restarted record (`h4G`, for all prices in [−Kp A, 0]),
4L at the restarted record, and `window_diff`. -/
lemma mid_of {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} {K : Ω → Cell.Bits} {α : unitInterval} (hα : 0 < (α : ℝ))
    (hm : MarkedClocks α P N K) (hL : 6 ≤ L) {s₁ s₂ : Time} (h12 : s₁ ≤ s₂) (c Kp : ℝ)
    (h4G : ∀ F G : Surface (2*L), (∀ z, F z ∈ Icc (-(Kp * Real.sqrt L)) 0) →
      (∀ z, G z ∈ Icc (-(Kp * Real.sqrt L)) 0) →
      let Nt := fun ω => shiftCounts s₁ (N ω)
      let Kt := fun ω => shiftBits s₁ (N ω) (K ω)
      let D := fun ω => launches L (s₂ - s₁) (Nt ω) (Kt ω)
      let pw := fun (e : Bool) (q : Ω × Ω) =>
        paired (D q.1) (s₂ - s₁) (Nt q.2) (bitsOf e) (rowsFor (2*L) e (Kt q.2))
      (∀ e : Bool, Integrable (fun q => top F G (pw e q)) (P.prod P)) ∧
      ∫ q, top F G (pw false q) ∂(P.prod P) =
        ∫ ω, top F G (doubled (word L (Nt ω) (Kt ω) (s₂ - s₁))) ∂P ∧
      c * Real.sqrt (L : ℝ) ≤ (∫ q, top F G (pw true q) ∂(P.prod P)) -
        ∫ q, top F G (pw false q) ∂(P.prod P)) :
    ∀ F G : Surface (2*L), (∀ z, F z ∈ Icc (-(Kp * Real.sqrt L)) 0) →
      (∀ z, G z ∈ Icc (-(Kp * Real.sqrt L)) 0) →
      c * Real.sqrt L ≤ ∫ ω, (ArcGain.top F G (piece (2*L) (N ω) (K ω) s₁ s₂) -
        ArcGain.top F G (doubled (piece L (N ω) (K ω) s₁ s₂))) ∂P := by
  intro F G hF hG
  rw [window_diff hm hL h12 F G]
  exact middle_gain splitRest hα s₁ (s₂ - s₁) (restart_marked hm s₁) hL c F G (h4G F G hF hG)

/-- 4J · BlockGain, proved. -/
theorem blockGain.{v} : BlockGain.{v} := by
  intro α hα
  obtain ⟨hIE, hAG⟩ := arcGainBound.{v} α hα
  refine ⟨hIE, ?_⟩
  intro B t₀ a b R hB hab hb hpow F c hF hc δ t₁ p hδ hp C₁ p₁ C₃ p₃ hC₁ hp₁ hC₃ hp₃
  obtain ⟨-, hOP⟩ := outerPrices.{v} α hα
  obtain ⟨L₁, K₁, hL₁, hK₁, hOPm⟩ :=
    hOP B t₀ a b R F c hB hab hb hpow hF hc C₃ p₃ hC₃ hp₃ (1/10) (by norm_num)
  obtain ⟨c₄, d, L₄, hc₄, hd, hL₄, hAGm⟩ :=
    hAG B t₀ a b R hB hab hb hpow F c hF hc δ t₁ p hδ hp C₁ p₁ hC₁ hp₁ (max K₁ 1)
      (le_max_right _ _)
  refine ⟨9/10 * c₄, max L₁ L₄, by positivity, le_max_of_le_left hL₁, ?_⟩
  intro L _ hLL T hT hBT
  have hL1 : L₁ ≤ L := le_of_max_le_left hLL
  have hL4 : L₄ ≤ L := le_of_max_le_right hLL
  have hL6 : 6 ≤ L := hL₄.trans hL4
  have hT0 : 0 ≤ T := le_trans (by linarith [hB.1]) hT
  -- 4G's duration, kept when it fits (it always does for a model of the inputs)
  let r₀ : Time := Real.toNNReal
    (⌈(Real.sqrt (L : ℝ) / B (T / d)) ^ (3/2 : ℝ)⌉₊ * (T / d))
  by_cases hr : (r₀ : ℝ) ≤ T
  swap
  · refine ⟨0, by simpa using hT0, ?_⟩
    intro Ω _ P _ N Kb hm v hpen hls hj1 hj3
    exact absurd (hAGm Ω P N Kb hm hpen hls hj1 L hL4 T hT hBT).1 hr
  refine ⟨r₀, hr, ?_⟩
  intro Ω _ P _ N Kb hm v hpen hls hj1 hj3 t u htu split dup f g
  have h4 := hAGm Ω P N Kb hm hpen hls hj1 L hL4 T hT hBT
  -- the cuts
  let s₁ : Time := t + T.toNNReal
  let s₂ : Time := s₁ + r₀
  have h01 : t ≤ s₁ := le_self_add
  have h12 : s₁ ≤ s₂ := le_self_add
  have hTc : ((T.toNNReal : Time) : ℝ) = T := Real.coe_toNNReal _ hT0
  have hs₂ : (s₂ : ℝ) = t + T + r₀ := by simp only [s₂, s₁, NNReal.coe_add, hTc]
  have h23 : s₂ ≤ u := by
    rw [← NNReal.coe_le_coe, hs₂]
    linarith
  have e01 : (s₁ : ℝ) - t = T := by simp only [s₁, NNReal.coe_add, hTc]; ring
  have e23 : (u : ℝ) - s₂ = T := by rw [hs₂]; linarith
  have hr21 : s₂ - s₁ = r₀ := add_tsub_cancel_left _ _
  -- 4I at ε = 1/10
  obtain ⟨-, hGP, -⟩ := hOPm Ω P N Kb hm hpen hj3 L hL1 T hT hBT t s₁ s₂ u h01 h12 h23 e01 e23
  have hA : 0 ≤ Real.sqrt (L : ℝ) := Real.sqrt_nonneg _
  have hKA : -(max K₁ 1 * Real.sqrt L) ≤ -(K₁ * Real.sqrt L) :=
    neg_le_neg (mul_le_mul_of_nonneg_right (le_max_left _ _) hA)
  have hG : 9/10 ≤ P.real {ω | ∀ (f g : Surface (2*L)) (x : ZMod (2*L)),
      -(max K₁ 1 * Real.sqrt L) ≤ normalize (enter (doubled (piece L (N ω) (Kb ω) t s₁)) g) x ∧
      normalize (enter (doubled (piece L (N ω) (Kb ω) t s₁)) g) x ≤ 0 ∧
      -(max K₁ 1 * Real.sqrt L) ≤ normalize (leave (doubled (piece L (N ω) (Kb ω) s₂ u)) f) x ∧
      normalize (leave (doubled (piece L (N ω) (Kb ω) s₂ u)) f) x ≤ 0} := by
    refine le_trans (by norm_num) (hGP.trans (measureReal_mono (fun ω hω => ?_)
      (measure_ne_top _ _)))
    intro f g x
    obtain ⟨h1, h2, h3, h4⟩ := hω f g x
    exact ⟨hKA.trans h1, h2, hKA.trans h3, h4⟩
  -- the middle, from 4G at s₁ and 4L
  have hmid := mid_of hα hm hL6 h12 c₄ (max K₁ 1) (fun F G hF hG => by
    rw [hr21]
    exact h4.2 s₁ F G hF hG)
  obtain ⟨i1, i2, hgain⟩ := block_step hm hL6 h01 h12 h23 f g hc₄.le hmid hG
  refine ⟨i1, i2, ?_⟩
  rw [mul_assoc]
  exact hgain

end TetrominoDeposition.Ring.BlockGain
