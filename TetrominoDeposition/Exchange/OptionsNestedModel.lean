/-
Le Chen. The join J3 of M4, M5 and M9: the rules for averages over new clocks in a box,
and the nested tests made of them. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.OptionsNestedModelTarget
public import TetrominoDeposition.Exchange.OptionsBadCut
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Measure.WithDensity

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Function
open scoped ENNReal Topology NNReal

namespace TetrominoDeposition.Exchange

open Cell (AxisZ RecordZ Tag)
open Graphical (Counts Time regular ring)
open Shells Shells.Selected

/-- Two regular counts with the same rings agree: their difference is continuous. -/
lemma count_ext {n m : Counts} (hn : regular n) (hm : regular m) {i j : ℤ}
    (h : ∀ t, ring n i t ↔ ring m j t) : n i = m j := by
  have left {k : Counts} (hk : regular k) (a : ℤ) {t : Time} (ht : 0 < t) :
      (∀ᶠ s in 𝓝[<] t, k a s = leftLim (k a) t) ∧
        (ring k a t → k a t = leftLim (k a) t + 1) ∧ (¬ ring k a t → k a t = leftLim (k a) t) := by
    have hl := (hk a).2.1.tendsto_leftLim t
    rw [nhds_discrete ℕ,tendsto_pure] at hl
    refine ⟨hl,fun hr => ((hk a).2.2.2.2 t hr).1,fun hr => ?_⟩
    have h₁ : ¬ leftLim (k a) t < k a t := fun h => hr ⟨ht,h⟩
    have h₂ := (hk a).2.1.leftLim_le (le_refl t)
    omega
  have right {k : Counts} (hk : regular k) (a : ℤ) (t : Time) : ∀ᶠ s in 𝓝[>] t, k a s = k a t := by
    have := (hk a).2.2.1.isRightContinuous t
    rwa [ContinuousWithinAt,nhds_discrete ℕ,tendsto_pure] at this
  have hc : Continuous fun t => (n i t:ℤ) - m j t := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    rw [ContinuousAt,nhds_discrete ℤ,tendsto_pure,← nhdsLT_sup_nhdsGE,eventually_sup]
    constructor
    · rcases eq_or_lt_of_le (zero_le (a := t)) with rfl | ht
      · simp
      obtain ⟨a₁,a₂,a₃⟩ := left hn i ht
      obtain ⟨b₁,b₂,b₃⟩ := left hm j ht
      filter_upwards [a₁,b₁] with s hs ks
      by_cases hr : ring n i t
      · have h₁ := a₂ hr
        have h₂ := b₂ ((h t).mp hr)
        omega
      · have h₁ := a₃ hr
        have h₂ := b₃ (mt (h t).mpr hr)
        omega
    · rw [← insert_Ioi,nhdsWithin_insert,eventually_sup]
      refine ⟨by simp,?_⟩
      filter_upwards [right hn i t,right hm j t] with s hs ks
      rw [hs,ks]
  funext t
  have he : (n i t:ℤ) - m j t = n i 0 - m j 0 := hc.isConst_of_preconnectedSpace t 0
  rw [(hn i).1,(hm j).1] at he
  omega

lemma half_eq {n m : Counts} (hn : regular n) (hm : regular m) (b c : Cell.Bits)
    (h : ∀ (t : Time) z, HalfJump (Cell.storeField (Cell.fieldOf n b)) t z ↔
      HalfJump (Cell.storeField (Cell.fieldOf m c)) t z) :
    Cell.storeField (Cell.fieldOf n b) = Cell.storeField (Cell.fieldOf m c) := by
  funext p t
  have he := count_ext ((Cell.decomposition n hn b).2 p.2).1 ((Cell.decomposition m hm c).2 p.2).1
    (i := p.1) (j := p.1) fun s => by
      have := h s p
      simpa only [HalfJump,Cell.storeField,Cell.fieldOf,Int.toNat_natCast] using this
  exact congrArg (Nat.cast : ℕ → ℤ) (congrFun he t)

/-- A regular record is determined by its launches. -/
lemma record_ext {X Y : AxisZ} (hX : RegularAxis X) (hY : RegularAxis Y)
    (h : ∀ t z, Launch X t z ↔ Launch Y t z) : X = Y := by
  obtain ⟨n,m,b,c,hn,hm,rfl⟩ := hX
  obtain ⟨n',m',b',c',hn',hm',rfl⟩ := hY
  refine Prod.ext (half_eq hn hn' b b' fun t z => ?_) (half_eq hm hm' c c' fun t z => ?_)
  · by_cases ht : 0 < t
    · have := h t z
      simpa only [Launch,HalfJump,ite_eq_left (NNReal.coe_pos.mpr ht),NNReal.abs_eq,
        Real.toNNReal_coe] using this
    · exact iff_of_false (fun k => ht k.1) fun k => ht k.1
  · have := h (-(t:ℝ)) z
    have hs : ¬ (0:ℝ) < -(t:ℝ) := not_lt.mpr (neg_nonpos.mpr t.2)
    simpa only [Launch,HalfJump,ite_eq_right hs,abs_neg,NNReal.abs_eq,
      Real.toNNReal_coe] using this

section Fill

/-- The values of a half with the clocks (a,b] of y. -/
lemma chain_value {a b : ℝ} (hab : a ≤ b) (F : Set ℤ) (x y : RecordZ) (p : Tag) (t : Time) :
    ∃ u v : Time, u ≤ v ∧ (p.1 ∈ F → u = a.toNNReal ∧ v = b.toNNReal) ∧ (p.1 ∉ F → u = v) ∧
      (patchChain (boxCuts a b F) (x,y)).1 p t =
        x p t - (x p (min t v) - x p (min t u)) + (y p (min t v) - y p (min t u)) := by
  classical
  refine ⟨if p.1 ∈ F then a.toNNReal else 0,if p.1 ∈ F then b.toNNReal else 0,?_,?_,?_,?_⟩
  · split_ifs
    exacts [Real.toNNReal_le_toNNReal hab,le_rfl]
  · intro h
    simp only [ite_eq_left h,and_self]
  · intro h
    simp only [ite_eq_right h]
  · have hl : (if p.1 ∈ F then a.toNNReal else 0) ≤ if p.1 ∈ F then b.toNNReal else 0 := by
      split_ifs
      exacts [Real.toNNReal_le_toNNReal hab,le_rfl]
    simp only [boxCuts,patchChain,comp_apply,id_eq,Cell.halfSwap,Cell.splice,patchHorizon]
    generalize (if p.1 ∈ F then a.toNNReal else 0) = u at hl ⊢
    generalize (if p.1 ∈ F then b.toNNReal else 0) = v at hl ⊢
    rw [min_assoc,min_eq_right hl]
    ring

lemma chain_chain {a b a' b' : ℝ} (h₁ : a ≤ a') (h₂ : a' ≤ b') (h₃ : b' ≤ b) {F F' : Set ℤ}
    (hF : F' ⊆ F) (x y z : RecordZ) :
    (patchChain (boxCuts a b F) ((patchChain (boxCuts a' b' F') (x,y)).1,z)).1 =
      (patchChain (boxCuts a b F) (x,z)).1 := by
  classical
  funext p t
  have hv (x y : RecordZ) {a b : ℝ} (hab : a ≤ b) (F : Set ℤ) (t : Time) :
      (patchChain (boxCuts a b F) (x,y)).1 p t = if p.1 ∈ F then
        x p t - (x p (min t b.toNNReal) - x p (min t a.toNNReal)) +
          (y p (min t b.toNNReal) - y p (min t a.toNNReal)) else x p t := by
    obtain ⟨u,v,-,h,h',he⟩ := chain_value hab F x y p t
    rw [he]
    split_ifs with hp
    · rw [(h hp).1,(h hp).2]
    · rw [h' hp]
      ring
  rw [hv _ z (h₁.trans (h₂.trans h₃)),hv x z (h₁.trans (h₂.trans h₃)),hv x y h₂,hv x y h₂,hv x y h₂]
  by_cases hp : p.1 ∈ F
  swap
  · simp only [ite_eq_right hp,ite_eq_right fun h => hp (hF h)]
  by_cases hp' : p.1 ∈ F'
  swap
  · simp only [ite_eq_right hp']
  have k₁ := Real.toNNReal_le_toNNReal h₁
  have k₂ := Real.toNNReal_le_toNNReal h₂
  have k₃ := Real.toNNReal_le_toNNReal h₃
  simp only [ite_eq_left hp,ite_eq_left hp',min_assoc,min_eq_right k₃,min_eq_right (k₂.trans k₃),
    min_eq_left k₁,min_eq_left (k₁.trans k₂)]
  ring

/-- New clocks in a box forget earlier changes in a smaller one. -/
lemma fill_fill {lo hi lo' hi' : ℝ} (h₁ : lo ≤ lo') (h₂ : lo' ≤ hi') (h₃ : hi' ≤ hi) {F F' : Set ℤ}
    (hF : F' ⊆ F) (X Y Z : AxisZ) :
    fillBox lo hi F (fillBox lo' hi' F' X Y) Z = fillBox lo hi F X Z :=
  Prod.ext (chain_chain h₁ h₂ h₃ hF X.1 Y.1 Z.1)
    (chain_chain (neg_le_neg h₃) (neg_le_neg h₂) (neg_le_neg h₁) hF X.2 Y.2 Z.2)

lemma average_fill (μ : Measure AxisZ) {lo hi lo' hi' : ℝ} (h₁ : lo ≤ lo') (h₂ : lo' ≤ hi')
    (h₃ : hi' ≤ hi) {F F' : Set ℤ} (hF : F' ⊆ F) (f : AxisZ → ℝ≥0∞) (X Y : AxisZ) :
    average μ lo hi F f (fillBox lo' hi' F' X Y) = average μ lo hi F f X := by
  simp only [average,fill_fill h₁ h₂ h₃ hF]

lemma half_zero : GoodHalf 0 := by
  have hr : regular fun _ _ => 0 := patch_regular (fun _ => rfl) (fun _ _ _ _ => le_rfl)
    (fun _ _ => Eventually.of_forall fun _ => rfl) (fun _ _ h => (Nat.not_lt_zero _ h.2).elim)
    fun _ _ _ h _ => (Nat.not_lt_zero _ h.2).elim
  refine ⟨_,fun _ => false,hr,?_⟩
  funext p t
  simp [Cell.storeField,Cell.fieldOf,Cell.stream,Cell.splitAt,Cell.splitCount,Cell.hits]

lemma safe_zero {X : AxisZ} (hX : RegularAxis X) : Safe X 0 := by
  obtain ⟨n,m,b,c,hn,hm,rfl⟩ := hX
  exact ⟨⟨⟨n,b,hn,rfl⟩,half_zero,fun _ _ _ _ h => Nat.not_lt_zero _ h.2⟩,
    ⟨m,c,hm,rfl⟩,half_zero,fun _ _ _ _ h => Nat.not_lt_zero _ h.2⟩

/-- Only the launches off a strictly smaller closed box enter the average. -/
lemma average_off (μ : Measure AxisZ) {lo hi lo' hi' : ℝ} (h₁ : lo < lo') (h₂ : lo' ≤ hi')
    (h₃ : hi' < hi) {F F' : Set ℤ} (hF : F' ⊆ F) (f : AxisZ → ℝ≥0∞) :
    OffBox lo' hi' F' (average μ lo hi F f) := by
  classical
  intro X Y hX hY h
  have hl : lo ≤ hi := h₁.le.trans (h₂.trans h₃.le)
  have he : fillBox lo hi F X 0 = fillBox lo hi F Y 0 := by
    refine record_ext (fill_safe lo hi F (safe_zero hX)) (fill_safe lo hi F (safe_zero hY))
      fun t z => ?_
    rw [fill_launch hl F (safe_zero hX),fill_launch hl F (safe_zero hY)]
    split_ifs with hs
    · exact Iff.rfl
    · exact h t z fun k => hs ⟨inSpan_of ⟨h₁.trans_le k.1.1,k.1.2.trans_lt h₃⟩,hF k.2⟩
  rw [← average_fill μ le_rfl hl le_rfl Subset.rfl f X 0,he,
    average_fill μ le_rfl hl le_rfl Subset.rfl f Y 0]

end Fill

section Law

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Cell.Bits} {α : unitInterval} {μ : Measure AxisZ}
  [IsProbabilityMeasure μ] {lo hi lo' hi' : ℝ} {F F' : Set ℤ} {f g : AxisZ → ℝ≥0∞}

lemma average_meas (hf : Measurable f) : Measurable (average μ lo hi F f) :=
  (hf.comp (fillBox_meas lo hi F)).lintegral_prod_right'

/-- The tower rule for a weight that is blind to the box. -/
lemma blind_tower (e : MeasurePreserving (fun w : AxisZ × AxisZ => fillBox lo hi F w.1 w.2)
    (μ.prod μ) μ) (hf : Measurable f) (hg : Measurable g) (hb : Blind μ lo hi F g) :
    ∫⁻ X, g X * f X ∂μ = ∫⁻ X, g X * average μ lo hi F f X ∂μ := by
  have hj : Measurable fun w : AxisZ × AxisZ => f (fillBox lo hi F w.1 w.2) := hf.comp e.measurable
  calc ∫⁻ X, g X * f X ∂μ
      = ∫⁻ w, g (fillBox lo hi F w.1 w.2) * f (fillBox lo hi F w.1 w.2) ∂μ.prod μ :=
        (e.lintegral_comp (hg.mul hf)).symm
    _ = ∫⁻ w, g w.1 * f (fillBox lo hi F w.1 w.2) ∂μ.prod μ :=
        lintegral_congr_ae (hb.mono fun w hw => by simp only [hw])
    _ = ∫⁻ X, ∫⁻ Y, g X * f (fillBox lo hi F X Y) ∂μ ∂μ :=
        lintegral_prod _ ((hg.comp measurable_fst).mul hj).aemeasurable
    _ = _ := lintegral_congr fun X => lintegral_const_mul _ (hj.comp measurable_prodMk_left)

lemma blind_average (hb : Blind μ lo hi F g) : average μ lo hi F g =ᵐ[μ] g := by
  filter_upwards [Measure.ae_ae_of_ae_prod hb] with X hX
  rw [average,lintegral_congr_ae hX]
  simp

/-- A weight blind to a box is blind to a smaller one. -/
lemma blind_smaller (e : MeasurePreserving (fun w : AxisZ × AxisZ => fillBox lo' hi' F' w.1 w.2)
    (μ.prod μ) μ) (h₁ : lo ≤ lo') (h₂ : lo' ≤ hi') (h₃ : hi' ≤ hi) (hF : F' ⊆ F)
    (hb : Blind μ lo hi F g) : Blind μ lo' hi' F' g := by
  have ha := blind_average hb
  filter_upwards [e.quasiMeasurePreserving.ae ha,Measure.quasiMeasurePreserving_fst.ae ha]
    with w k₁ k₂
  rw [← k₁,← k₂]
  exact average_fill μ h₁ h₂ h₃ hF g w.1 w.2

end Law

theorem averageSupply : AverageSupply := by
  intro α Ω _ P _ N B h Q μ lo hi F hl
  have := Cell.stored_prob h
  have e := fun lo hi F => fillBox_law h lo hi F
  refine ⟨fun f hf => ⟨average_meas hf,.of_forall fun w =>
      average_fill μ le_rfl hl le_rfl Subset.rfl f w.1 w.2⟩,
    fun f g hf hg hb => blind_tower (e lo hi F) hf hg hb,fun g _ hb => blind_average hb,?_⟩
  intro lo' hi' F' h₁ h₂ h₃ hF
  exact ⟨fun g _ hb => blind_smaller (e lo' hi' F') h₁ h₂ h₃ hF hb,
    fun k₁ k₃ f _ => average_off μ k₁ h₂ k₃ hF f⟩

/-- Cauchy–Schwarz against a weight, with the two bounds of the tests. -/
lemma weighted_schwarz {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {g s t : Ω → ℝ≥0∞}
    (hg : Measurable g) (hs : Measurable s) (ht : Measurable t) {τ K q : ℝ} (hτ : 0 ≤ τ)
    (hq : 0 < q) (h : 4*(τ*K) ≤ q^2)
    (h₁ : ∫⁻ ω, g ω * t ω ^ 2 ∂μ ≤ ENNReal.ofReal τ * ∫⁻ ω, g ω ∂μ)
    (h₂ : ∫⁻ ω, g ω * s ω ^ 2 ∂μ ≤ ENNReal.ofReal K * ∫⁻ ω, g ω ∂μ) :
    2 * ∫⁻ ω, g ω * (t ω * s ω) ∂μ ≤ ENNReal.ofReal q * ∫⁻ ω, g ω ∂μ := by
  have hw {u : Ω → ℝ≥0∞} (hu : Measurable u) :
      ∫⁻ ω, u ω ∂μ.withDensity g = ∫⁻ ω, g ω * u ω ∂μ :=
    lintegral_withDensity_eq_lintegral_mul μ hg hu
  have hc := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.withDensity g)
    (Real.HolderConjugate.two_two) ht.aemeasurable hs.aemeasurable
  simp only [Pi.mul_apply,ENNReal.rpow_ofNat] at hc
  rw [hw (u := fun ω => t ω * s ω) (ht.mul hs),hw (u := fun ω => t ω ^ 2) (ht.pow_const 2),
    hw (u := fun ω => s ω ^ 2) (hs.pow_const 2)] at hc
  set G := ∫⁻ ω, g ω ∂μ
  have hk : ENNReal.ofReal τ * ENNReal.ofReal K ≤ ENNReal.ofReal (q/2) ^ 2 := by
    rw [← ENNReal.ofReal_mul hτ,← ENNReal.ofReal_pow (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  have hb : ∫⁻ ω, g ω * (t ω * s ω) ∂μ ≤ ENNReal.ofReal (q/2) * G := by
    refine hc.trans ?_
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1/2)]
    have h₃ : (∫⁻ ω, g ω * t ω ^ 2 ∂μ) * ∫⁻ ω, g ω * s ω ^ 2 ∂μ ≤
        (ENNReal.ofReal (q/2) * G) ^ (2:ℝ) := by
      calc _ ≤ (ENNReal.ofReal τ * G) * (ENNReal.ofReal K * G) := mul_le_mul' h₁ h₂
        _ = ENNReal.ofReal τ * ENNReal.ofReal K * G ^ 2 := by ring
        _ ≤ ENNReal.ofReal (q/2) ^ 2 * G ^ 2 := mul_le_mul_left hk _
        _ = _ := by rw [ENNReal.rpow_ofNat,mul_pow]
    refine (ENNReal.rpow_le_rpow h₃ (by norm_num)).trans_eq ?_
    rw [← ENNReal.rpow_mul]
    norm_num
  calc _ ≤ 2 * (ENNReal.ofReal (q/2) * G) := mul_le_mul_right hb _
    _ = ENNReal.ofReal q * G := by
      rw [← mul_assoc,← ENNReal.ofReal_ofNat 2,← ENNReal.ofReal_mul (by norm_num)]
      congr 2
      ring

/-- Where the average is at least 1/2, the indicator is at most twice the average. -/
lemma half_le (u : AxisZ → ℝ≥0∞) (X : AxisZ) :
    {X | 2⁻¹ ≤ u X}.indicator (1 : AxisZ → ℝ≥0∞) X ≤ 2 * u X := by
  by_cases h : X ∈ {X | 2⁻¹ ≤ u X}
  · rw [indicator_of_mem h,Pi.one_apply]
    calc (1:ℝ≥0∞) = 2 * 2⁻¹ := (ENNReal.mul_inv_cancel (by norm_num) (by norm_num)).symm
      _ ≤ _ := mul_le_mul_right h _
  · rw [indicator_of_notMem h]
    exact zero_le

theorem nestedModelSupply : NestedModelSupply := by
  classical
  intro α Ω _ P _ N B h Q μ A b D d centres I T c τ K q hl mI mT hc hτ hK hq hτK hI hT hS
  have := Cell.stored_prob h
  have e := fun lo hi F => fillBox_law h lo hi F
  have mi {E : Set AxisZ} (hE : MeasurableSet E) :
      Measurable (E.indicator (1 : AxisZ → ℝ≥0∞)) := measurable_one.indicator hE
  have mh (j a) {E : Set AxisZ} (hE : MeasurableSet E) : MeasurableSet (b.half μ j a E) :=
    measurableSet_le measurable_const (average_meas (mi hE))
  have bh (j a) (E : Set AxisZ) : b.Out μ j a ((b.half μ j a E).indicator 1) :=
    .of_forall fun w => by
      have k : average μ (b.lo j a) (b.hi j a) (b.sites j a) (E.indicator 1)
          (fillBox (b.lo j a) (b.hi j a) (b.sites j a) w.1 w.2) =
            average μ (b.lo j a) (b.hi j a) (b.sites j a) (E.indicator 1) w.1 :=
        average_fill μ le_rfl (hl j a) le_rfl Subset.rfl _ w.1 w.2
      have k' : fillBox (b.lo j a) (b.hi j a) (b.sites j a) w.1 w.2 ∈ b.half μ j a E ↔
          w.1 ∈ b.half μ j a E := by
        change (2⁻¹:ℝ≥0∞) ≤ _ ↔ (2⁻¹:ℝ≥0∞) ≤ _
        rw [k]
      by_cases hw : w.1 ∈ b.half μ j a E
      · rw [indicator_of_mem hw,indicator_of_mem (k'.mpr hw)]
        rfl
      · rw [indicator_of_notMem hw,indicator_of_notMem (mt k'.mp hw)]
  have hh (j a) {E : Set AxisZ} (hE : MeasurableSet E) {g : AxisZ → ℝ≥0∞} (hg : Measurable g)
      (hb : b.Out μ j a g) : ∫⁻ X, g X * (b.half μ j a E).indicator 1 X ∂μ ≤
        2 * ∫⁻ X, g X * E.indicator 1 X ∂μ := by
    let u := average μ (b.lo j a) (b.hi j a) (b.sites j a) (E.indicator 1)
    calc _ ≤ ∫⁻ X, 2 * (g X * u X) ∂μ := lintegral_mono fun X =>
          (mul_le_mul_right (half_le u X) (g X)).trans_eq (mul_left_comm _ _ _)
      _ = 2 * ∫⁻ X, g X * u X ∂μ := lintegral_const_mul _ (hg.mul (average_meas (mi hE)))
      _ = _ := by rw [blind_tower (e _ _ _) (mi hE) hg hb]
  have sm {j a j' a'} (hi : b.In j' a' j a) {g : AxisZ → ℝ≥0∞} (hb : b.Out μ j a g) :
      b.Out μ j' a' g := blind_smaller (e _ _ _) hi.1 (hl j' a') hi.2.1 hi.2.2 hb
  refine ⟨fun j a => mi (mh j a (mI j a)),fun j a j' a' => ?_,fun j _ a _ => bh j a _,?_,?_,?_⟩
  · unfold Boxes.child
    split_ifs
    exacts [mi (mh _ _ ((mI _ _).inter (mT _ _))),measurable_const]
  · intro j _ j' _ _ a _ a' _ g _ hb
    unfold Boxes.child
    split_ifs with hi
    · filter_upwards [sm hi hb,bh j' a' (I j' a' ∩ T j a)] with w k₁ k₂
      simp only [Pi.mul_apply,k₁,k₂]
    · exact .of_forall fun w => by simp
  · intro j hj
    calc _ ≤ ∑ a ∈ centres j, 2 * μ (I j a) := by
          refine Finset.sum_le_sum fun a _ => ?_
          have k := hh j a (mI j a) (g := fun _ => 1) measurable_const (.of_forall fun _ => rfl)
          simp only [one_mul] at k
          exact k.trans_eq (congrArg (2 * ·) (lintegral_indicator_one (mI j a)))
      _ = 2 * ∑ a ∈ centres j, μ (I j a) := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * ENNReal.ofReal (c/2) := mul_le_mul_right (hI j hj) _
      _ = _ := by
        rw [← ENNReal.ofReal_ofNat 2,← ENNReal.ofReal_mul (by norm_num)]
        congr 1
        ring
  · intro j hj j' hj' hd a ha g hg hb
    let R := (centres j').filter fun a' => b.In j' a' j a
    let t : AxisZ → ℝ≥0∞ := (T j a).indicator 1
    let s : AxisZ → ℝ≥0∞ := fun X => ∑ a' ∈ R, (I j' a').indicator 1 X
    have mt : Measurable t := mi (mT j a)
    have ms : Measurable s := Finset.measurable_fun_sum _ fun a' _ => mi (mI j' a')
    have h₁ : ∫⁻ X, g X * t X ^ 2 ∂μ ≤ ENNReal.ofReal τ * ∫⁻ X, g X ∂μ := by
      have k : ∀ X, t X ^ 2 = (T j a).indicator 1 X := fun X => by
        by_cases hX : X ∈ T j a <;> simp [t,hX]
      simp only [k]
      exact hT j hj a ha g hg hb
    calc _ = ∑ a' ∈ R, ∫⁻ X, g X * (b.half μ j' a' (I j' a' ∩ T j a)).indicator 1 X ∂μ := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun a' _ => ?_
          unfold Boxes.child
          split_ifs <;> simp
      _ ≤ ∑ a' ∈ R, 2 * ∫⁻ X, g X * (I j' a' ∩ T j a).indicator 1 X ∂μ :=
          Finset.sum_le_sum fun a' k => hh j' a' ((mI j' a').inter (mT j a)) hg
            (sm (Finset.mem_filter.mp k).2 hb)
      _ = 2 * ∫⁻ X, g X * (t X * s X) ∂μ := by
          have hu : ∫⁻ X, ∑ a' ∈ R, g X * (I j' a' ∩ T j a).indicator 1 X ∂μ =
              ∑ a' ∈ R, ∫⁻ X, g X * (I j' a' ∩ T j a).indicator 1 X ∂μ :=
            lintegral_finsetSum _ fun a' _ => hg.mul (mi ((mI j' a').inter (mT j a)))
          rw [← Finset.mul_sum,← hu]
          congr 1
          refine lintegral_congr fun X => ?_
          simp only [s,← Finset.mul_sum]
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a' _ => ?_
          by_cases k₁ : X ∈ I j' a' <;> by_cases k₂ : X ∈ T j a <;> simp [t,k₁,k₂]
      _ ≤ _ := weighted_schwarz hg ms mt hτ hq hτK h₁ (hS j hj j' hj' hd a ha g hg hb)

end TetrominoDeposition.Exchange
