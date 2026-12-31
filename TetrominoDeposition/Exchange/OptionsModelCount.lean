/-
Le Chen. The join J4: at most a fraction ε of the dyadic radii pass all tests of the
count and the failure, off a rare event of the clocks. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.OptionsModelCountTarget
public import TetrominoDeposition.Exchange.OptionsNestedModel
public import TetrominoDeposition.Exchange.OptionsNested
public import TetrominoDeposition.Exchange.OptionsCount
public import TetrominoDeposition.Exchange.OptionsPrices
public import TetrominoDeposition.Exchange.OptionsScales

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace TetrominoDeposition.Exchange

open Cell (AxisZ)
open Shells
open Shells.Variables (Scales radius indices)

namespace ModelCount

/-- What holds at all large radii holds at all radii of the index interval. -/
lemma radii_eventually {δ e : ℝ} (hδ : 0 < δ) {p : ℝ → Prop} (h : ∀ᶠ r in atTop, p r) :
    ∀ᶠ n : ℕ in atTop, ∀ j ∈ indices δ e n, p (radius j) := by
  obtain ⟨J,hJ⟩ := eventually_atTop.mp
    ((tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1:ℝ) < 2)).eventually h)
  have hl : Tendsto (fun n : ℕ => δ * Real.log n / Real.log 2) atTop atTop :=
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
      hδ).atTop_div_const (Real.log_pos one_lt_two)
  filter_upwards [hl.eventually_ge_atTop (J:ℝ)] with n hn j hj
  refine hJ j ?_
  have h₁ := (Nat.le_ceil _).trans (Nat.cast_le.mpr (Finset.mem_Ico.mp hj).1)
  exact_mod_cast hn.trans h₁

lemma radius_pos (j : ℕ) : 0 < radius j := by unfold radius; positivity

lemma radius_mono {i j : ℕ} (h : i ≤ j) : radius i ≤ radius j :=
  pow_le_pow_right₀ one_le_two h

lemma le_one_add_sq (s : ℝ≥0∞) : s ≤ 1 + s ^ 2 := by
  rcases le_total s 1 with h | h
  · exact h.trans le_self_add
  · calc s = s * 1 := (mul_one s).symm
      _ ≤ s * s := mul_le_mul_right h s
      _ = s ^ 2 := (sq s).symm
      _ ≤ _ := le_add_self

/-- The two failure tests of one cylinder together. -/
lemma union_bound {μ : Measure AxisZ} {T T' : Set AxisZ} {g : AxisZ → ℝ≥0∞} {τ : ℝ}
    (hτ : 0 ≤ τ) (hg : Measurable g) (hT : MeasurableSet T)
    (h₁ : ∫⁻ X, g X * T.indicator 1 X ∂μ ≤ ENNReal.ofReal (τ/2) * ∫⁻ X, g X ∂μ)
    (h₂ : ∫⁻ X, g X * T'.indicator 1 X ∂μ ≤ ENNReal.ofReal (τ/2) * ∫⁻ X, g X ∂μ) :
    ∫⁻ X, g X * (T ∪ T').indicator 1 X ∂μ ≤ ENNReal.ofReal τ * ∫⁻ X, g X ∂μ := by
  have hm : Measurable fun X => g X * T.indicator 1 X := hg.mul (measurable_one.indicator hT)
  calc _ ≤ ∫⁻ X, g X * T.indicator 1 X + g X * T'.indicator 1 X ∂μ := by
        refine lintegral_mono fun X => ?_
        rw [← mul_add]
        refine mul_le_mul_right ?_ (g X)
        by_cases k₁ : X ∈ T <;> by_cases k₂ : X ∈ T' <;> simp [k₁,k₂]
    _ = _ := lintegral_add_left hm _
    _ ≤ _ := add_le_add h₁ h₂
    _ = _ := by
        rw [← add_mul,← ENNReal.ofReal_add (by positivity) (by positivity),add_halves]

end ModelCount

open ModelCount

theorem modelCountSupply : ModelCountSupply := by
  classical
  intro α Ω _ P _ N B h st Q μ S v hS hF hE C D δ e hC hD hδ hδe
  have := Cell.stored_prob h
  obtain ⟨G,K,hK,hcount⟩ := countSupply (Ω × Ω) (P.prod P) (Prod.map st st) μ S v hS hE C hC
  refine ⟨G,hcount.mono fun r hr => hr.1,fun ε ω hε hω => ?_⟩
  obtain ⟨q,hq,-,hpow⟩ := nestedPower ε hε
  have hK' : ENNReal.ofReal K.toReal = K := ENNReal.ofReal_toReal hK.ne
  have hK0 : 0 ≤ K.toReal := ENNReal.toReal_nonneg
  let τ := q^2/(4*(K.toReal+1))
  have hτ : 0 < τ := by positivity
  have hτK : 4*(τ*K.toReal) ≤ q^2 := by
    have h₁ : 4*(τ*(K.toReal+1)) = q^2 := by
      simp only [τ]
      field_simp
    nlinarith
  obtain ⟨p,hp,hp1,hfail⟩ := fail_prices h S hF D (τ/2) ω (1/100) (by linarith) (by positivity)
    hω (by norm_num) (by norm_num)
  refine ⟨p,hp,hp1,fun d hd => ?_⟩
  obtain ⟨M,κ,hM,hκ,hbound⟩ := hpow (2*(1+K.toReal)) d δ e (by positivity) hd hδ.le hδe
  refine ⟨κ,M,hκ,hM.le,?_⟩
  filter_upwards [radii_eventually hδ hcount,radii_eventually hδ hfail,
    radii_eventually hδ (eventually_ge_atTop S.t₀),eventually_ge_atTop 1]
    with n hn₁ hn₂ hn₃ hn₄ H l centres hreach hroom
  let b := cylinders S D
  -- the two events of each centre
  have hI : ∀ j, ∃ E : Count.Centre → Set AxisZ, j ∈ indices δ e n →
      (∀ z, MeasurableSet (E z) ∧ ∀ X, RegularAxis X → (X ∈ E z ↔ Count.Evidence (v 0) H
        (6*radius j) (S.B (6*radius j)) (S.W (6*radius j)) C z X (rewards l))) ∧
      ∀ (T : Finset (ℤ × ℤ)) (lo hi : ℝ) (F : Set ℤ) (g : AxisZ → ℝ≥0∞),
        (∀ a ∈ T, Count.Room H (6*radius j) (countCentre S (radius j) a)) →
        (∀ a ∈ T, ∀ t i, Count.InBox (6*radius j) (S.W (6*radius j))
          (countCentre S (radius j) a) t i → t ∈ Icc lo hi ∧ i ∈ F) →
        Measurable g → OffBox lo hi F g →
        ∫⁻ X, g X * (∑ a ∈ T, (E (countCentre S (radius j) a) ∩
          G (radius j) (countCentre S (radius j) a)).indicator (fun _ => (1:ℝ≥0∞)) X) ^ 2 ∂μ ≤
            K * ∫⁻ X, g X ∂μ := by
    intro j
    by_cases hj : j ∈ indices δ e n
    · obtain ⟨E,hE⟩ := (hn₁ j hj).2 H (rewards l) hreach
      exact ⟨E,fun _ => hE⟩
    · exact ⟨fun _ => ∅,fun k => absurd k hj⟩
  choose E hE using hI
  have hT : ∀ j a, ∃ T : Set AxisZ, MeasurableSet T ∧
      (j ∈ indices δ e n → a ∈ centres j → let r := radius j
        (∀ X, RegularAxis X → FiniteSearch X → ∀ i : Bool, ∃ g : ℤ → ℤ → WithBot ℝ,
          PricesAt H (gridTime r a - 6*r) (12*r) X (rewards l) i g ∧
          (PriceFail (gridTime r a - 6*r) (12*r) (gridSite S r a) (D*S.W r) ((D-1)*S.W r)
            (2*p*S.B r) (ω*S.W r) (r/100) (pairPrice g) X → X ∈ T)) ∧
        ∀ g : AxisZ → ℝ≥0∞, Measurable g → b.Out μ j a g →
          ∫⁻ X, g X * T.indicator 1 X ∂μ ≤ ENNReal.ofReal τ * ∫⁻ X, g X ∂μ) := by
    intro j a
    by_cases hj : j ∈ indices δ e n ∧ a ∈ centres j
    swap
    · exact ⟨∅,MeasurableSet.empty,fun k₁ k₂ => absurd ⟨k₁,k₂⟩ hj⟩
    have hr := radius_pos j
    have hm := hroom j hj.1 a hj.2
    have hlow := hm.low
    have hhigh := hm.high
    simp only [countCentre] at hlow hhigh
    have key := fun i : Bool => hn₂ j hj.1 (gridTime (radius j) a) (gridSite S (radius j) a)
      (if i then l else single l) H (by linarith) (by linarith)
    choose f T hT h₁ h₂ h₃ using key
    refine ⟨T true ∪ T false,(hT true).union (hT false),fun _ _ => ⟨fun X hX hs i => ?_,?_⟩⟩
    · refine ⟨f i X,fun x y => ?_,fun k => ?_⟩
      · obtain ⟨A,Z,k₁,k₂,k₃⟩ := h₁ i X hX hs x y
        refine ⟨A,Z,k₁,?_,k₃⟩
        rw [show gridTime (radius j) a - 6*radius j + 12*radius j =
          gridTime (radius j) a + 6*radius j by ring]
        exact k₂
      · rw [show radius j/100 = 1/100*radius j by ring] at k
        have k' := h₂ i X hX k
        cases i
        exacts [.inr k',.inl k']
    · intro g hg hb
      exact union_bound hτ.le hg (hT true) (h₃ true g hg hb) (h₃ false g hg hb)
  choose T mT hT using hT
  let I : ℕ → ℤ × ℤ → Set AxisZ := fun j a => if j ∈ indices δ e n then
    E j (countCentre S (radius j) a) ∩ G (radius j) (countCentre S (radius j) a) else ∅
  have hIj {j : ℕ} (hj : j ∈ indices δ e n) (a : ℤ × ℤ) : I j a =
      E j (countCentre S (radius j) a) ∩ G (radius j) (countCentre S (radius j) a) :=
    ite_eq_left hj
  have mI j a : MeasurableSet (I j a) := by
    by_cases hj : j ∈ indices δ e n
    · rw [hIj hj]
      exact ((hE j hj).1 _).1.inter ((hn₁ j hj).1 _).1
    · rw [show I j a = ∅ from ite_eq_right hj]
      exact MeasurableSet.empty
  have hl j a : b.lo j a ≤ b.hi j a := by
    have := radius_pos j
    change gridTime (radius j) a - 6*radius j ≤ gridTime (radius j) a + 6*radius j
    linarith
  refine ⟨I,T,fun j a => ⟨mI j a,mT j a⟩,
    fun j hj a ha => ⟨fun X hX => ?_,(hT j a hj ha).1⟩,?_⟩
  · rw [hIj hj,mem_inter_iff,((hE j hj).1 _).2 X hX,and_comm]
  -- the first moment
  have first : ∀ j ∈ indices δ e n, ∑ a ∈ centres j, μ (I j a) ≤
      ENNReal.ofReal (2*(1+K.toReal)/2) := by
    intro j hj
    have hr := radius_pos j
    have k := (hE j hj).2 (centres j) 0 H univ (fun _ => 1) (hroom j hj) (fun a ha t i ht => by
      have h₁ := (hroom j hj a ha).low
      have h₂ := (hroom j hj a ha).high
      exact ⟨⟨by linarith [ht.1.1],by linarith [ht.1.2]⟩,mem_univ i⟩) measurable_const
      fun _ _ _ _ _ => rfl
    simp only [one_mul,lintegral_const,measure_univ,mul_one,← hIj hj] at k
    have mi a : Measurable ((I j a).indicator fun _ => (1:ℝ≥0∞)) :=
      measurable_const.indicator (mI j a)
    calc _ = ∫⁻ X, ∑ a ∈ centres j, (I j a).indicator (fun _ => (1:ℝ≥0∞)) X ∂μ := by
          rw [lintegral_finsetSum _ fun a _ => mi a]
          exact Finset.sum_congr rfl fun a _ => (lintegral_indicator_one (mI j a)).symm
      _ ≤ ∫⁻ X, 1 + (∑ a ∈ centres j, (I j a).indicator (fun _ => (1:ℝ≥0∞)) X) ^ 2 ∂μ :=
          lintegral_mono fun X => le_one_add_sq _
      _ ≤ 1 + K := by
          rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one]
          exact add_le_add le_rfl k
      _ = _ := by
          rw [mul_div_cancel_left₀ _ two_ne_zero,ENNReal.ofReal_add zero_le_one hK0,hK',
            ENNReal.ofReal_one]
  -- the second moment
  have second : ∀ j ∈ indices δ e n, ∀ j' ∈ indices δ e n, j' + d ≤ j → ∀ a ∈ centres j,
      ∀ g, Measurable g → b.Out μ j a g →
        ∫⁻ X, g X * (∑ a' ∈ (centres j').filter fun a' => b.In j' a' j a,
          (I j' a').indicator 1 X) ^ 2 ∂μ ≤ ENNReal.ofReal K.toReal * ∫⁻ X, g X ∂μ := by
    intro j hj j' hj' hjj a _ g hg hb
    have hr := radius_pos j'
    have hrr : radius j' ≤ radius j := radius_mono (by omega)
    have hW : 0 < S.W (radius j') := pow_pos (hS.pos _ hr) 2
    have hW6 : S.W (6*radius j') ≤ 6*S.W (radius j') := by
      have := width_ratio hS (hn₃ j' hj') (show radius j' ≤ 6*radius j' by linarith)
      rwa [mul_div_cancel_right₀ _ hr.ne'] at this
    let g' := average μ (b.lo j a) (b.hi j a) (b.sites j a) g
    have he : g' =ᵐ[μ] g := blind_average hb
    have hoff : OffBox (b.lo j a + 3*radius j') (b.hi j a - 3*radius j') (b.sites j a) g' := by
      refine average_off μ (by linarith) ?_ (by linarith) Subset.rfl g
      change gridTime (radius j) a - 6*radius j + 3*radius j' ≤
        gridTime (radius j) a + 6*radius j - 3*radius j'
      linarith
    have k := (hE j' hj').2 ((centres j').filter fun a' => b.In j' a' j a) _ _ _ g'
      (fun a' ha' => hroom j' hj' a' (Finset.mem_filter.mp ha').1) (fun a' ha' t i ht => by
        obtain ⟨k₁,k₂,k₃⟩ := (Finset.mem_filter.mp ha').2
        change b.lo j a ≤ gridTime (radius j') a' - 6*radius j' at k₁
        change gridTime (radius j') a' + 6*radius j' ≤ b.hi j a at k₂
        obtain ⟨⟨t₁,t₂⟩,hi⟩ := ht
        change gridTime (radius j') a' - 3*radius j' ≤ t at t₁
        change t ≤ gridTime (radius j') a' - 3*radius j' + 6*radius j' at t₂
        refine ⟨⟨by linarith,by linarith⟩,k₃ ?_⟩
        change |(i:ℝ) - gridSite S (radius j') a'| ≤ 4*S.W (6*radius j') at hi
        change |(i:ℝ) - gridSite S (radius j') a'| ≤ D*S.W (radius j')
        nlinarith) (average_meas hg) hoff
    simp only [← hIj hj'] at k
    rw [hK']
    calc _ = ∫⁻ X, g' X * (∑ a' ∈ (centres j').filter fun a' => b.In j' a' j a,
            (I j' a').indicator (fun _ => (1:ℝ≥0∞)) X) ^ 2 ∂μ :=
          lintegral_congr_ae (he.mono fun X hX => by simp only [hX]; rfl)
      _ ≤ K * ∫⁻ X, g' X ∂μ := k
      _ = _ := by rw [lintegral_congr_ae he]
  have nested := nestedModelSupply α Ω P N B h (ℤ × ℤ) b (indices δ e n) d centres I T
    (2*(1+K.toReal)) τ K.toReal q hl mI mT (by positivity) hτ.le hK0 hq hτK first
    (fun j hj a ha => (hT j a hj ha).2) second
  refine (measure_mono ?_).trans (hbound n hn₄ AxisZ (ℤ × ℤ) μ centres _ _ _ nested)
  rintro X ⟨R,hR,hc,a,ha⟩
  refine ⟨R,hR,hc,a,fun j hj => ?_⟩
  obtain ⟨h₁,h₂,h₃⟩ := ha j hj
  refine ⟨h₁,?_,fun j' hj' hd' => ?_⟩
  · rw [Boxes.first,indicator_of_mem h₂]
    exact le_rfl
  · obtain ⟨k₁,k₂⟩ := h₃ j' hj' hd'
    rw [Boxes.child,ite_eq_left k₁,indicator_of_mem k₂]
    exact le_rfl

end TetrominoDeposition.Exchange
