/-
Le Chen. Two families of tests joined. The tests of the slab may have a
small radius; the displacement tests about their centres have the radius of the whole reach.
At every near site either a test of one of the families fails, at the cost of the recursion,
or no test fails. Book, Chapter 19, L:mix-count with E:mix-22.
-/
module

public import TetrominoDeposition.Mix.CountFamily
public import TetrominoDeposition.Mix.LateFail

@[expose] public section
noncomputable section

open MeasureTheory Function Set
open scoped ENNReal

namespace TetrominoDeposition.Mix

open Graphical (Counts Time good)
open Ages (Diagram)
open Cell (ClockField clocksOf)
open Cell.SpatialTest Cell.BoxRedraw Cell.Competition

universe v
variable {S : Type v} [MeasurableSpace S] {X : Diagram S} {om h ρ K c₀ : ℝ} {r : Time} {n : ℕ}
  {Q : ℤ → S → Prop}

/-- Tests of the paths in boxes are tests of the clock field. -/
lemma BoxTests.fields (hT : BoxTests X om h r ρ K c₀ n Q) : Tests X om h r ρ K c₀ n Q := by
  obtain ⟨ι,I,x,v,F,f1,f2,f3,f4,f5⟩ := hT
  have loc : ∀ᵐ ω ∂X.law, ∀ L, ∀ j ∈ I L, ∀ i, clocksOf X.N X.B ω ∈ boxTest X
      (closeSites i ((2 ^ L : Time) : ℝ)) (r - v j - 2 ^ L) (r - v j) (F L j i) ↔
        ω ∈ boxFails X (2 ^ L) (r - v j) (F L j) i := by
    refine ae_all_iff.2 fun L => ?_
    rw [Filter.eventually_all_finset]
    intro j _
    filter_upwards [boxFails_local X (2 ^ L) (r - v j)] with ω hω i
    exact hω i (F L j)
  refine ⟨ι,I,x,v,fun L j i => boxTest X (closeSites i ((2 ^ L : Time) : ℝ))
    (r - v j - 2 ^ L) (r - v j) (F L j i),f1,f2,fun L j i => boxTest_local X (f3 L j i),
    fun L j hj i => ?_,?_⟩
  · refine le_trans (le_of_eq (measureReal_congr ?_)) (f4 L j hj i)
    filter_upwards [loc] with ω hω
    exact hω L j hj i
  · filter_upwards [loc, f5] with ω a b k hk
    exact b k fun L j hj hb => hk L j hj ((a L j hj _).2 hb)

/-- The tests at all sites k + s with s in a finite set of polynomial size. -/
lemma Tests.around {U : ℝ} {m : ℕ} (hT : Tests X om h r ρ K c₀ n Q) (hh : 0 ≤ h) (hρ : 0 < ρ)
    (hK : 0 ≤ K) (hU : 0 ≤ U) (J : Finset ℤ) (card : (J.card : ℝ) ≤ U * h ^ m) :
    Tests X om h r ρ ((1 + U * ρ⁻¹ ^ m) * K) c₀ (n + m) fun k ω => ∀ s ∈ J, Q (k + s) ω := by
  obtain ⟨ι,I,x,v,G,h1,h2,h3,h4,h5⟩ := hT
  have big : K ≤ (1 + U * ρ⁻¹ ^ m) * K := le_mul_of_one_le_left hK (by
    have : 0 ≤ U * ρ⁻¹ ^ m := by positivity
    linarith)
  refine ⟨ι × ℤ,fun L => I L ×ˢ J,fun p => p.2 + x p.1,fun p => v p.1,fun L p => G L p.1,
    fun L p hp => h1 L p.1 (Finset.mem_product.1 hp).1,fun L => ?_,fun L p i => h3 L p.1 i,
    fun L p hp i => (h4 L p.1 (Finset.mem_product.1 hp).1 i).trans
      (mul_le_mul_of_nonneg_right big (Real.exp_nonneg _)),?_⟩
  · rcases Finset.eq_empty_or_nonempty (I L) with he | ⟨a,ha⟩
    · beta_reduce
      rw [he, Finset.empty_product, Finset.card_empty, Nat.cast_zero]
      positivity
    · have g1 : h ≤ ρ⁻¹ * 2 ^ L := by
        rw [← div_eq_inv_mul, le_div_iff₀ hρ, mul_comm]
        exact (h1 L a ha).1
      rw [Finset.card_product]
      push_cast
      calc ((I L).card : ℝ) * J.card ≤ (K * (2 ^ L) ^ n) * (U * (ρ⁻¹ * 2 ^ L) ^ m) := by
            refine mul_le_mul (h2 L) (card.trans ?_) (Nat.cast_nonneg _) (by positivity)
            gcongr
        _ = U * ρ⁻¹ ^ m * K * (2 ^ L) ^ (n + m) := by rw [mul_pow, pow_add]; ring
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            linarith
  · filter_upwards [h5] with ω a k hk s hs
    refine a (k + s) fun L j hj hG => hk L (j,s) (Finset.mem_product.2 ⟨hj,hs⟩) ?_
    rwa [← add_assoc]

/-- The tail of the recursion grows with its constants. -/
lemma loss_mono {F : ℝ → ℝ≥0∞} (hF : Monotone F) {β A A' D D' c c' : ℝ}
    (hA : A ≤ A') (hD : D ≤ D') (hc : c' ≤ c) :
    Cell.FixedCount.tail F A D c β h ≤ Cell.FixedCount.tail F A' D' c' β h := by
  unfold Cell.FixedCount.tail
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal hA) (tsum_le_tsum fun l => ?_)
  have hl : D * 2 ^ l ≤ D' * 2 ^ l := mul_le_mul_of_nonneg_right hD (by positivity)
  by_cases h1 : h ≤ D * 2 ^ l
  · rw [ite_eq_left h1, ite_eq_left (h1.trans hl)]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) (hF hl)
    have : (0:ℝ) ≤ (2:ℝ) ^ ((l:ℝ) * β) := by positivity
    nlinarith
  · rw [ite_eq_right h1]
    exact zero_le

lemma loss_add {F : ℝ → ℝ≥0∞} (hF : Monotone F) {β A A' D D' c c' : ℝ} (hA : 0 ≤ A)
    (hA' : 0 ≤ A') : Cell.FixedCount.tail F A D c β h + Cell.FixedCount.tail F A' D' c' β h ≤
      Cell.FixedCount.tail F (A + A') (max D D') (min c c') β h := by
  refine (add_le_add (loss_mono hF le_rfl (le_max_left D D') (min_le_left c c'))
    (loss_mono hF le_rfl (le_max_right D D') (min_le_right c c'))).trans (le_of_eq ?_)
  unfold Cell.FixedCount.tail
  rw [← add_mul, ← ENNReal.ofReal_add hA hA']

lemma term_le {ι : Type*} (I : ℕ → Finset ι) (φ : ℕ → ι → ℝ≥0∞) {L : ℕ} {a : ι} (ha : a ∈ I L) :
    φ L a ≤ ∑' L, ∑ a ∈ I L, φ L a :=
  (Finset.single_le_sum (f := φ L) (fun _ _ => zero_le) ha).trans
    (le_tsum (fun L => ∑ a ∈ I L, φ L a) L)

lemma sum_out {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (I : ℕ → Finset ι)
    {φ : ℕ → ι → ℤ → Ω → ℝ≥0∞} (hφ : ∀ L a i, Measurable (φ L a i)) :
    ∑' i : ℤ, ∫⁻ ω, ∑' L, ∑ a ∈ I L, φ L a i ω ∂μ =
      ∑' L, ∑ a ∈ I L, ∑' i : ℤ, ∫⁻ ω, φ L a i ω ∂μ := by
  have e : ∀ i : ℤ, ∫⁻ ω, ∑' L, ∑ a ∈ I L, φ L a i ω ∂μ =
      ∑' L, ∑ a ∈ I L, ∫⁻ ω, φ L a i ω ∂μ := by
    intro i
    rw [lintegral_tsum (f := fun L ω => ∑ a ∈ I L, φ L a i ω) fun L =>
      (Finset.measurable_fun_sum _ fun a _ => hφ L a i).aemeasurable]
    exact tsum_congr fun L => lintegral_finsetSum _ fun a _ => hφ L a i
  rw [tsum_congr e, tsum_comm]
  exact tsum_congr fun L => Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable

/-- **The failed tests at all near sites.** The displacement tests of the radius R cover the part
of the clocks between the ages r and r₁. -/
theorem count_fail (hL : LevelTests.{v}) (h0 : 0 < om) (h1 : om < 1) (n n' j q : ℕ) {K' c₀' U₀ : ℝ}
    (hρ : 0 < ρ) (hK : 0 ≤ K) (hc₀ : 0 < c₀) (hK' : 0 ≤ K') (hc₀' : 0 < c₀') (hU₀ : 1 ≤ U₀) :
    ∃ A D c : ℝ, 1 ≤ A ∧ 1 ≤ D ∧ 0 < c ∧
      ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (T r r₁ : Time) (y : ℤ) (h R : ℝ)
        (Q : ℤ → S → Prop), 1 ≤ h → h ≤ R → R ≤ U₀ * h ^ q → r ≤ T → r₁ ≤ T →
        (r₁:ℝ) - r ≤ 2 * R → Tests X om h r₁ ρ K c₀ n Q →
        Tests X om R r₁ 1 K' c₀' n' (fun k ω => RedrawTest R r r₁ (sitesIn k (R + 1))
          (eClocks X ω) (sNoise X ω)) →
        ∃ bad : ℤ → Set ClockField, (∀ i, MeasurableSet (bad i)) ∧
          (∀ᵐ ω ∂X.law, ∀ i, clocksOf X.N X.B ω ∉ bad i → Q i ω) ∧
          ∑' i : ℤ, ∫⁻ ω, (bad i).indicator (winWeight X T r y h 0 0 j i)
              (clocksOf X.N X.B ω) ∂X.law ≤
            Cell.FixedCount.tail (winnerMoment X T r y (j+1)) A D c (1 - om) h := by
  classical
  set B₁ : ℝ := max 1 (U₀ * ρ⁻¹ ^ q) with hB₁
  obtain ⟨A₂,D₂,c₂,hA₂,hD₂,hc₂,cost₂⟩ := family_cost hL h0 h1 n j (q+1) hρ hK hc₀ (by omega)
    (le_max_left 1 (U₀ * ρ⁻¹ ^ q))
  set K₃ : ℝ := (1 + K * 2 ^ (n+1)) * K' with hK₃
  have hK30 : 0 ≤ K₃ := by positivity
  obtain ⟨A₃,D₃,c₃,hA₃,hD₃,hc₃,cost₃⟩ := family_cost hL h0 h1 (n+1+n') j 1 one_pos hK30 hc₀'
    le_rfl (le_refl (1:ℝ))
  refine ⟨A₂ + A₃,max D₂ D₃,min c₂ c₃,by linarith,hD₂.trans (le_max_left _ _),lt_min hc₂ hc₃,?_⟩
  intro S _ X T r r₁ y h R Q hh hhR hRU hrT hr₁ hlen hT hC
  obtain ⟨ι,I,x,v,G,f1,f2,f3,f4,f5⟩ := hT
  obtain ⟨ι',I',x',v',G',g1,g2,g3,g4,g5⟩ := hC
  have hR1 : 1 ≤ R := hh.trans hhR
  obtain ⟨N,hN,hN'⟩ := exists_nat_pow_near hR1 one_lt_two
  let P : Finset ((_ : ℕ) × ι) :=
    (Finset.range (N+1)).sigma fun L => if (2:ℝ) ^ L < R then I L else ∅
  let I₃ : ℕ → Finset (((_ : ℕ) × ι) × ι') := fun l => P ×ˢ I' l
  have memP : ∀ {L : ℕ} {a : ι}, a ∈ I L → (2:ℝ) ^ L < R → (⟨L,a⟩ : (_ : ℕ) × ι) ∈ P := by
    intro L a ha hL
    refine Finset.mem_sigma.2 ⟨Finset.mem_range.2 ?_,by rw [ite_eq_left hL]; exact ha⟩
    exact (pow_lt_pow_iff_right₀ one_lt_two).1 (hL.trans hN')
  have cardP : (P.card : ℝ) ≤ K * 2 ^ (n+1) * R ^ (n+1) := by
    rw [Finset.card_sigma]
    push_cast
    calc _ ≤ ∑ L ∈ Finset.range (N+1), K * ((2:ℝ) ^ L) ^ n := by
          refine Finset.sum_le_sum fun L _ => ?_
          split_ifs
          · exact f2 L
          · rw [Finset.card_empty, Nat.cast_zero]; positivity
      _ ≤ K * ((2:ℝ) ^ (N+1)) ^ (n+1) := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (sum_radii n (N+1)) hK
      _ ≤ K * (2 * R) ^ (n+1) := by
          gcongr
          rw [pow_succ]; linarith
      _ = _ := by rw [mul_pow]; ring
  let calmBad : ℤ → Set ClockField := fun k => ⋃ l, ⋃ a ∈ I' l, G' l a (k + x' a)
  have mCalm : ∀ k, MeasurableSet (calmBad k) := fun k => MeasurableSet.iUnion fun l =>
    Finset.measurableSet_biUnion _ fun a _ => (g3 l a _).measurableSet
  let Q₂ : ℕ → ι → ℤ → Set ClockField := fun L a i =>
    if (2:ℝ) ^ L < R then (calmBad (i + x a))ᶜ else univ
  have mQ₂ : ∀ L a i, MeasurableSet (Q₂ L a i) := by
    intro L a i
    change MeasurableSet (if (2:ℝ) ^ L < R then (calmBad (i + x a))ᶜ else univ)
    split_ifs
    · exact (mCalm _).compl
    · exact MeasurableSet.univ
  let x₃ : ((_ : ℕ) × ι) × ι' → ℤ := fun p => x p.1.2 + x' p.2
  let G₃ : ℕ → ((_ : ℕ) × ι) × ι' → ℤ → Set ClockField := fun l p => G' l p.2
  let bad₂ : ℤ → Set ClockField := fun i => ⋃ L, ⋃ a ∈ I L, G L a (i + x a)
  let bad₃ : ℤ → Set ClockField := fun i => ⋃ l, ⋃ p ∈ I₃ l, G₃ l p (i + x₃ p)
  have m₂ : ∀ i, MeasurableSet (bad₂ i) := fun i => MeasurableSet.iUnion fun L =>
    Finset.measurableSet_biUnion _ fun a _ => (f3 L a _).measurableSet
  have m₃ : ∀ i, MeasurableSet (bad₃ i) := fun i => MeasurableSet.iUnion fun L =>
    Finset.measurableSet_biUnion _ fun a _ => (g3 L a.2 _).measurableSet
  have mono := winner_mono X hrT y (j+1)
  have mc := Cell.clocks_meas X.clocks
  -- the hypotheses on the first family
  have reach₂ : ∀ L, ∀ a ∈ I L, R ≤ B₁ * (2 ^ L) ^ (q+1) := by
    intro L a ha
    -- the bound of the reach by a power of the radius
    have g : h ≤ ρ⁻¹ * 2 ^ L := by
      rw [← div_eq_inv_mul, le_div_iff₀ hρ, mul_comm]
      exact (f1 L a ha).1
    have one : (1:ℝ) ≤ 2 ^ L := one_le_pow₀ one_le_two
    calc R ≤ U₀ * h ^ q := hRU
      _ ≤ U₀ * (ρ⁻¹ * 2 ^ L) ^ q := by gcongr
      _ = U₀ * ρ⁻¹ ^ q * (2 ^ L) ^ q := by rw [mul_pow]; ring
      _ ≤ B₁ * (2 ^ L) ^ (q+1) := by
          refine mul_le_mul (le_max_right _ _) (pow_le_pow_right₀ one (by omega)) (by positivity)
            (by positivity)
  have calm₂ : ∀ L, ∀ a ∈ I L, ∀ i : ℤ, ∀ᵐ ω ∂X.law, clocksOf X.N X.B ω ∈ Q₂ L a i →
      ∀ J : ℕ, r ≤ r₁ - v a → 2 * ((levelRad L J : Time) : ℝ) < ((r₁ - v a : Time) : ℝ) - r →
        RedrawTest R r (r₁ - v a) (sitesIn (i + x a) (((levelRad L J : Time) : ℝ) + 1))
          (eClocks X ω) (sNoise X ω) := by
    -- a box of small radius lies where the paths are calm
    intro L a ha i
    filter_upwards [g5] with ω hω hq J hrb hJ
    have h2 : ((r₁ - v a : Time) : ℝ) ≤ r₁ := NNReal.coe_le_coe.2 tsub_le_self
    have h3 : (2:ℝ) ^ L ≤ (levelRad L J : Time) := by
      rw [levelRad_coe]; exact pow_le_pow_right₀ one_le_two (by omega)
    have h4 : (2:ℝ) ^ L < R := by linarith
    change _ ∈ (if (2:ℝ) ^ L < R then (calmBad (i + x a))ᶜ else univ) at hq
    rw [ite_eq_left h4] at hq
    have t := hω (i + x a) fun l a' ha' hG =>
      hq (mem_iUnion.2 ⟨l,mem_iUnion₂.2 ⟨a',ha',hG⟩⟩)
    intro z hz t' ht
    refine t z (mem_sitesIn.2 ((mem_sitesIn.1 hz).trans (by linarith))) t' ⟨ht.1,?_⟩
    exact ht.2.trans tsub_le_self
  -- the hypotheses on the second family
  have reach₃ : ∀ l, ∀ p ∈ I₃ l, 1 * h ≤ 2 ^ l ∧ R ≤ 1 * (2 ^ l) ^ 1 := by
    intro l p hp
    obtain ⟨-,hp2⟩ := Finset.mem_product.1 hp
    have := (g1 l p.2 hp2).1
    rw [one_mul] at this ⊢
    rw [pow_one, one_mul]
    exact ⟨hhR.trans this,this⟩
  have card₃ : ∀ l, ((I₃ l).card : ℝ) ≤ K₃ * (2 ^ l) ^ (n+1+n') := by
    intro l
    rcases Finset.eq_empty_or_nonempty (I' l) with he | ⟨a,ha⟩
    · have : I₃ l = ∅ := by simp only [I₃, he, Finset.product_empty]
      rw [this, Finset.card_empty, Nat.cast_zero]
      positivity
    · have g : R ≤ 2 ^ l := by simpa using (g1 l a ha).1
      have : ((I₃ l).card : ℝ) = P.card * (I' l).card := by
        rw [Finset.card_product]; push_cast; rfl
      rw [this]
      calc _ ≤ (K * 2 ^ (n+1) * R ^ (n+1)) * (K' * (2 ^ l) ^ n') :=
            mul_le_mul cardP (g2 l) (Nat.cast_nonneg _) (by positivity)
        _ ≤ (K * 2 ^ (n+1) * (2 ^ l) ^ (n+1)) * (K' * (2 ^ l) ^ n') := by gcongr
        _ = (K * 2 ^ (n+1)) * K' * (2 ^ l) ^ (n+1+n') := by rw [pow_add _ (n+1) n']; ring
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [hK₃, add_mul, one_mul]
            linarith
  have prob₃ : ∀ l, ∀ p ∈ I₃ l, ∀ i, X.law.real {ω | clocksOf X.N X.B ω ∈ G₃ l p i} ≤
      K₃ * Real.exp (-c₀' * (2:ℝ) ^ ((l:ℝ) * (1 - om))) := by
    intro l p hp i
    refine (g4 l p.2 (Finset.mem_product.1 hp).2 i).trans
      (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _))
    rw [hK₃]
    refine le_mul_of_one_le_left hK' ?_
    have : 0 ≤ K * 2 ^ (n+1) := by positivity
    linarith
  have calm₃ : ∀ l, ∀ p ∈ I₃ l, ∀ i : ℤ, ∀ᵐ ω ∂X.law,
      clocksOf X.N X.B ω ∈ (univ : Set ClockField) →
      ∀ J : ℕ, r ≤ r₁ - v' p.2 →
        2 * ((levelRad l J : Time) : ℝ) < ((r₁ - v' p.2 : Time) : ℝ) - r →
        RedrawTest R r (r₁ - v' p.2) (sitesIn (i + x₃ p) (((levelRad l J : Time) : ℝ) + 1))
          (eClocks X ω) (sNoise X ω) := by
    intro l p hp i
    refine ae_of_all _ fun ω _ J hrb hJ => absurd hJ (not_lt.2 ?_)
    have h2 : ((r₁ - v' p.2 : Time) : ℝ) ≤ r₁ := NNReal.coe_le_coe.2 tsub_le_self
    have h3 : (2:ℝ) ^ l ≤ (levelRad l J : Time) := by
      rw [levelRad_coe]; exact pow_le_pow_right₀ one_le_two (by omega)
    have h4 : R ≤ 2 ^ l := by simpa using (g1 l p.2 (Finset.mem_product.1 hp).2).1
    linarith
  -- the two costs
  have b₂ := cost₂ S X T r r₁ y h R ι I x v G Q₂ hrT hr₁ (fun L a ha => ⟨(f1 L a ha).1,
    reach₂ L a ha⟩) f2 f3 f4 mQ₂ calm₂
  have b₃ := cost₃ S X T r r₁ y h R _ I₃ x₃ (fun p => v' p.2) G₃ (fun _ _ _ => univ) hrT hr₁
    reach₃ card₃ (fun l p i => g3 l p.2 i) prob₃ (fun _ _ _ => MeasurableSet.univ) calm₃
  refine ⟨fun i => bad₂ i ∪ bad₃ i,fun i => (m₂ i).union (m₃ i),?_,?_⟩
  · filter_upwards [f5] with ω hω i hi
    exact hω i fun L a ha hG => hi (Or.inl (mem_iUnion.2 ⟨L,mem_iUnion₂.2 ⟨a,ha,hG⟩⟩))
  · let φ : ℕ → ι → ℤ → S → ℝ≥0∞ := fun L a i ω => (G L a (i + x a) ∩ Q₂ L a i).indicator
      (winWeight X T r y h 0 0 j i) (clocksOf X.N X.B ω)
    let ψ : ℕ → ((_ : ℕ) × ι) × ι' → ℤ → S → ℝ≥0∞ := fun l p i ω =>
      (G₃ l p (i + x₃ p) ∩ univ).indicator (winWeight X T r y h 0 0 j i) (clocksOf X.N X.B ω)
    have mφ : ∀ L a i, Measurable (φ L a i) := fun L a i =>
      ((winWeight_meas X T r y h 0 0 j i).indicator
        ((f3 L a _).measurableSet.inter (mQ₂ L a i))).comp mc
    have mψ : ∀ l p i, Measurable (ψ l p i) := fun l p i =>
      ((winWeight_meas X T r y h 0 0 j i).indicator
        ((g3 l p.2 _).measurableSet.inter MeasurableSet.univ)).comp mc
    have point : ∀ i ω, (bad₂ i ∪ bad₃ i).indicator (winWeight X T r y h 0 0 j i)
        (clocksOf X.N X.B ω) ≤ ∑' L, ∑ a ∈ I L, φ L a i ω + ∑' l, ∑ p ∈ I₃ l, ψ l p i ω := by
      intro i ω
      by_cases hb : clocksOf X.N X.B ω ∈ bad₂ i ∪ bad₃ i
      · rw [indicator_of_mem hb]
        by_cases h3 : clocksOf X.N X.B ω ∈ bad₃ i
        · obtain ⟨l,hl⟩ := mem_iUnion.1 h3
          obtain ⟨p,hp,hG⟩ := mem_iUnion₂.1 hl
          refine le_trans (le_of_eq ?_) ((term_le I₃ (fun l p => ψ l p i ω) hp).trans le_add_self)
          exact (indicator_of_mem (s := G₃ l p (i + x₃ p) ∩ univ) ⟨hG,mem_univ _⟩ _).symm
        · obtain ⟨L,hL⟩ := mem_iUnion.1 (hb.resolve_right h3)
          obtain ⟨a,ha,hG⟩ := mem_iUnion₂.1 hL
          refine le_trans (le_of_eq ?_) ((term_le I (fun L a => φ L a i ω) ha).trans le_self_add)
          refine (indicator_of_mem (s := G L a (i + x a) ∩ Q₂ L a i) ⟨hG,?_⟩ _).symm
          change _ ∈ (if (2:ℝ) ^ L < R then (calmBad (i + x a))ᶜ else univ)
          split_ifs with hs
          · intro hc
            obtain ⟨l,hl⟩ := mem_iUnion.1 hc
            obtain ⟨a',ha',hG'⟩ := mem_iUnion₂.1 hl
            refine h3 (mem_iUnion.2 ⟨l,mem_iUnion₂.2 ⟨(⟨L,a⟩,a'),
              Finset.mem_product.2 ⟨memP ha hs,ha'⟩,?_⟩⟩)
            change _ ∈ G' l a' (i + (x a + x' a'))
            rwa [← add_assoc]
          · exact mem_univ _
      · rw [indicator_of_notMem hb]
        exact zero_le
    calc _ ≤ ∑' i : ℤ, ∫⁻ ω, (∑' L, ∑ a ∈ I L, φ L a i ω + ∑' l, ∑ p ∈ I₃ l, ψ l p i ω) ∂X.law :=
          tsum_le_tsum fun i => lintegral_mono (point i)
      _ = ∑' i : ℤ, ∫⁻ ω, ∑' L, ∑ a ∈ I L, φ L a i ω ∂X.law +
            ∑' i : ℤ, ∫⁻ ω, ∑' l, ∑ p ∈ I₃ l, ψ l p i ω ∂X.law := by
          rw [← tsum_add]
          refine tsum_congr fun i => lintegral_add_left ?_ _
          exact Measurable.tsum fun L => Finset.measurable_fun_sum _ fun a _ => mφ L a i
      _ ≤ _ := by
          rw [sum_out X.law I mφ, sum_out X.law I₃ mψ]
          exact (add_le_add b₂ b₃).trans (loss_add mono (by linarith) (by linarith))

end TetrominoDeposition.Mix
