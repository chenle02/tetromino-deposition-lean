/-
Le Chen. The recursion for the number of near winners at one cut. For a
cut close to the age of the source the reach is a power of h. Else the slab is put just above
the cut. At a near site where no test fails, one good change makes all winners close to the
site and loses few of the other near sites. The other sites have a failed test. Book, Chapter
19, L:mix-count.
-/
module

public import TetrominoDeposition.Cell.ContactSurgeryClosure
public import TetrominoDeposition.Mix.CountTests
public import TetrominoDeposition.Mix.CountShort
public import TetrominoDeposition.Mix.CountWins
public import TetrominoDeposition.Mix.LateChange
public import TetrominoDeposition.Mix.SlabTestsTarget
public import TetrominoDeposition.Mix.TouchSurgery

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TetrominoDeposition.Mix

open Graphical (Counts Time good)
open Ages (Diagram)
open Cell (ClockField clocksOf)
open Cell.Competition (sitesIn mem_sitesIn card_sitesIn)

universe v

variable {S : Type v} [MeasurableSpace S] {X : Diagram S}

/-- One good change above the cut raises the weight of the near site i. -/
lemma count_change {T r r₀ r₁ a b : Time} {R h β W : ℝ} {x₀ x i y : ℤ} {D j : ℕ} {ω ω' : S}
    (hra : r ≤ a) (hab : a ≤ b) (hb : b ≤ r₀) (hr : r₀ ≤ r₁) (hrT : r₁ ≤ T) (hh : 1 ≤ h)
    (hβ : 10^10 * h ≤ β) (hβ' : β ≤ 2 * 10^10 * h) (hW0 : 0 ≤ W) (hW : W + 1 ≤ h) (hhR : h ≤ R)
    (hβR : β / 10^5 ≤ R) (hD : 161 * R ≤ D)
    (old : good (eClocks X ω) ∧ ∀ i, IsCadlag (sNoise X ω i))
    (new : good (swapCounts (closeSites x₀ W) a b (eClocks X ω) (eClocks X ω')) ∧
      ∀ i, IsCadlag (swapNoise (closeSites x₀ W) a b (sNoise X ω) (sNoise X ω') i))
    (reads : fieldE X (swapField X (closeSites x₀ W) a b (ω,ω')) =
        swapCounts (closeSites x₀ W) a b (eClocks X ω) (eClocks X ω') ∧
      fieldS X (swapField X (closeSites x₀ W) a b (ω,ω')) =
        swapNoise (closeSites x₀ W) a b (sNoise X ω) (sNoise X ω'))
    (r1 : SiteReads X (clocksOf X.N X.B ω))
    (r2 : SiteReads X (swapField X (closeSites x₀ W) a b (ω,ω')))
    (slab : GoodSlab X.d (eClocks X ω) (sNoise X ω) a b x₀ R W h 100 (X.speed 0)
      (β / (10^5 * (X.speed 0 + 500))))
    (path : OldPath X.d (eClocks X ω) (sNoise X ω) a b r₀ r₁ x₀ x (X.speed 0) (300 * h)
      (β / 10^5))
    (hx : |(x₀:ℝ) - i| ≤ 130 * R)
    (calm : CalmAround R r r₁ i (132 * R) (eClocks X ω) (sNoise X ω))
    (hxn : siteNear X.d (eClocks X ω) (sNoise X ω) T r₁ y h x)
    (change : ChangeWorks X a b x₀ W β ω ω') :
    winWeight X T r y h 0 0 j i (clocksOf X.N X.B ω) ≤
      hitWeight X T r y (7 * 10^10 * h) D j i (swapField X (closeSites x₀ W) a b (ω,ω')) := by
  have hrT' : r ≤ T := hra.trans (hab.trans (hb.trans (hr.trans hrT)))
  obtain ⟨c1,c2⟩ := count_wins (unit_pos X).le (mesh_le_one X) hra hab hb hr hrT hh hβ hβ' hW0 hW
    hhR hβR (speed_zero_nonneg X) old new (swap_outside hab old.1.1 new.1.1 _ _) slab path change
    hx calm hxn
  have win : swapField X (closeSites x₀ W) a b (ω,ω') ∈ winnersAt X T r y D i := by
    constructor
    · obtain ⟨z,hz⟩ := winner_exists new.1 X.d (swapNoise (closeSites x₀ W) a b (sNoise X ω)
        (sNoise X ω')) hrT' y
      refine ⟨z,(r2 T r hrT' y 0 z).2 ?_⟩
      rw [reads.1, reads.2]
      exact hz
    · intro z hz
      have hz' := (r2 T r hrT' y 0 z).1 hz
      rw [reads.1, reads.2] at hz'
      have := (c1 z hz').trans hD
      rw [abs_sub_comm] at this
      exact_mod_cast this
  have lost := lost_count X (T := T) (r := r) (x := clocksOf X.N X.B ω)
    (x' := swapField X (closeSites x₀ W) a b (ω,ω')) (y := y) (i := i) (h := h)
    (h' := 7 * 10^10 * h) (D := D) fun k hk => by
      refine (c2 k ((r1 T r hrT' y h k).1 hk)).imp (fun q => ?_) fun q => ?_
      · refine (r2 T r hrT' y _ k).2 ?_
        rw [reads.1, reads.2]
        exact q
      · exact_mod_cast q.trans hD
  refine (winWeight_le X y h j i _).trans ?_
  unfold hitWeight
  rw [indicator_of_mem win, Pi.one_apply, one_mul]
  exact pow_le_pow_left₀ zero_le lost j

/-- The tests at one radius around every site of a box. -/
lemma calm_box {om h ρ : ℝ} {r r₁ : Time} {R M K : ℝ} {n : ℕ} (hh : 1 ≤ h) (hK : 3 ≤ K)
    (h0 : 0 < om) (h1 : om < 1) (hhR : h ≤ R) (hM : 0 ≤ M) (card : 2 * M + 1 ≤ K * h ^ n)
    (hr : r ≤ r₁) (hR : (r₁:ℝ) - r ≤ 2 * R) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    Tests X om h r₁ ρ (K + K * ρ⁻¹ ^ n) (3/31/2) n fun i ω =>
      CalmAround R r r₁ i M (eClocks X ω) (sNoise X ω) := by
  have hR1 : 1 ≤ R := hh.trans hhR
  have t := calm_tests (X := X) (r := r₁) (n := n) hh hρ hK h0 h1 (sitesIn 0 M)
    (fun j => j) (fun _ => r) (fun _ => r₁) (fun _ => R) ((card_sitesIn 0 hM).trans card)
    (fun j _ => ⟨hR1,by nlinarith,hr,le_rfl,hR⟩)
  refine t.imp (ae_of_all _ fun ω k hk z hz => ?_)
  have := hk (z - k) (mem_sitesIn.2 (by push_cast; simpa using hz))
  rwa [add_sub_cancel] at this

/-- The number of choices and the weights are at most a power of the reach. -/
lemma count_size {N C M D R Y : ℝ} (j : ℕ) (hM0 : 0 ≤ M) (hD0 : 0 ≤ D) (hC : C ≤ N * (2*M+1))
    (hN : N ≤ 2 * Y) (hM : M ≤ 130 * R + 1) (hD : D ≤ 161 * R + 1) (hR : R ≤ Y) (hY : 1 ≤ Y) :
    C * ((2*D+1) * (2*D+2)^j) ≤ 526 * 326^(j+1) * Y^(j+3) := by
  have h1 : C ≤ (2 * Y) * (263 * Y) :=
    hC.trans (mul_le_mul hN (by linarith) (by positivity) (by positivity))
  have h2 : (2*D+1) * (2*D+2)^j ≤ (326 * Y) * (326 * Y)^j :=
    mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity) (by linarith) j) (by positivity)
      (by positivity)
  calc _ ≤ ((2 * Y) * (263 * Y)) * ((326 * Y) * (326 * Y)^j) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = _ := by rw [mul_pow]; ring

/-- The price of a good change and a power of the reach are paid by one exponential. -/
lemma count_number {k y V C₃ C₂ A₁ A₂ s t : ℝ} (hk : 0 ≤ k) (hV : 0 ≤ V) (hC₃ : 0 ≤ C₃)
    (hC₂ : 0 ≤ C₂) (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (ht : 0 ≤ t) (hs : s ≤ k * y)
    (hy : y ≤ V * (C₃ * Real.exp t)) : Real.exp (A₁ * t) * s ≤
      ((k + C₂) * V * C₃ + A₁ + 1 + A₂) *
        Real.exp (((k + C₂) * V * C₃ + A₁ + 1 + A₂) * t) := by
  have h0 : 0 ≤ C₂ * V * C₃ := by positivity
  have h1 : 0 ≤ k * V * C₃ := by positivity
  have e : (k + C₂) * V * C₃ = k * V * C₃ + C₂ * V * C₃ := by ring
  calc _ ≤ Real.exp (A₁ * t) * (k * (V * (C₃ * Real.exp t))) :=
        mul_le_mul_of_nonneg_left (hs.trans (mul_le_mul_of_nonneg_left hy hk)) (Real.exp_nonneg _)
    _ = (k * V * C₃) * Real.exp ((A₁+1) * t) := by
        rw [show (A₁+1) * t = A₁ * t + t by ring, Real.exp_add]; ring
    _ ≤ _ := by
        refine mul_le_mul (by linarith) (Real.exp_le_exp.2 ?_) (Real.exp_nonneg _) (by linarith)
        exact mul_le_mul_of_nonneg_right (by linarith) ht

/-- **The recursion for the number of near winners at one cut.** -/
theorem count_cut (hL : LevelTests.{v}) (ht : UniformSlabTests.{v})
    (hg : UniformGoodChange.{v}) : ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ om : ℝ, 0 < om → om < 1 → ∀ j : ℕ,
      ∃ A B D c H : ℝ, 1 ≤ A ∧ 1 ≤ B ∧ 1 ≤ D ∧ 0 < c ∧ 1 ≤ H ∧
        ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (T r : Time), r ≤ T →
          ∀ (y : ℤ) (h : ℝ), H ≤ h → winnerMoment X T r y (j+1) h ≤
            ENNReal.ofReal (A * Real.exp (A * h ^ (1-η))) * (1 + winnerMoment X T r y j (B*h)) +
              Cell.FixedCount.tail (winnerMoment X T r y (j+1)) A D c (1-om) h := by
  classical
  obtain ⟨γ₀,w₀,hγ₀,hw₀,hw₁,tests⟩ := ht
  obtain ⟨γ₁,hγ₁,change⟩ := hg
  set γ := min 1 (min γ₀ γ₁) with hγdef
  have hγ : 0 < γ := lt_min one_pos (lt_min hγ₀ hγ₁)
  have hγa : γ ≤ 1 := min_le_left _ _
  have hγb : γ ≤ γ₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hγc : γ ≤ γ₁ := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨η,B,A₁,a₁,H₁,hη,hη1,hB,hA₁,ha₁,hH₁,change⟩ := change γ hγ hγc w₀ hw₀
  refine ⟨η,hη,hη1,fun om hom hom1 j => ?_⟩
  obtain ⟨P,tests⟩ := tests γ hγ hγb om hom hom1
  obtain ⟨ρ,K,c₀,H₂,n,hρ,hK,hc₀,hH₂,tests⟩ := tests P le_rfl B A₁ a₁ hB (by linarith) ha₁
  let U : ℝ := 7*10^10
  have hU : 1 ≤ U := by norm_num [U]
  let q := P + 2
  -- the constants of the two families
  let K₁ : ℝ := (1 + 63 * U * ρ⁻¹ ^ q) * K
  let K₂ : ℝ := 265 * U + 265 * U * (1:ℝ)⁻¹ ^ q
  let K₃ : ℝ := 5 + 5 * (1:ℝ)⁻¹ ^ 1
  have hK₁ : 0 ≤ K₁ := by positivity
  have hK₂ : 0 ≤ K₂ := by positivity
  have hK₃ : 0 ≤ K₃ := by positivity
  obtain ⟨A₂,D₂,c₂,hA₂,hD₂,hc₂,fail⟩ := count_fail hL hom hom1 (ρ := min ρ 1) (K := K₁ + K₂)
    (c₀ := min c₀ (3/31/2)) (K' := K₃) (c₀' := 3/31/2) (n + q + q) 1 j q (lt_min hρ one_pos)
    (by positivity) (lt_min hc₀ (by norm_num)) hK₃ (by norm_num) hU
  obtain ⟨C₂,hC₂,short⟩ := count_short.{v} (j+1)
  obtain ⟨C₃,hC₃,poly⟩ := Cell.ContactSurgery.poly_exp ((q*(j+3) : ℕ):ℝ) (sub_pos.2 hη1)
  let A₄ : ℝ := (526 * 326^(j+1) + C₂) * U^(j+3) * C₃
  let A : ℝ := A₄ + A₁ + 1 + A₂
  have hA₄ : 0 ≤ A₄ := by positivity
  have hA : 1 ≤ A := by simp only [A]; linarith
  refine ⟨A,U,D₂,c₂,max H₁ H₂,hA,hU,hD₂,hc₂,hH₁.trans (le_max_left _ _),
    fun S _ X T r hrT y h hh => ?_⟩
  have hha : H₁ ≤ h := (le_max_left _ _).trans hh
  have hhb : H₂ ≤ h := (le_max_right _ _).trans hh
  have h1 : 1 ≤ h := hH₁.trans hha
  have h0 : 0 ≤ h := by linarith
  obtain ⟨b,W,l,hb,hb1,hl,hl',hW0,hW,supply⟩ := change S X h hha
  have hb0 : 0 < b := (Real.rpow_pos_of_pos (by linarith) _).trans_le hb
  set N : ℕ := ⌈h ^ P⌉₊ with hN
  set R : ℝ := slabReach h N l with hR
  have hl0 : (0:ℝ) ≤ l := l.coe_nonneg
  obtain ⟨sN,sR⟩ := touch_sizes (P := P) h1 hγa hb hl0 hl'
  have hN1 : 1 ≤ N := Nat.one_le_ceil_iff.2 (by positivity)
  have hRh : 2*h + 5 ≤ R := by simp only [hR, slabReach]; nlinarith [Nat.cast_nonneg (α := ℝ) N]
  have hRl : (l:ℝ) ≤ R := by
    have : (1:ℝ) * l ≤ N * l := mul_le_mul_of_nonneg_right (by exact_mod_cast hN1) hl0
    simp only [hR, slabReach]; linarith
  have hR0 : 0 ≤ R := by linarith
  have hR1 : 1 ≤ R := by linarith
  have hhR : h ≤ R := by linarith
  set Y : ℝ := U * h^q with hY
  have hh2 : (1:ℝ) ≤ h^q := one_le_pow₀ h1
  have hR' : R ≤ Y := sR
  have hY1 : 1 ≤ Y := one_le_mul_of_one_le_of_one_le hU hh2
  have hhη : 0 ≤ h ^ (1-η) := by positivity
  -- powers of the reach against the exponential
  have pay : Y^(j+3) ≤ U^(j+3) * (C₃ * Real.exp (h ^ (1-η))) := by
    have p1 := poly h h1
    rw [Real.rpow_natCast] at p1
    calc Y^(j+3) = U^(j+3) * h^(q*(j+3)) := by rw [hY, mul_pow, ← pow_mul]
      _ ≤ _ := by gcongr
  set F := winnerMoment X T r y (j+1) with hF
  set G₀ := winnerMoment X T r y j (U * h) with hG₀
  have mono := winner_mono X hrT y (j+1)
  set r₁ : Time := r + (R+1).toNNReal with hr₁
  have er₁ : (r₁:ℝ) = r + (R + 1) := by
    rw [hr₁, NNReal.coe_add, Real.coe_toNNReal _ (by linarith)]
  rcases le_or_gt r₁ T with hr₁T | hr₁T
  swap
  · -- the cut is close to the age of the source
    have hs : (T:ℝ) - r ≤ 2 * R := by
      have : (T:ℝ) < r₁ := NNReal.coe_lt_coe.2 hr₁T
      linarith
    refine le_trans ?_ le_self_add
    refine le_trans ?_ (le_mul_of_one_le_right zero_le le_self_add)
    refine (short S X T r y h R hR1 hrT hs).trans (ENNReal.ofReal_le_ofReal ?_)
    calc C₂ * R^(j+1) ≤ C₂ * Y^(j+1) := by gcongr
      _ ≤ C₂ * Y^(j+3) := by gcongr; omega
      _ ≤ C₂ * (U^(j+3) * (C₃ * Real.exp (h ^ (1-η)))) := by gcongr
      _ = (C₂ * U^(j+3) * C₃) * Real.exp (1 * h ^ (1-η)) := by rw [one_mul]; ring
      _ ≤ A * Real.exp (A * h ^ (1-η)) := by
          have : C₂ * U^(j+3) * C₃ ≤ A₄ := by
            simp only [A₄]
            have : 0 ≤ 526 * 326^(j+1) * U^(j+3) * C₃ := by positivity
            nlinarith
          gcongr
          simp only [A]; linarith
  have hrr : r ≤ r₁ := le_self_add
  have hlen : (r₁:ℝ) - r ≤ 2 * R := by linarith
  have hr0 : (0:ℝ) ≤ r := r.coe_nonneg
  have hRr : R < r₁ := by linarith
  have hWh : W + 1 ≤ h := by
    refine hW.trans ?_
    have : w₀ * b ≤ 1 := (mul_le_of_le_one_right hw₀.le hb1).trans hw₁
    nlinarith
  set r₀ : Time := r₁ - h.toNNReal with hr₀
  have er₀ : (r₀:ℝ) = r₁ - h := by
    rw [hr₀, NNReal.coe_sub (Real.toNNReal_le_iff_le_coe.2 (by linarith)), Real.coe_toNNReal _ h0]
  have low : (r:ℝ) ≤ r₀ - N * l := by
    rw [er₀, er₁]; simp only [hR, slabReach]; linarith
  have room : (N:ℝ) * l ≤ r₀ := by linarith
  have next (i : ℕ) (hi : i < N) := touch_next hi room
  choose G G1 G2 G3 using fun (i : ℕ) (x₀ : ℤ) => supply (slabTop r₀ l (i+1)) x₀
  have found := tests S X h b W l r₁ hhb hb hb1 hl hl' hW0 hW hRr G G1
    (fun i hi x₀ => by
      change X.law.real {ω | boxInput (eClocks X) (sNoise X) (closeSites x₀ (B * l))
        (slabTop r₀ l (i+1)) (slabTop r₀ l i) ω ∈ G i x₀} ≤ _
      rw [← (next i hi).1]
      exact G2 i x₀)
  -- the tests around a near site
  let M₀ : ℕ := ⌈30 * R⌉₊
  have hM₀ : (M₀:ℝ) ≤ 30 * R + 1 := (Nat.ceil_lt_add_one (by linarith)).le
  let J₀ : Finset ℤ := Finset.Icc (-(M₀:ℤ)) M₀
  have cJ : (J₀.card : ℝ) ≤ 63 * U * h^q := by
    have : J₀.card = 2 * M₀ + 1 := by
      simp only [J₀, Int.card_Icc]; omega
    rw [this]
    push_cast
    linarith
  have fam₁ := (BoxTests.fields found).around h0 hρ hK (by positivity) J₀ cJ
  have fam₂ : Tests X om h r₁ 1 K₂ (3/31/2) q fun i ω =>
      CalmAround R r r₁ i (132 * R) (eClocks X ω) (sNoise X ω) :=
    calm_box h1 (by linarith) hom hom1 hhR (by linarith) (by linarith) hrr hlen one_pos le_rfl
  have fam := Tests.and h0 hK₁ hK₂ fam₁ fam₂
  have calm₀ : Tests X om R r₁ 1 K₃ (3/31/2) 1 fun k ω =>
      RedrawTest R r r₁ (sitesIn k (R+1)) (eClocks X ω) (sNoise X ω) := by
    have t : Tests X om R r₁ 1 K₃ (3/31/2) 1 fun i ω =>
        CalmAround R r r₁ i (R+1) (eClocks X ω) (sNoise X ω) :=
      calm_box hR1 (by norm_num) hom hom1 le_rfl (by linarith) (by rw [pow_one]; linarith) hrr
        hlen one_pos le_rfl
    exact t.imp (ae_of_all _ fun ω k hk z hz =>
      hk z (mem_sitesIn.1 hz) z (Finset.mem_singleton_self z))
  obtain ⟨bad,mb,b1,b2⟩ := fail S X T r r₁ y h R _ h1 hhR hR' hrT hr₁T hlen fam calm₀
  let D₅ : ℕ := ⌈161 * R⌉₊
  let M : ℕ := ⌈130 * R⌉₊
  let Cs := touchChoices r₀ l W N M
  let E := Real.exp (-A₁ * h ^ (1 - η))
  have hE : 0 < E := Real.exp_pos _
  have mc := Cell.clocks_meas X.clocks
  let f : ℤ → ClockField → ℝ≥0∞ := winWeight X T r y h 0 0 j
  have mf : ∀ i, Measurable (f i) := fun i => winWeight_meas X T r y h 0 0 j i
  have down : ∀ i, slabTop r₀ l (i+1) ≤ slabTop r₀ l i := fun i =>
    tsub_le_tsub_left (by gcongr; omega) _
  have sw : ∀ᵐ ω ∂X.law, ∀ (i : ℕ) (x₀ : ℤ), ∀ᵐ ω' ∂X.law,
      good (swapCounts (closeSites x₀ W) (slabTop r₀ l (i+1)) (slabTop r₀ l i) (eClocks X ω)
        (eClocks X ω')) ∧ ∀ z, IsCadlag (swapNoise (closeSites x₀ W) (slabTop r₀ l (i+1))
          (slabTop r₀ l i) (sNoise X ω) (sNoise X ω') z) :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun x₀ => swaps_good X _ (down i)
  have rd : ∀ᵐ ω ∂X.law, ∀ (i : ℕ) (x₀ : ℤ), ∀ᵐ ω' ∂X.law,
      let x := swapField X (closeSites x₀ W) (slabTop r₀ l (i+1)) (slabTop r₀ l i) (ω,ω')
      (fieldE X x = swapCounts (closeSites x₀ W) (slabTop r₀ l (i+1)) (slabTop r₀ l i)
          (eClocks X ω) (eClocks X ω') ∧
        fieldS X x = swapNoise (closeSites x₀ W) (slabTop r₀ l (i+1)) (slabTop r₀ l i)
          (sNoise X ω) (sNoise X ω')) ∧ SiteReads X x :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun x₀ => by
      refine Measure.ae_ae_of_ae_prod (p := fun q : S × S =>
        let x := swapField X (closeSites x₀ W) (slabTop r₀ l (i+1)) (slabTop r₀ l i) q
        (fieldE X x = swapCounts (closeSites x₀ W) (slabTop r₀ l (i+1)) (slabTop r₀ l i)
            (eClocks X q.1) (eClocks X q.2) ∧
          fieldS X x = swapNoise (closeSites x₀ W) (slabTop r₀ l (i+1)) (slabTop r₀ l i)
            (sNoise X q.1) (sNoise X q.2)) ∧ SiteReads X x) ?_
      filter_upwards [swap_field_reads X (closeSites x₀ W) (down i),
        redraw_site_reads X (down i) (closeSites x₀ W)] with q q1 q2
      exact ⟨q1,q2⟩
  have G3' : ∀ᵐ ω ∂X.law, ∀ (i : ℕ) (x₀ : ℤ), _ := ae_all_iff.2 fun i => ae_all_iff.2 (G3 i)
  -- the sites without a failed test
  have count : ∀ z : ℤ, ENNReal.ofReal E *
      ∫⁻ ω, (bad z)ᶜ.indicator (f z) (clocksOf X.N X.B ω) ∂X.law ≤ Cs.card *
        ∫⁻ ω, hitWeight X T r y (U * h) D₅ j z (clocksOf X.N X.B ω) ∂X.law := by
    intro z
    obtain ⟨Hz,mH,H1,H2⟩ := site_swap X Cs (fun c => c.sites z) (fun c => c.low)
      (fun c => c.high) (hitWeight_meas X T r y (U * h) D₅ j z)
    refine le_trans ?_ H1
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [b1, site_reads X, fields_good X, sw, rd, G3'] with ω o1 o3 o4 o5 o6 o7
    by_cases hz : clocksOf X.N X.B ω ∈ (bad z)ᶜ
    swap
    · rw [indicator_of_notMem hz, mul_zero]
      exact zero_le
    rw [indicator_of_mem hz]
    by_cases hn : z ∈ Cell.Competition.siteSet (clocksOf X.N X.B ω) (X.physical r) (X.physical T)
      y (h / X.d)
    swap
    · change _ * winWeight X T r y h 0 0 j z _ ≤ _
      rw [winWeight_off X j hn, mul_zero]
      exact zero_le
    obtain ⟨g1,g2⟩ := o1 z hz
    obtain ⟨x,c,qx,kx,hxn⟩ := ((o3 T r hrT y h z).1 hn).up o4.1 hrr hr₁T
    have hxz : |(x:ℝ) - z| ≤ 30 * R := by
      have := g2.back (D := 0) (unit_pos X).le (mesh_le_one X) hR0 (by linarith) (by simp) le_rfl
        le_rfl (show before true r r₁ from hrr) kx
      linarith
    have hs : x - z ∈ J₀ := by
      have h2 : |(x:ℝ) - z| ≤ M₀ := hxz.trans (Nat.le_ceil _)
      have h3 : |x - z| ≤ (M₀:ℤ) := by exact_mod_cast h2
      exact Finset.mem_Icc.2 (abs_le.1 h3)
    have g3 := g1 (x - z) hs
    rw [add_sub_cancel] at g3
    obtain ⟨i,hi,x₀,hx,gs,op,ng⟩ := g3
    have hi' := next i hi
    have hx₀ : |(x₀:ℝ) - z| ≤ 130 * R := by
      have hx' : |(x₀:ℝ) - x| ≤ 100 * R := hx
      calc |(x₀:ℝ) - z| = |((x₀:ℝ) - x) + (x - z)| := by ring_nf
        _ ≤ _ := (abs_add_le _ _).trans (by linarith)
    refine H2 ω _ (mem_touchChoices (M := M) (W := W) hi (z := x₀ - z) (by push_cast; exact hx₀)
      (Nat.le_ceil _)) (down i) _ _ ?_
    have ng' : boxInput (eClocks X) (sNoise X) (closeSites x₀ (B * l)) (slabTop r₀ l (i+1))
        (slabTop r₀ l (i+1) + l) ω ∉ G i x₀ := by rw [hi'.1]; exact ng
    have e : SlabChoice.sites ⟨slabTop r₀ l (i+1),slabTop r₀ l i,x₀ - z,W⟩ z =
        closeSites x₀ W := by
      simp only [SlabChoice.sites, closeSites, add_sub_cancel]
    refine (o7 i x₀ ng').trans (measure_mono_ae ?_)
    filter_upwards [o5 i x₀, o6 i x₀] with ω' q1 q2 q3
    change ChangeWorks X _ _ x₀ W (b*l) ω ω' at q3
    rw [hi'.1] at q3
    change winWeight X T r y h 0 0 j z _ ≤ hitWeight X T r y (U * h) D₅ j z (swapField X
      (SlabChoice.sites ⟨slabTop r₀ l (i+1),slabTop r₀ l i,x₀ - z,W⟩ z) (slabTop r₀ l (i+1))
        (slabTop r₀ l i) (ω,ω'))
    rw [e]
    refine count_change (r₀ := r₀) (r₁ := r₁) (R := R) ?_ (down i) tsub_le_self tsub_le_self hr₁T
      h1 hl hl' hW0 hWh hhR ?_ (Nat.le_ceil _) o4 q1 q2.1 o3 q2.2 gs op hx₀ g2 hxn q3
    · exact NNReal.coe_le_coe.1 (low.trans hi'.2)
    · have : b * l ≤ l := mul_le_of_le_one_left hl0 hb1
      have : 0 ≤ b * l := by positivity
      linarith
  have good_part : ∑' z : ℤ, ∫⁻ ω, (bad z)ᶜ.indicator (f z) (clocksOf X.N X.B ω) ∂X.law ≤
      ENNReal.ofReal (E⁻¹ * (Cs.card * ((2*D₅+1) * (2*D₅+2)^j))) * (1 + G₀) := by
    have e1 : ∀ a : ℝ≥0∞, a = ENNReal.ofReal E⁻¹ * (ENNReal.ofReal E * a) := by
      intro a
      rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hE.le), inv_mul_cancel₀ hE.ne',
        ENNReal.ofReal_one, one_mul]
    calc _ ≤ ∑' z : ℤ, ENNReal.ofReal E⁻¹ * (Cs.card *
            ∫⁻ ω, hitWeight X T r y (U * h) D₅ j z (clocksOf X.N X.B ω) ∂X.law) :=
          tsum_le_tsum fun z => (e1 _).trans_le (mul_le_mul_right (count z) _)
      _ ≤ ENNReal.ofReal E⁻¹ * (Cs.card * (((2*D₅+1) * (2*D₅+2)^j : ℕ) * (1 + G₀))) := by
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
          exact mul_le_mul_right (mul_le_mul_right (hitWeight_sum X hrT y _ D₅ j) _) _
      _ = _ := by
          rw [ENNReal.ofReal_mul (inv_nonneg.2 hE.le), ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ENNReal.ofReal_natCast, mul_assoc, mul_assoc]
          congr 3
          rw [← ENNReal.ofReal_natCast]
          push_cast
          rfl
  -- the numbers
  have nums : E⁻¹ * (Cs.card * ((2*D₅+1) * (2*D₅+2)^j)) ≤ A * Real.exp (A * h ^ (1-η)) := by
    have c1 : (Cs.card : ℝ) ≤ N * (2*M+1) := by
      exact_mod_cast touchChoices_card r₀ l W N M
    have c2 : (M:ℝ) ≤ 130 * R + 1 := (Nat.ceil_lt_add_one (by linarith)).le
    have c4 : (D₅:ℝ) ≤ 161 * R + 1 := (Nat.ceil_lt_add_one (by linarith)).le
    have c5 : (N:ℝ) ≤ 2 * Y := by
      have : h^P ≤ Y := by
        calc h^P ≤ h^q := pow_le_pow_right₀ h1 (by omega)
          _ ≤ Y := le_mul_of_one_le_left (by positivity) hU
      linarith
    have e2 : E⁻¹ = Real.exp (A₁ * h ^ (1-η)) := by
      simp only [E]; rw [← Real.exp_neg]; congr 1; ring
    have q2 := count_size j (Nat.cast_nonneg M) (Nat.cast_nonneg D₅) c1 c5 c2 c4 hR' hY1
    rw [e2]
    exact count_number (by positivity) (by positivity) (by linarith) (by linarith) (by linarith)
      (by linarith) hhη q2 pay
  calc F h = ∑' z : ℤ, ∫⁻ ω, f z (clocksOf X.N X.B ω) ∂X.law := (winWeight_moment X hrT y h j).symm
    _ = ∑' z : ℤ, (∫⁻ ω, (bad z)ᶜ.indicator (f z) (clocksOf X.N X.B ω) ∂X.law +
          ∫⁻ ω, (bad z).indicator (f z) (clocksOf X.N X.B ω) ∂X.law) := by
        refine tsum_congr fun z => ?_
        have sp := lintegral_add_left (μ := X.law)
          (f := fun ω => (bad z)ᶜ.indicator (f z) (clocksOf X.N X.B ω))
          (((mf z).indicator (mb z).compl).comp mc)
          fun ω => (bad z).indicator (f z) (clocksOf X.N X.B ω)
        refine Eq.trans (lintegral_congr fun ω => ?_) sp
        exact (congrFun (indicator_compl_add_self (bad z) (f z)) (clocksOf X.N X.B ω)).symm
    _ = ∑' z : ℤ, ∫⁻ ω, (bad z)ᶜ.indicator (f z) (clocksOf X.N X.B ω) ∂X.law +
          ∑' z : ℤ, ∫⁻ ω, (bad z).indicator (f z) (clocksOf X.N X.B ω) ∂X.law := tsum_add
    _ ≤ _ := add_le_add (good_part.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal nums) _))
        (b2.trans (loss_mono mono (by simp only [A]; linarith) le_rfl le_rfl))

end TetrominoDeposition.Mix
