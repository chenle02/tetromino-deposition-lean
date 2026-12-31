/-
Le Chen. The expected number of near winners at one contact far from the
final age. Near sites close to the change of colour are few. At a far site with no failed test
a good slab lies on its best continuation, and one change there makes all winners of one
source close to it. The other sites have a failed test. Book, Chapter 19, L:mix-pair.
-/
module

public import TetrominoDeposition.Mix.LateChange
public import TetrominoDeposition.Mix.LateFail
public import TetrominoDeposition.Mix.SlabTestsTarget
public import TetrominoDeposition.Mix.TouchSurgery

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TetrominoDeposition.Mix

open Graphical (Counts Time good)
open Ages (Diagram)
open Cell

/-- **The displacement tests around a site**, as a family of local tests below the age r. -/
def CalmFamily.{v} : Prop :=
  ∀ om : ℝ, 0 < om → om < 1 → ∀ (U : ℝ) (q : ℕ), 1 ≤ U → ∃ (ρ K c₀ : ℝ) (n : ℕ),
    0 < ρ ∧ 0 ≤ K ∧ 0 < c₀ ∧
      ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (h R : ℝ) (r : Time), 1 ≤ h → h ≤ R →
        R ≤ U * h ^ q → R ≤ r → BoxTests X om h r ρ K c₀ n fun i ω =>
          CalmAround R (r - R.toNNReal) r i (132 * R) (eClocks X ω) (sNoise X ω)

universe v

variable {S : Type v} [MeasurableSpace S] {X : Diagram S}

/-- One good change at the far near site i gives the weight one. -/
lemma late_change {T r r₀ a b : Time} {m : ℕ} {p : ℤ} {R h β W : ℝ} {x₀ i : ℤ} {D : ℕ}
    {ω ω' : S} (hab : a ≤ b) (hb : b ≤ r₀) (hr : r₀ ≤ r) (hrT : r ≤ T) (hm : 1 ≤ m) (hh : 1 ≤ h)
    (hβ : 10^10 * h ≤ β) (hβ' : β ≤ 2 * 10^10 * h) (hW0 : 0 ≤ W) (hW : W + 1 ≤ h) (hhR : h ≤ R)
    (hβR : β / 10^5 ≤ R) (hR : (r:ℝ) - R ≤ a) (hD : 131 * R ≤ D)
    (old : good (eClocks X ω) ∧ ∀ i, IsCadlag (sNoise X ω i))
    (new : good (swapCounts (closeSites x₀ W) a b (eClocks X ω) (eClocks X ω')) ∧
      ∀ i, IsCadlag (swapNoise (closeSites x₀ W) a b (sNoise X ω) (sNoise X ω') i))
    (reads : fieldE X (swapField X (closeSites x₀ W) a b (ω,ω')) =
        swapCounts (closeSites x₀ W) a b (eClocks X ω) (eClocks X ω') ∧
      fieldS X (swapField X (closeSites x₀ W) a b (ω,ω')) =
        swapNoise (closeSites x₀ W) a b (sNoise X ω) (sNoise X ω'))
    (r1 : FieldReads X (swapField X (closeSites x₀ W) a b (ω,ω')))
    (r2 : SiteReads X (swapField X (closeSites x₀ W) a b (ω,ω')))
    (slab : GoodSlab X.d (eClocks X ω) (sNoise X ω) a b x₀ R W h 100 (X.speed 0)
      (β / (10^5 * (X.speed 0 + 500))))
    (path : OldPath X.d (eClocks X ω) (sNoise X ω) a b r₀ r x₀ i (X.speed 0) (300 * h) (β / 10^5))
    (hx : |(x₀:ℝ) - i| ≤ 100 * R)
    (calm : CalmAround R (r - R.toNNReal) r i (132 * R) (eClocks X ω) (sNoise X ω))
    (contact : PathContact X.d (eClocks X ω) (sNoise X ω) T r m (X.d * p) h)
    (hi : pathNear X.d (eClocks X ω) (sNoise X ω) T r m (X.d * p) h i)
    (far : 132 * R < |(pathCut X.d (eClocks X ω) (sNoise X ω) T r m (X.d * p) : ℝ) - i|)
    (change : ChangeWorks X a b x₀ W β ω ω') :
    1 ≤ lateWeight X T r m p (7 * 10^10 * h) D i (swapField X (closeSites x₀ W) a b (ω,ω')) := by
  obtain ⟨-,c2,c3⟩ := late_wins (unit_pos X).le (mesh_le_one X) hab hb hr hrT hh hβ hβ' hW0 hW hhR
    hβR (speed_zero_nonneg X) hR old new (swap_outside hab old.1.1 new.1.1 _ _) slab path change hx
    calm contact hi far
  have win : ∀ y : ℤ, (∀ z, siteNear X.d (swapCounts (closeSites x₀ W) a b (eClocks X ω)
      (eClocks X ω')) (swapNoise (closeSites x₀ W) a b (sNoise X ω) (sNoise X ω')) T r y 0 z →
        |(z:ℝ) - i| ≤ 131 * R) →
      swapField X (closeSites x₀ W) a b (ω,ω') ∈ winnersAt X T r y D i := by
    intro y hy
    constructor
    · obtain ⟨z,hz⟩ := winner_exists new.1 X.d (swapNoise (closeSites x₀ W) a b (sNoise X ω)
        (sNoise X ω')) hrT y
      refine ⟨z,(r2 T r hrT y 0 z).2 ?_⟩
      rw [reads.1, reads.2]
      exact hz
    · intro z hz
      have hz' := (r2 T r hrT y 0 z).1 hz
      rw [reads.1, reads.2] at hz'
      have := (hy z hz').trans hD
      rw [abs_sub_comm] at this
      exact_mod_cast this
  refine one_le_weight ((contact_iff r1 hrT hm p _).2 ?_) (c3.imp (win 0) (win m))
  rw [reads.1, reads.2]
  exact c2

/-- **The near winners at one contact far from the final age.** -/
theorem late_cut (hL : LevelTests.{v}) (ht : UniformSlabTests.{v}) (hg : UniformGoodChange.{v})
    (hQ : CalmFamily.{v}) : ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ om : ℝ, 0 < om → om < 1 →
      ∃ (P₁ : ℕ) (A B D c H : ℝ), 1 ≤ A ∧ 1 ≤ B ∧ 1 ≤ D ∧ 0 < c ∧ 1 ≤ H ∧
        ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (T r : Time), r ≤ T →
          ∀ m : ℕ, 1 ≤ m → ∀ (p : ℤ) (h : ℝ), H ≤ h → h ^ P₁ ≤ r →
            countCut X T m p h r ≤
              ENNReal.ofReal (A * Real.exp (A * h ^ (1-η))) * X.law (touches X T r m p (B * h)) +
                lateLoss X T r m p om h A D c := by
  classical
  obtain ⟨γ₀,w₀,hγ₀,hw₀,hw₁,tests⟩ := ht
  obtain ⟨γ₁,hγ₁,change⟩ := hg
  set γ := min 1 (min γ₀ γ₁) with hγdef
  have hγ : 0 < γ := lt_min one_pos (lt_min hγ₀ hγ₁)
  have hγa : γ ≤ 1 := min_le_left _ _
  have hγb : γ ≤ γ₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hγc : γ ≤ γ₁ := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨η,B,A₁,a₁,H₁,hη,hη1,hB,hA₁,ha₁,hH₁,change⟩ := change γ hγ hγc w₀ hw₀
  refine ⟨η,hη,hη1,fun om hom hom1 => ?_⟩
  obtain ⟨P,tests⟩ := tests γ hγ hγb om hom hom1
  obtain ⟨ρ,K,c₀,H₂,n,hρ,hK,hc₀,hH₂,tests⟩ := tests P le_rfl B A₁ a₁ hB (by linarith) ha₁
  let U : ℝ := 7*10^10
  have hU : 1 ≤ U := by norm_num [U]
  obtain ⟨ρ',K',c₀',n',hρ',hK',hc₀',calm⟩ := hQ om hom hom1 U (P+2) hU
  obtain ⟨A₂,D₂,c₂,hA₂,hD₂,hc₂,fail₂⟩ := family_loss hL hom hom1 n hρ hK hc₀
  obtain ⟨A₃,D₃,c₃,hA₃,hD₃,hc₃,fail₃⟩ := family_loss hL hom hom1 n' hρ' hK' hc₀'
  obtain ⟨C₃,hC₃,poly⟩ := ContactSurgery.poly_exp ((3*P+4 : ℕ):ℝ) (sub_pos.2 hη1)
  let A₄ : ℝ := (267 * U + 406 * 530 * U^2) * C₃
  let A : ℝ := A₄ + A₁ + 1 + A₂ + A₃
  have hA₄ : 0 ≤ A₄ := by positivity
  have hA : 1 ≤ A := by simp only [A]; linarith
  refine ⟨P+3,A,U,max D₂ D₃,min c₂ c₃,max (max H₁ H₂) (U+1),hA,hU,hD₂.trans (le_max_left _ _),
    lt_min hc₂ hc₃,hH₁.trans ((le_max_left _ _).trans (le_max_left _ _)),
    fun S _ X T r hrT m hm p h hh hPr => ?_⟩
  have hha : H₁ ≤ h := ((le_max_left _ _).trans (le_max_left _ _)).trans hh
  have hhb : H₂ ≤ h := ((le_max_right _ _).trans (le_max_left _ _)).trans hh
  have hhU : U + 1 ≤ h := (le_max_right _ _).trans hh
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
  have hR' : R ≤ U * h^(P+2) := sR
  have hRr : R < r := by
    have : 0 < h^(P+2) := by positivity
    calc R ≤ U * h^(P+2) := hR'
      _ < h * h^(P+2) := by gcongr; linarith
      _ = h^(P+3) := by ring
      _ ≤ r := hPr
  have hWh : W + 1 ≤ h := by
    refine hW.trans ?_
    have : w₀ * b ≤ 1 := (mul_le_of_le_one_right hw₀.le hb1).trans hw₁
    nlinarith
  set r₀ : Time := r - h.toNNReal with hr₀
  have er₀ : (r₀:ℝ) = r - h := by
    rw [hr₀, NNReal.coe_sub (Real.toNNReal_le_iff_le_coe.2 (by linarith)), Real.coe_toNNReal _ h0]
  have room : (N:ℝ) * l ≤ r₀ := by
    rw [er₀]; simp only [hR, slabReach] at hRr; linarith
  have next (i : ℕ) (hi : i < N) := touch_next hi room
  choose G G1 G2 G3 using fun (i : ℕ) (x₀ : ℤ) => supply (slabTop r₀ l (i+1)) x₀
  have found := tests S X h b W l r hhb hb hb1 hl hl' hW0 hW hRr G G1
    (fun i hi x₀ => by
      change X.law.real {ω | boxInput (eClocks X) (sNoise X) (closeSites x₀ (B * l))
        (slabTop r₀ l (i+1)) (slabTop r₀ l i) ω ∈ G i x₀} ≤ _
      rw [← (next i hi).1]
      exact G2 i x₀)
  obtain ⟨bad₂,b1,b2⟩ := fail₂ S X T r m p h _ hrT hm found
  obtain ⟨bad₃,b3,b4⟩ := fail₃ S X T r m p h _ hrT hm
    (calm S X h R r h1 (by linarith) hR' hRr.le)
  let near : ℤ → Set S := fun i => {ω | clocksOf X.N X.B ω ∈ nearField X T r m p h i}
  let k : S → ℤ := fun ω => pathCut X.d (eClocks X ω) (sNoise X ω) T r m (X.d * p)
  let D₄ : ℕ := ⌈132 * R⌉₊
  let D₅ : ℕ := ⌈131 * R⌉₊
  let Gd : ℤ → Set S := fun i => {ω | ω ∈ near i ∧ 132 * R < |(k ω:ℝ) - i| ∧ ω ∉ bad₂ i ∧
    ω ∉ bad₃ i}
  let M : ℕ := ⌈100 * R⌉₊
  let Cs := touchChoices r₀ l W N M
  let E := Real.exp (-A₁ * h ^ (1 - η))
  have hE : 0 < E := Real.exp_pos _
  let tB := X.law (touches X T r m p (U * h))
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
          (sNoise X ω) (sNoise X ω')) ∧ FieldReads X x ∧ SiteReads X x :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun x₀ => by
      refine Measure.ae_ae_of_ae_prod (p := fun q : S × S =>
        let x := swapField X (closeSites x₀ W) (slabTop r₀ l (i+1)) (slabTop r₀ l i) q
        (fieldE X x = swapCounts (closeSites x₀ W) (slabTop r₀ l (i+1)) (slabTop r₀ l i)
            (eClocks X q.1) (eClocks X q.2) ∧
          fieldS X x = swapNoise (closeSites x₀ W) (slabTop r₀ l (i+1)) (slabTop r₀ l i)
            (sNoise X q.1) (sNoise X q.2)) ∧ FieldReads X x ∧ SiteReads X x) ?_
      filter_upwards [swap_field_reads X (closeSites x₀ W) (down i),
        redraw_reads X (down i) (closeSites x₀ W), redraw_site_reads X (down i) (closeSites x₀ W)]
        with q q1 q2 q3
      exact ⟨q1,q2,q3⟩
  have G3' : ∀ᵐ ω ∂X.law, ∀ (i : ℕ) (x₀ : ℤ), _ := ae_all_iff.2 fun i => ae_all_iff.2 (G3 i)
  -- the far sites without a failed test
  have count : ∀ z : ℤ, ENNReal.ofReal E * X.law (Gd z) ≤ Cs.card *
      ∫⁻ ω, lateWeight X T r m p (U * h) D₅ z (clocksOf X.N X.B ω) ∂X.law := by
    intro z
    refine event_swap X Cs (fun c => c.sites z) (fun c => c.low) (fun c => c.high)
      (lateWeight_meas X T r m p (U * h) D₅ z) ?_
    filter_upwards [b1, b3, near_reads X, fields_good X, sw, rd, G3'] with ω o1 o2 o3 o4 o5 o6 o7
      hω
    obtain ⟨g1,g2,g3,g4⟩ := hω
    obtain ⟨hc,hn⟩ := (o3 T r hrT m hm p h z).1 g1
    obtain ⟨i,hi,x₀,hx,gs,op,ng⟩ := o1 z g3
    have hi' := next i hi
    refine ⟨_,mem_touchChoices (M := M) (W := W) hi (z := x₀ - z) (by push_cast; exact hx)
      (Nat.le_ceil _),down i,?_⟩
    have ng' : boxInput (eClocks X) (sNoise X) (closeSites x₀ (B * l)) (slabTop r₀ l (i+1))
        (slabTop r₀ l (i+1) + l) ω ∉ G i x₀ := by rw [hi'.1]; exact ng
    have e : SlabChoice.sites ⟨slabTop r₀ l (i+1),slabTop r₀ l i,x₀ - z,W⟩ z =
        closeSites x₀ W := by
      simp only [SlabChoice.sites, closeSites, add_sub_cancel]
    refine (o7 i x₀ ng').trans (measure_mono_ae ?_)
    filter_upwards [o5 i x₀, o6 i x₀] with ω' q1 q2 q3
    change ChangeWorks X _ _ x₀ W (b*l) ω ω' at q3
    rw [hi'.1] at q3
    rw [e]
    refine late_change (r₀ := r₀) (R := R) (down i) tsub_le_self tsub_le_self hrT hm h1 hl hl' hW0
      hWh (by linarith) ?_ ?_ (Nat.le_ceil _) o4 q1 q2.1 q2.2.1 q2.2.2 gs op hx
      (o2 z g4) hc hn g2 q3
    · have : b * l ≤ l := mul_le_of_le_one_left hl0 hb1
      have : 0 ≤ b * l := by positivity
      linarith
    · refine le_trans ?_ hi'.2
      rw [er₀]; simp only [hR, slabReach]; linarith
  have good_part : ∑' z : ℤ, X.law (Gd z) ≤
      ENNReal.ofReal (E⁻¹ * (Cs.card * (2 * (2 * D₅ + 1)))) * tB := by
    have e1 : ∀ z, X.law (Gd z) = ENNReal.ofReal E⁻¹ * (ENNReal.ofReal E * X.law (Gd z)) := by
      intro z
      rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hE.le), inv_mul_cancel₀ hE.ne',
        ENNReal.ofReal_one, one_mul]
    calc _ ≤ ∑' z : ℤ, ENNReal.ofReal E⁻¹ * (Cs.card *
            ∫⁻ ω, lateWeight X T r m p (U * h) D₅ z (clocksOf X.N X.B ω) ∂X.law) :=
          tsum_le_tsum fun z => (e1 z).trans_le (mul_le_mul_right (count z) _)
      _ ≤ ENNReal.ofReal E⁻¹ * (Cs.card * ((2 * (2 * D₅ + 1) : ℕ) * tB)) := by
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
          exact mul_le_mul_right (mul_le_mul_right (lateWeight_sum X hrT hm p _ D₅) _) _
      _ = _ := by
          rw [ENNReal.ofReal_mul (inv_nonneg.2 hE.le), ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ENNReal.ofReal_natCast, mul_assoc, mul_assoc]
          congr 3
          rw [← ENNReal.ofReal_natCast]
          push_cast
          rfl
  have close_part : ∑' z : ℤ, X.law {ω | ω ∈ near z ∧ |k ω - z| ≤ (D₄:ℤ)} ≤
      ENNReal.ofReal (2 * D₄ + 1) * tB := by
    refine (near_close X hrT hm p h D₄).trans (mul_le_mul' (le_of_eq ?_)
      (measure_mono (touches_le X T r m p (le_mul_of_one_le_left h0 hU))))
    rw [← ENNReal.ofReal_natCast]
    push_cast
    rfl
  have split : ∀ z : ℤ, X.law (near z) ≤ X.law {ω | ω ∈ near z ∧ |k ω - z| ≤ (D₄:ℤ)} +
      X.law (Gd z) + (X.law (near z ∩ bad₂ z) + X.law (near z ∩ bad₃ z)) := by
    intro z
    refine (measure_mono fun ω hω => ?_).trans ((measure_union_le _ _).trans
      (add_le_add (measure_union_le _ _) (measure_union_le _ _)))
    by_cases c1 : ω ∈ bad₂ z
    · exact Or.inr (Or.inl ⟨hω,c1⟩)
    by_cases c2 : ω ∈ bad₃ z
    · exact Or.inr (Or.inr ⟨hω,c2⟩)
    rcases le_or_gt |(k ω:ℝ) - z| (132 * R) with c3 | c3
    · have : |(k ω:ℝ) - z| ≤ D₄ := c3.trans (Nat.le_ceil _)
      exact Or.inl (Or.inl ⟨hω,by exact_mod_cast this⟩)
    · exact Or.inl (Or.inr ⟨hω,c3,c1,c2⟩)
  -- the numbers
  have nums : 2 * (D₄:ℝ) + 1 + E⁻¹ * (Cs.card * (2 * (2 * D₅ + 1))) ≤
      A * Real.exp (A * h ^ (1-η)) := by
    have hR0 : 0 ≤ R := by linarith
    have hh2 : (1:ℝ) ≤ h^(P+2) := one_le_pow₀ h1
    set Y := U * h^(P+2) with hY
    have hY1 : 1 ≤ Y := one_le_mul_of_one_le_of_one_le hU hh2
    have c1 : (Cs.card : ℝ) ≤ N * (2*M+1) := by
      exact_mod_cast touchChoices_card r₀ l W N M
    have c2 : (M:ℝ) ≤ 100 * R + 1 := (Nat.ceil_lt_add_one (by linarith)).le
    have c3 : (D₄:ℝ) ≤ 132 * R + 1 := (Nat.ceil_lt_add_one (by linarith)).le
    have c4 : (D₅:ℝ) ≤ 131 * R + 1 := (Nat.ceil_lt_add_one (by linarith)).le
    have hhη : 0 ≤ h ^ (1-η) := by positivity
    have e2 : E⁻¹ = Real.exp (A₁ * h ^ (1-η)) := by
      simp only [E]; rw [← Real.exp_neg]; congr 1; ring
    have e3 : 1 ≤ E⁻¹ := by rw [e2]; exact Real.one_le_exp (by positivity)
    have p1 := poly h h1
    rw [Real.rpow_natCast] at p1
    have q1 : 2 * (D₄:ℝ) + 1 ≤ 267 * U * h^(3*P+4) := by
      calc 2 * (D₄:ℝ) + 1 ≤ 267 * Y := by linarith
        _ = 267 * U * h^(P+2) := by rw [hY]; ring
        _ ≤ 267 * U * h^(3*P+4) := by gcongr <;> omega
    have q2 : (Cs.card:ℝ) * (2 * (2 * D₅ + 1)) ≤ 406 * 530 * U^2 * h^(3*P+4) := by
      calc (Cs.card:ℝ) * (2 * (2 * D₅ + 1)) ≤ (N * (2*M+1)) * (530 * Y) := by
            refine mul_le_mul c1 (by linarith) (by positivity) (by positivity)
        _ ≤ ((2 * h^P) * (203 * Y)) * (530 * Y) := by
            gcongr
            linarith
        _ = _ := by rw [hY]; ring
    calc _ ≤ E⁻¹ * (267 * U * h^(3*P+4)) + E⁻¹ * (406 * 530 * U^2 * h^(3*P+4)) := by
          refine add_le_add (q1.trans (le_mul_of_one_le_left (by positivity) e3)) ?_
          exact mul_le_mul_of_nonneg_left q2 (by positivity)
      _ = E⁻¹ * ((267 * U + 406 * 530 * U^2) * h^(3*P+4)) := by ring
      _ ≤ Real.exp (A₁ * h ^ (1-η)) * ((267 * U + 406 * 530 * U^2) *
            (C₃ * Real.exp (h ^ (1-η)))) := by rw [e2]; gcongr
      _ = A₄ * Real.exp ((A₁+1) * h ^ (1-η)) := by
          rw [show (A₁+1) * h ^ (1-η) = A₁ * h ^ (1-η) + h ^ (1-η) by ring, Real.exp_add]
          simp only [A₄]; ring
      _ ≤ _ := by gcongr <;> simp only [A] <;> linarith
  calc countCut X T m p h r = ∑' z : ℤ, X.law (near z) := (countCut_sum X hrT hm p h).symm
    _ ≤ ∑' z : ℤ, (X.law {ω | ω ∈ near z ∧ |k ω - z| ≤ (D₄:ℤ)} + X.law (Gd z) +
          (X.law (near z ∩ bad₂ z) + X.law (near z ∩ bad₃ z))) := tsum_le_tsum split
    _ = ∑' z : ℤ, X.law {ω | ω ∈ near z ∧ |k ω - z| ≤ (D₄:ℤ)} + ∑' z : ℤ, X.law (Gd z) +
          (∑' z : ℤ, X.law (near z ∩ bad₂ z) + ∑' z : ℤ, X.law (near z ∩ bad₃ z)) := by
        rw [tsum_add, tsum_add, tsum_add]
    _ ≤ (ENNReal.ofReal (2 * D₄ + 1) * tB +
          ENNReal.ofReal (E⁻¹ * (Cs.card * (2 * (2 * D₅ + 1)))) * tB) +
        (lateLoss X T r m p om h A₂ (max D₂ D₃) (min c₂ c₃) +
          lateLoss X T r m p om h A₃ (max D₂ D₃) (min c₂ c₃)) :=
        add_le_add (add_le_add close_part good_part) (add_le_add
          (b2.trans (lateLoss_mono X hrT hm p om h le_rfl (le_max_left _ _) (min_le_left _ _)))
          (b4.trans (lateLoss_mono X hrT hm p om h le_rfl (le_max_right _ _) (min_le_right _ _))))
    _ ≤ _ := by
        refine add_le_add ?_ ?_
        · rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          exact mul_le_mul_left (ENNReal.ofReal_le_ofReal nums) _
        · unfold lateLoss
          rw [← add_mul, ← ENNReal.ofReal_add (by linarith) (by linarith)]
          refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
          simp only [A]; linarith

end TetrominoDeposition.Mix
