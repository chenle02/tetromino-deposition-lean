/-
Le Chen. Count moments. One scale of the count, the crude bound of the number of pairs,
and the bound by the good centres. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.CutsCounted
public import TetrominoDeposition.Exchange.CutsGrid
public import TetrominoDeposition.Exchange.CutsPack
public import TetrominoDeposition.Exchange.CutsPower
public import TetrominoDeposition.Shells.Count.SumIndicators

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped Classical ENNReal

namespace TetrominoDeposition.Exchange.Moments

open Shells Shells.Count
open Shells.Variables (Scales indices radius)
open Cell (AxisZ)
open Graphical (Counts Time)
open Early (lg lg_power)

/-- The number of centres of a finite set with evidence and a passed test. -/
def passed (E G : Centre → Set AxisZ) (Z : Finset Centre) (X : AxisZ) : ℝ≥0∞ :=
  ((Z.filter fun z => X ∈ E z ∧ X ∈ G z).card : ℝ≥0∞)

lemma passed_meas {E G : Centre → Set AxisZ} (hE : ∀ z, MeasurableSet (E z))
    (hG : ∀ z, MeasurableSet (G z)) (Z : Finset Centre) : Measurable (passed E G Z) := by
  have : passed E G Z = fun X => ∑ z ∈ Z, (E z ∩ G z).indicator (fun _ => (1:ℝ≥0∞)) X := by
    funext X
    rw [passed,Finset.card_filter]
    push_cast
    exact Finset.sum_congr rfl fun z _ => by
      by_cases h : X ∈ E z ∧ X ∈ G z
      · rw [ite_eq_left h,indicator_of_mem h]
      · rw [ite_eq_right h,indicator_of_notMem h]
  rw [this]
  exact Finset.measurable_fun_sum _ fun z _ => measurable_const.indicator ((hE z).inter (hG z))

/-- The count of H14 at one scale, for two fixed lists. -/
lemma scale_moment.{u} {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → AxisZ} {μ : Measure AxisZ} [IsProbabilityMeasure μ] {v r B W C : ℝ} {k D : ℕ}
    {K : ℝ≥0∞} {G : Centre → Set AxisZ} (hG : ∀ z, MeasurableSet (G z))
    (hU : Count.Uniform.{u} P f μ v r B W C k D K G) (N : ℝ) (L : Lists)
    (hr : ∀ᵐ w ∂P, Reached N (f w) L.rewards) :
    ∃ E : Centre → Set AxisZ, (∀ z, MeasurableSet (E z)) ∧
      (∀ z X, RegularAxis X → (X ∈ E z ↔ Evidence v N r B W C z X L.rewards)) ∧
      ∀ Z : Finset Centre, Packed N r W D (Subtype.val : ↥Z → Centre) →
        ∫⁻ X, passed E G Z X ^ k ∂μ ≤ K := by
  let y : PUnit.{u+1} := PUnit.unit
  obtain ⟨E,hE,hM⟩ := hU PUnit.{u+1} (Measure.dirac y) N (Lists.read.{u} L) (Lists.read_meas.{u} L)
  have hy : Measurable fun X : AxisZ => (X,y) := measurable_id.prodMk measurable_const
  refine ⟨fun z => {X | (X,y) ∈ E z},fun z => (hE z).1.preimage hy,
    fun z X hX => (hE z).2 (X,y) hX,fun Z hZ => ?_⟩
  have h1 := (hM ↥Z Subtype.val hZ (fun _ _ _ _ _ _ => rfl)
    (Measure.quasiMeasurePreserving_fst.ae hr)).1 univ MeasurableSet.univ fun _ _ _ _ _ _ => rfl
  rw [measure_univ,mul_one,Measure.restrict_univ] at h1
  have hp : MeasurePreserving (fun X : AxisZ => (X,y)) μ (μ.prod (Measure.dirac y)) :=
    ⟨hy,(Measure.prod_dirac y).symm⟩
  have hm := (tally_meas (I := ↥Z) (z := Subtype.val) hG fun z => (hE z).1).pow_const k
  rw [← hp.lintegral_comp hm] at h1
  refine le_trans (le_of_eq (lintegral_congr fun X => ?_)) h1
  congr 1
  rw [passed,tally,Finset.card_filter,← Finset.sum_coe_sort Z]
  push_cast
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases h : (X,y) ∈ E z ∧ X ∈ G z
  · rw [ite_eq_left (show X ∈ {X | (X,y) ∈ E z} ∧ X ∈ G z from h),indicator_of_mem (show (X,y) ∈ E z ∩ Prod.fst ⁻¹' G z from h)]
  · rw [ite_eq_right (show ¬(X ∈ {X | (X,y) ∈ E z} ∧ X ∈ G z) from h),indicator_of_notMem (show (X,y) ∉ E z ∩ Prod.fst ⁻¹' G z from h)]

/-- The probability of an event on the second sample. -/
lemma second_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (s : Set Ω) :
    (P.prod P) {w | w.2 ∈ s} = P s := by
  have : {w : Ω × Ω | w.2 ∈ s} = (univ : Set Ω) ×ˢ s := by ext w; simp
  rw [this,Measure.prod_prod,measure_univ,one_mul]

variable {n : Counts} {b : Cell.Bits} {hor : Time} {l : Ordered.Offers} {D : ℝ}

lemma counted_time {i x : ℤ} (hc : PriceSample.countedAt n b hor hor l D i x) :
    0 ≤ i ∧ (i:ℝ) ≤ hor := by
  obtain ⟨t,h1,h2,h3,h4,-⟩ := hc
  constructor
  · have : (0:ℝ) < i+1 := h3.trans h2
    have : (0:ℤ) < i+1 := by exact_mod_cast this
    omega
  · linarith

lemma reach_nonneg : 0 ≤ PriceSample.reachVal n b hor hor l := by
  refine Real.sSup_nonneg ?_
  rintro _ ⟨-,x,-,-,-,-,-,rfl⟩
  exact abs_nonneg _

lemma steps_nonneg : 0 ≤ PriceSample.stepsVal n b hor hor l := by
  unfold PriceSample.stepsVal
  refine Real.sSup_nonneg ?_
  rintro _ ⟨-,-,-,k,-,-,-,-,-,rfl⟩
  positivity

/-- A box of pairs. -/
def pairBox (a m R : ℝ) : Finset (ℤ × ℤ) := Finset.Icc ⌈a⌉ ⌊m⌋ ×ˢ Finset.Icc (-⌊R⌋) ⌊R⌋

lemma mem_pairBox {a m R : ℝ} {q : ℤ × ℤ} :
    q ∈ pairBox a m R ↔ (a ≤ q.1 ∧ (q.1:ℝ) ≤ m) ∧ |(q.2:ℝ)| ≤ R := by
  rw [pairBox,Finset.mem_product,Finset.mem_Icc,Finset.mem_Icc,Int.ceil_le,Int.le_floor]
  refine and_congr_right fun _ => ?_
  rw [← abs_le,Int.le_floor,Int.cast_abs]

lemma pairBox_card {a m R : ℝ} (ha : 0 ≤ a) (hm : 0 ≤ m) (hR : 0 ≤ R) :
    ((pairBox a m R).card:ℝ) ≤ (m+1)*(2*R+1) := by
  rw [pairBox,Finset.card_product,Int.card_Icc,Int.card_Icc]
  push_cast
  have h1 : (((⌊m⌋+1-⌈a⌉).toNat:ℕ):ℝ) ≤ m+1 := by
    have e0 : (0:ℤ) ≤ ⌈a⌉ := Int.ceil_nonneg ha
    have e1 : (0:ℤ) ≤ ⌊m⌋ := Int.floor_nonneg.mpr hm
    have e2 : (((⌊m⌋+1-⌈a⌉).toNat:ℕ):ℤ) ≤ ⌊m⌋+1 := by omega
    have e3 : (((⌊m⌋+1-⌈a⌉).toNat:ℕ):ℝ) ≤ (⌊m⌋:ℝ)+1 := by exact_mod_cast e2
    linarith [Int.floor_le m]
  have h2 : (((⌊R⌋+1- -⌊R⌋).toNat:ℕ):ℝ) ≤ 2*R+1 := by
    have e1 : (0:ℤ) ≤ ⌊R⌋ := Int.floor_nonneg.mpr hR
    have e2 : (((⌊R⌋+1- -⌊R⌋).toNat:ℕ):ℤ) = 2*⌊R⌋+1 := by omega
    have e3 : (((⌊R⌋+1- -⌊R⌋).toNat:ℕ):ℝ) = 2*(⌊R⌋:ℝ)+1 := by exact_mod_cast e2
    linarith [Int.floor_le R]
  exact mul_le_mul h1 h2 (by positivity) (by linarith)

/-- The crude bound of the number of pairs. -/
lemma count_crude (hn : Graphical.good n) (hh : 1 ≤ (hor:ℝ)) :
    Measure.count {q : ℤ × ℤ | PriceSample.countedAt n b hor hor l D q.1 q.2} ≤
      ENNReal.ofReal (4*hor*(1+(PriceSample.reachVal n b hor hor l+
        PriceSample.stepsVal n b hor hor l))) := by
  set R := PriceSample.reachVal n b hor hor l with hR
  have h0 : 0 ≤ R := reach_nonneg
  have h1 : 0 ≤ PriceSample.stepsVal n b hor hor l := steps_nonneg
  have hs : {q : ℤ × ℤ | PriceSample.countedAt n b hor hor l D q.1 q.2} ⊆ ↑(pairBox 0 hor R) := by
    intro q hq
    have h2 := counted_time hq
    exact mem_pairBox.mpr ⟨⟨by exact_mod_cast h2.1,h2.2⟩,counted_reach hn hq⟩
  refine (measure_mono hs).trans ?_
  rw [Measure.count_apply_finset,← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal ((pairBox_card le_rfl (by linarith) h0).trans ?_)
  nlinarith [mul_nonneg (show 0 ≤ (hor:ℝ) by linarith) h1,mul_nonneg (show 0 ≤ (hor:ℝ)-1 by linarith) h0]

/-- The grid of a box at one scale. -/
def gridOf (S : Scales) (O : Finset (ℤ × ℤ)) (j : ℕ) : Finset Centre :=
  O.image fun q => centre (radius j) (S.W (radius j)) q.1 q.2

/-- Each pair with evidence at half of the scales and with fewer failed tests is
represented by a centre which counts. -/
lemma count_grid {S : Scales} {I : Finset ℕ} {O : Finset (ℤ × ℤ)} {X : AxisZ}
    {E G : ℕ → Centre → Set AxisZ} (hW : ∀ j, 0 < S.W (radius j)) {T : Set (ℤ × ℤ)}
    (hT : ∀ q ∈ T, q ∈ O)
    (hE : ∀ q ∈ T, ¬ Few I ((I.card+1)/2) fun j =>
      X ∈ E j (centre (radius j) (S.W (radius j)) q.1 q.2))
    (hG : ∀ q ∈ T, ¬ ∃ J : Finset ↥I, (I.card+1)/2 ≤ J.card ∧
      ∀ j ∈ J, X ∉ G j.val (centre (radius j.val) (S.W (radius j.val)) q.1 q.2)) :
    Measure.count T ≤ ∑ j ∈ I, ((2^j*⌈S.W (radius j)⌉.toNat:ℕ):ℝ≥0∞) *
      passed (E j) (G j) (gridOf S O j) X := by
  set A := O.filter fun q => q ∈ T with hA
  have hTA : T = ↑A := by
    ext q
    rw [hA,Finset.mem_coe,Finset.mem_filter]
    exact ⟨fun h => ⟨hT q h,h⟩,And.right⟩
  have hcast (j : ℕ) : ((2^j:ℕ):ℝ) = radius j := by push_cast; rfl
  have h := pairs_le A I (W := fun j => S.W (radius j)) hW
    (fun j => (gridOf S O j).filter fun z => X ∈ E j z ∧ X ∈ G j z) 1 (by
      intro q hq
      obtain ⟨hqO,hqT⟩ := Finset.mem_filter.mp hq
      by_contra hno
      have h0 := Finset.card_eq_zero.mp (Nat.lt_one_iff.mp (not_le.mp hno))
      refine hG q hqT ⟨(I.filter fun j =>
        X ∈ E j (centre (radius j) (S.W (radius j)) q.1 q.2)).subtype (· ∈ I),?_,?_⟩
      · rw [Finset.card_subtype,Finset.filter_filter]
        have h1 := not_lt.mp (hE q hqT)
        refine h1.trans (Finset.card_le_card fun j hj => ?_)
        rw [Finset.mem_filter] at hj ⊢
        exact ⟨hj.1,hj.2,hj.1⟩
      · intro j hj hgj
        have h2 := (Finset.mem_filter.mp (Finset.mem_subtype.mp hj)).2
        have h3 : j.val ∈ I.filter fun j => centre ((2^j:ℕ):ℝ) (S.W (radius j)) q.1 q.2 ∈
            (gridOf S O j).filter fun z => X ∈ E j z ∧ X ∈ G j z := by
          refine Finset.mem_filter.mpr ⟨j.2,?_⟩
          rw [hcast]
          exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hqO,h2,hgj⟩
        rw [h0] at h3
        exact Finset.notMem_empty _ h3)
  rw [one_mul] at h
  rw [hTA,Measure.count_apply_finset]
  calc ((A.card:ℕ):ℝ≥0∞) ≤ ((∑ j ∈ I, 2^j*⌈S.W (radius j)⌉.toNat*
        ((gridOf S O j).filter fun z => X ∈ E j z ∧ X ∈ G j z).card : ℕ):ℝ≥0∞) := by
        exact_mod_cast h
    _ = _ := by
        rw [Nat.cast_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [Nat.cast_mul]; rfl

/-! ### Large sizes -/

/-- All that is asked of the size. -/
structure Sized (S : Scales) (ζ D e Cs c J : ℝ) (n : ℕ) : Prop where
  one : (1:ℝ) ≤ n
  start : S.t₀ ≤ (n:ℝ)^(e/2)
  slack : lg ζ n^D ≤ S.B ((n:ℝ)^(e/2)) ∧ 1 ≤ S.B ((n:ℝ)^(e/2))
  room : 30*(n:ℝ)^e ≤ (n:ℝ)^(1/2:ℝ)
  hor : (n:ℝ) ≤ (n:ℝ)^(1+ζ) ∧ (n:ℝ)^(1+ζ) ≤ (n:ℝ)^(3/2:ℝ)
  box : (Cs+1)*(n:ℝ)^(1+ζ)+2*n ≤ (n:ℝ)^(4:ℝ)
  card : ((n:ℝ)^(1+ζ)+1)*(2*((Cs+1)*(n:ℝ)^(1+ζ))+1) ≤ (n:ℝ)^(4:ℝ)
  tail : Real.exp (-c*(n:ℝ)^(1+ζ)) ≤ (n:ℝ)^(-J)

lemma sized {S : Scales} {v : ℝ → ℝ} (h : S.Physical v) {ζ D e Cs c J : ℝ} (hζ : 0 < ζ)
    (hζ' : ζ < 1/2) (he : 0 < e) (he' : e ≤ 1/8) (hCs : 0 < Cs) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, Sized S ζ D e Cs c J n := by
  obtain ⟨a,ha,hB⟩ := cost_lower h
  have pow {x : ℝ} (hx : 0 < x) (y : ℝ) : ∀ᶠ n : ℕ in atTop, y ≤ (n:ℝ)^x :=
    ((tendsto_rpow_atTop hx).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop y
  have hea : 0 < e/2*S.a := mul_pos (by linarith) h.a_pos
  have hexp := ((isLittleO_exp_neg_mul_rpow_atTop hc (-J)).bound one_pos)
  filter_upwards [eventually_ge_atTop 1,pow (half_pos he) S.t₀,lg_power hζ hζ' (1/a) D hea,
    pow hea (1/a),pow (show 0 < 1/2-e by linarith) 30,pow (show (0:ℝ) < 5/2 by norm_num) (Cs+3),
    pow one_pos (4*Cs+6),tendsto_natCast_atTop_atTop.eventually hexp]
    with n h1 h2 h3 h4 h5 h6 h7 h8
  have hn : (1:ℝ) ≤ n := by exact_mod_cast h1
  have hn0 : (0:ℝ) < n := one_pos.trans_le hn
  rw [Real.rpow_one] at h7
  have hB' := hB _ h2
  rw [← Real.rpow_mul hn0.le] at hB'
  have g1 : (n:ℝ) ≤ (n:ℝ)^(1+ζ) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hn (show (1:ℝ) ≤ 1+ζ by linarith)
  have g2 : (n:ℝ)^(1+ζ) ≤ (n:ℝ)^(3/2:ℝ) := Real.rpow_le_rpow_of_exponent_le hn (by linarith)
  have g3 : (1:ℝ) ≤ (n:ℝ)^(3/2:ℝ) := Real.one_le_rpow hn (by norm_num)
  have g4 : (n:ℝ) ≤ (n:ℝ)^(3/2:ℝ) := g1.trans g2
  have g5 : (n:ℝ)^(4:ℝ) = (n:ℝ)^(5/2:ℝ)*(n:ℝ)^(3/2:ℝ) := by
    rw [← Real.rpow_add hn0]; norm_num
  have g6 : (n:ℝ)^(4:ℝ) = n*((n:ℝ)^(3/2:ℝ)*(n:ℝ)^(3/2:ℝ)) := by
    rw [← Real.rpow_add hn0]
    nth_rewrite 2 [← Real.rpow_one (n:ℝ)]
    rw [← Real.rpow_add hn0]; norm_num
  have div {y : ℝ} (hy : 1/a*y ≤ (n:ℝ)^(e/2*S.a)) : y ≤ S.B ((n:ℝ)^(e/2)) := by
    refine le_trans ?_ hB'
    rw [one_div_mul_eq_div,div_le_iff₀ ha] at hy
    linarith
  refine ⟨hn,h2,⟨div h3,div (by rw [mul_one]; exact h4)⟩,?_,⟨g1,g2⟩,?_,?_,?_⟩
  · have : (n:ℝ)^(1/2:ℝ) = (n:ℝ)^(1/2-e)*(n:ℝ)^e := by
      rw [← Real.rpow_add hn0]; congr 1; ring
    rw [this]
    exact mul_le_mul_of_nonneg_right h5 (by positivity)
  · rw [g5]
    calc _ ≤ (Cs+1)*(n:ℝ)^(3/2:ℝ)+2*(n:ℝ)^(3/2:ℝ) := by gcongr
      _ = (Cs+3)*(n:ℝ)^(3/2:ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h6 (by positivity)
  · rw [g6]
    set x := (n:ℝ)^(3/2:ℝ)
    calc _ ≤ (x+x)*(2*((Cs+1)*x)+x) := by gcongr
      _ = (4*Cs+6)*(x*x) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h7 (by positivity)
  · rw [one_mul,Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (by positivity)] at h8
    refine le_trans (Real.exp_le_exp.mpr ?_) h8
    nlinarith

end TetrominoDeposition.Exchange.Moments
