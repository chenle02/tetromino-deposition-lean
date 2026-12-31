/-
Le Chen. Proof of D9 of plan (c), for L:mix-options: the discarded mass, E:mix-69. The limits
on the gap exponent g of the two weight lemmas hold for every g that L:mix-options allows.
Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.CutOptionsTarget
import TetrominoDeposition.Exchange.PriceIdentitiesParam.SampleFacts
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

universe v

namespace TetrominoDeposition.Mix

open Ages (Diagram)
open Exchange

/-! ### The limits on g -/

lemma gap_positive {a b : ℝ} (ha : 0 < a) (hb : b < 1/2) : 0 < gapPower a b :=
  lt_min ha (by linarith)

/-- The range of g in L:mix-options lies in the ranges of the total weight, of the early cuts at
ε = ρ/8, and of the late cuts. -/
lemma gap_limits {η ρ ζ g : ℝ} (hη : 0 < η) (hρ : ρ < 1/2)
    (hg : g ∈ Icc 0 (η * min (ρ/16) (ζ/8))) :
    g ∈ Icc 0 (η / 4) ∧ g ∈ Icc 0 (min (η / 4) (η * (ρ/8) / 2)) ∧ g ∈ Icc 0 (η * ζ / 8) := by
  have h1 : g ≤ η * (ρ/16) := hg.2.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hη.le)
  have h2 : g ≤ η * (ζ/8) := hg.2.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hη.le)
  have h3 : g ≤ η / 4 := h1.trans (by nlinarith)
  exact ⟨⟨hg.1,h3⟩,⟨hg.1,le_min h3 (h1.trans_eq (by ring))⟩,⟨hg.1,h2.trans_eq (by ring)⟩⟩

/-! ### Splitting and Cauchy-Schwarz -/

section Split

variable {S : Type*} [MeasurableSpace S] {P : Measure S}

/-- Cauchy-Schwarz on one event. -/
lemma event_mass {T : S → ℝ≥0∞} (hT : Measurable T) {E : Set S} (hE : MeasurableSet E) :
    ∫⁻ ω in E, T ω ∂P ≤ lpSize P 2 T * P E ^ (1/2 : ℝ) := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq P Real.HolderConjugate.two_two hT.aemeasurable
    ((measurable_const (a := (1:ℝ≥0∞))).indicator hE).aemeasurable
  have e1 : ∫⁻ ω, (T * E.indicator fun _ => (1:ℝ≥0∞)) ω ∂P = ∫⁻ ω in E, T ω ∂P := by
    rw [← lintegral_indicator hE]
    refine lintegral_congr fun ω => ?_
    by_cases hω : ω ∈ E <;> simp [hω]
  have e2 : ∫⁻ ω, (E.indicator (fun _ => (1:ℝ≥0∞)) ω) ^ (2:ℝ) ∂P = P E := by
    rw [← lintegral_indicator_one hE]
    refine lintegral_congr fun ω => ?_
    by_cases hω : ω ∈ E <;> simp [hω]
  rw [e1,e2] at h
  exact h

/-- The discarded mass is at most the early mass, the late mass and the whole mass on E. Off E the
weight of the far cuts is zero, and Z is null at almost every cut of B. -/
lemma discard_split [SFinite P] {ν : Measure Cut} [SFinite ν] {w : Cut → S → ℝ≥0∞}
    (hw : Measurable (Function.uncurry w)) {B I J K : Set Cut} (hK : MeasurableSet K)
    (cover : ∀ o, o ∉ B → o ∈ I ∨ o ∈ J ∨ o ∈ K) {E : Set S} (hE : MeasurableSet E)
    {Z : Set (Cut × S)} (hZ : MeasurableSet Z)
    (hZ0 : ∀ᵐ o ∂ν.restrict B, P {ω | (o,ω) ∈ Z ∧ ω ∉ E} = 0)
    (far : ∀ᵐ ω ∂P, ω ∉ E → ∀ᵐ o ∂ν, o ∈ K → w o ω = 0) :
    ∫⁻ ω, ∫⁻ o in {o | o ∉ B ∨ ω ∈ E ∨ (o,ω) ∈ Z}, w o ω ∂ν ∂P ≤
      ∫⁻ ω, ∫⁻ o in I, w o ω ∂ν ∂P + ∫⁻ ω, ∫⁻ o in J, w o ω ∂ν ∂P +
        ∫⁻ ω in E, ∫⁻ o, w o ω ∂ν ∂P := by
  have mI : Measurable fun ω => ∫⁻ o in I, w o ω ∂ν := hw.lintegral_prod_left'
  have mJ : Measurable fun ω => ∫⁻ o in J, w o ω ∂ν := hw.lintegral_prod_left'
  have hm : MeasurableSet (Z ∩ {z | z.2 ∉ E}) := hZ.inter (hE.compl.preimage measurable_snd)
  have hz : ((ν.restrict B).prod P) (Z ∩ {z | z.2 ∉ E}) = 0 :=
    (Measure.measure_prod_null hm).mpr hZ0
  have hz' : ∀ᵐ ω ∂P, (ν.restrict B) {o | (o,ω) ∈ Z ∧ ω ∉ E} = 0 := by
    rw [Measure.prod_apply_symm hm,lintegral_eq_zero_iff (measurable_measure_prodMk_right hm)] at hz
    exact hz
  rw [← lintegral_indicator hE,← lintegral_add_left mI,
    ← lintegral_add_left (f := fun ω => ∫⁻ o in I, w o ω ∂ν + ∫⁻ o in J, w o ω ∂ν) (mI.add mJ)]
  refine lintegral_mono_ae ?_
  filter_upwards [hz',far] with ω h1 h2
  by_cases hω : ω ∈ E
  · rw [indicator_of_mem hω]
    exact (setLIntegral_le_lintegral _ _).trans le_add_self
  rw [indicator_of_notMem hω,add_zero]
  have k0 : ∫⁻ o in K, w o ω ∂ν = 0 := by
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    exact (ae_restrict_iff' hK).mpr (h2 hω)
  set V : Set Cut := {o | (o,ω) ∈ Z ∧ ω ∉ E} with hV
  have hVm : MeasurableSet V := measurable_prodMk_right hm
  have v0 : ∫⁻ o in V ∩ B, w o ω ∂ν = 0 := by
    refine setLIntegral_measure_zero _ _ ?_
    rwa [← Measure.restrict_apply hVm]
  have sub : {o | o ∉ B ∨ ω ∈ E ∨ (o,ω) ∈ Z} ⊆ (I ∪ J) ∪ (K ∪ (V ∩ B)) := by
    intro o ho
    by_cases hB : o ∈ B
    · exact .inr (.inr ⟨⟨(ho.resolve_left (not_not.mpr hB)).resolve_left hω,hω⟩,hB⟩)
    · rcases cover o hB with h | h | h
      exacts [.inl (.inl h),.inl (.inr h),.inr (.inl h)]
  calc _ ≤ ∫⁻ o in (I ∪ J) ∪ (K ∪ (V ∩ B)), w o ω ∂ν := lintegral_mono_set sub
    _ ≤ (∫⁻ o in I, w o ω ∂ν + ∫⁻ o in J, w o ω ∂ν) +
          (∫⁻ o in K, w o ω ∂ν + ∫⁻ o in V ∩ B, w o ω ∂ν) :=
        (lintegral_union_le _ _ _).trans
          (add_le_add (lintegral_union_le _ _ _) (lintegral_union_le _ _ _))
    _ = _ := by rw [k0,v0,add_zero,add_zero]

end Split

/-! ### The weight of the family -/

section Weight

variable {S : Type*} [MeasurableSpace S] (X : Diagram S) {hor : ℕ → ℝ} {good : Set S}

lemma weight_measurable (hG : GoodSetP X.law X.N X.B hor good) {n : ℕ} (h0 : 0 ≤ hor n)
    (l : Ordered.Offers) :
    Measurable (Function.uncurry fun (o : Cut) (ω : S) =>
      ENNReal.ofReal (stickyWeight X ((stickyFamily X hor good).sample n l) o ω)) :=
  (((D1.price_measP X.clocks hG n l h0).const_mul _).add
    (D1.meeting_measP X.clocks hG n l h0)).ennreal_ofReal

/-- Without weight there is no sticky weight. -/
lemma weight_zero {n : ℕ} {l : Ordered.Offers} {o : Cut} {ω : S}
    (h : ¬ 0 < ((stickyFamily X hor good).sample n l).weight o ω) :
    stickyWeight X ((stickyFamily X hor good).sample n l) o ω = 0 := by
  have h1 : 0 ≤ ((stickyFamily X hor good).sample n l).price o ω := D1.price_nonnegP n l o ω
  have h2 : 0 ≤ ((stickyFamily X hor good).sample n l).meeting o ω :=
    (D1.meeting_boundsP n l o ω).1
  have h3 : ((stickyFamily X hor good).sample n l).price o ω +
      ((stickyFamily X hor good).sample n l).meeting o ω ≤ 0 := not_lt.mp h
  rw [stickyWeight,show ((stickyFamily X hor good).sample n l).price o ω = 0 by linarith,
    show ((stickyFamily X hor good).sample n l).meeting o ω = 0 by linarith]
  ring

end Weight

/-! ### The powers -/

/-- The three bounds together are below one power. -/
lemma three_powers {δ c₁ M₁ M₂ : ℝ} (hδ : 0 < δ) (hc : 0 < c₁) (h1 : 0 ≤ M₁) (h2 : 0 ≤ M₂) :
    ∃ (c : ℝ) (n₀ : ℕ), 0 < c ∧ c ≤ c₁ ∧ 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      (n:ℝ) ^ (-1:ℝ) + M₂ * (n:ℝ) ^ (-δ) + M₁ * (n:ℝ) ^ (c₁/4) * ((n:ℝ) ^ (-c₁)) ^ (1/2:ℝ) ≤
        (n:ℝ) ^ (-c) := by
  set k := min (min 1 δ) (c₁/4) with hk
  have k0 : 0 < k := lt_min (lt_min one_pos hδ) (by linarith)
  have k1 : k ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have k2 : k ≤ δ := (min_le_left _ _).trans (min_le_right _ _)
  have k3 : k ≤ c₁/4 := min_le_right _ _
  have ht : Tendsto (fun n : ℕ => (n:ℝ) ^ (k/2)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  obtain ⟨n₀,h⟩ := eventually_atTop.mp (ht.eventually_ge_atTop (1 + M₂ + M₁))
  refine ⟨k/2,max n₀ 1,by linarith,by linarith,le_max_right _ _,fun n hn => ?_⟩
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
  have hn0 : (0:ℝ) < n := by linarith
  have p {x : ℝ} (hx : k ≤ x) : (n:ℝ) ^ (-x) ≤ (n:ℝ) ^ (-k) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have e : (n:ℝ) ^ (c₁/4) * ((n:ℝ) ^ (-c₁)) ^ (1/2:ℝ) = (n:ℝ) ^ (-(c₁/4)) := by
    rw [← Real.rpow_mul hn0.le,← Real.rpow_add hn0]
    congr 1
    ring
  rw [mul_assoc,e]
  calc _ ≤ (n:ℝ) ^ (-k) + M₂ * (n:ℝ) ^ (-k) + M₁ * (n:ℝ) ^ (-k) :=
        add_le_add (add_le_add (p k1) (mul_le_mul_of_nonneg_left (p k2) h2))
          (mul_le_mul_of_nonneg_left (p k3) h1)
    _ = (1 + M₂ + M₁) * (n:ℝ) ^ (-k) := by ring
    _ ≤ (n:ℝ) ^ (k/2) * (n:ℝ) ^ (-k) :=
        mul_le_mul_of_nonneg_right (h n ((le_max_left _ _).trans hn)) (Real.rpow_nonneg hn0.le _)
    _ = (n:ℝ) ^ (-(k/2)) := by
        rw [← Real.rpow_add hn0]
        congr 1
        ring

/-! ### E:mix-69 -/

/-- **E:mix-69.** For any event E of probability at most n^(-c₁) and any set Z that is null at
almost every cut of 𝓑 off E, the mean of the discarded sticky weight is at most n^(-c). Off E no
cut with weight may lie farther than n^4 from zero. The numbers c and n₀ come before the fraction,
the clocks, g, the lists, E and Z. -/
theorem options_mass (HW : UniformCutWeights.{v}) (HL : UniformLateCuts.{v}) {a b R t₀ : ℝ}
    (hR : PowerRatioWith.{v} a b R t₀) {ρ ζ c₁ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1/2) (hζ : 0 < ζ)
    (hζρ : ζ ≤ ρ) (hc₁ : 0 < c₁) :
    ∃ (c : ℝ) (n₀ : ℕ), 0 < c ∧ c ≤ c₁ ∧ 1 ≤ n₀ ∧
      ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (hor : ℕ → ℝ) (good : Set S),
        GoodSetP X.law X.N X.B hor good → ∀ A : ℝ → ℝ, ScaleFrom X t₀ A →
        ∀ n : ℕ, n₀ ≤ n → X.α * hor n = (n : ℝ) ^ (1 + ζ) →
        ∀ g ∈ Icc 0 (gapPower a b * min (ρ/16) (ζ/8)), ∀ l : Ordered.Offers,
          CutLists 4 (1/4) n (A n ^ 2) g l →
          let F := stickyFamily X hor good
          let s := F.sample n l
          let B := stickyBulk X hor n ρ
          ∀ (E : Set S) (Z : Set (Cut × S)), MeasurableSet E →
            X.law.real E ≤ (n : ℝ) ^ (-c₁) → MeasurableSet Z →
            (∀ᵐ o ∂(F.ν n).restrict B, X.law {ω | (o, ω) ∈ Z ∧ ω ∉ E} = 0) →
            (∀ᵐ ω ∂X.law, ω ∉ E → ∀ᵐ o ∂F.ν n, 0 < s.weight o ω →
              |(o.2 : ℝ)| ≤ (n : ℝ) ^ (4 : ℝ)) →
            ∫⁻ ω, stickyMass X F n s {o | o ∉ B ∨ ω ∈ E ∨ (o, ω) ∈ Z} ω ∂X.law ≤
              ENNReal.ofReal ((n : ℝ) ^ (-c)) := by
  obtain ⟨W1,W2,-⟩ := HW a b R t₀ hR 4 (by norm_num)
  obtain ⟨M₁,hM₁,W1⟩ := W1 2 (c₁/4) (by norm_num) (by linarith)
  obtain ⟨n₁,-,W1⟩ := W1 (1/4) (by norm_num)
  obtain ⟨n₂,-,W2⟩ := W2 1 (ρ/8) 1 (1/4) le_rfl (by linarith) one_pos (by norm_num)
  obtain ⟨δ,hδ,HL⟩ := HL ζ ⟨hζ,by linarith⟩
  obtain ⟨-,L⟩ := HL a b R t₀ hR 4 (by norm_num)
  obtain ⟨M₂,hM₂,L⟩ := L 1 le_rfl
  obtain ⟨n₃,-,L⟩ := L (1/4) (by norm_num)
  obtain ⟨c,n₄,hc,hcc,hn₄,hsum⟩ := three_powers (M₁ := M₁) (M₂ := M₂) hδ hc₁ (by linarith)
    (by linarith)
  refine ⟨c,max (max n₁ n₂) (max (max n₃ n₄) ⌈t₀⌉₊),hc,hcc,
    hn₄.trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))),?_⟩
  intro S _ X hor good hG A hA n hn hhor g hg l hl F s B E Z hE hPE hZ hZ0 far
  simp only [max_le_iff] at hn
  obtain ⟨⟨h1,h2⟩,⟨h3,h4⟩,h5⟩ := hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn₄.trans h4
  have hn0 : (0:ℝ) < n := by linarith
  have ht : t₀ ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast h5)
  obtain ⟨g1,g2,g3⟩ := gap_limits (gap_positive hR.1 hR.2.2.1) hρ' hg
  have lo : (n:ℝ) ≤ X.α * hor n := by
    rw [hhor]
    conv_lhs => rw [← Real.rpow_one (n:ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hi : X.α * hor n ≤ (n:ℝ) ^ (4:ℝ) := by
    rw [hhor]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hN : 0 ≤ hor n := (pos_of_mul_pos_right (hn0.trans_le lo) X.pos.le).le
  have b1 : lpSize X.law 2 (stickyMass X F n s univ) ≤ ENNReal.ofReal (M₁ * (n:ℝ) ^ (c₁/4)) :=
    W1 S X hor good hG n h1 lo hi (A n) (hA n ht) g g1 l hl
  have b2 : lpSize X.law 1 (stickyMass X F n s {o | X.α * o.1 ≤ (n:ℝ) ^ (1 - ρ/8)}) ≤
      ENNReal.ofReal ((n:ℝ) ^ (-1:ℝ)) :=
    W2 S X hor good hG n h2 lo hi (A n) (hA n ht) g g2 l hl
  have b3 : lpSize X.law 1 (stickyMass X F n s {o | F.N n / 2 ≤ o.1}) ≤
      ENNReal.ofReal (M₂ * (n:ℝ) ^ (-(δ / 1))) :=
    L S X hor good hG n h3 lo hi (A n) (hA n ht) g g3 l hl hhor
  have one (Y : S → ℝ≥0∞) : lpSize X.law 1 Y = ∫⁻ ω, Y ω ∂X.law := by simp [lpSize]
  rw [one] at b2 b3
  rw [div_one] at b3
  have hw := weight_measurable X hG hN l
  have : SFinite (F.ν n) := by
    change SFinite (cuts _ _)
    unfold cuts
    infer_instance
  have hT : Measurable (stickyMass X F n s univ) := by
    unfold stickyMass
    exact hw.lintegral_prod_left'
  have hsplit := discard_split (P := X.law) (ν := F.ν n) hw (B := B)
    (I := {o | X.α * o.1 ≤ (n:ℝ) ^ (1 - ρ/8)}) (J := {o | F.N n / 2 ≤ o.1})
    (K := {o | (n:ℝ) ^ (4:ℝ) < |(o.2:ℝ)|})
    (measurableSet_lt measurable_const (by fun_prop)) (fun o ho => by
      by_contra! h
      exact ho ⟨(not_le.mp h.1).le,(not_le.mp h.2.1).le,not_lt.mp h.2.2⟩) hE hZ hZ0
    (by
      filter_upwards [far] with ω h hω
      filter_upwards [h hω] with o ho hK
      rw [weight_zero X fun k => absurd (ho k) (not_le.mpr hK),ENNReal.ofReal_zero])
  have hE' : X.law E ≤ ENNReal.ofReal ((n:ℝ) ^ (-c₁)) := by
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal hPE
  have b4 : ∫⁻ ω in E, stickyMass X F n s univ ω ∂X.law ≤
      ENNReal.ofReal (M₁ * (n:ℝ) ^ (c₁/4) * ((n:ℝ) ^ (-c₁)) ^ (1/2:ℝ)) := by
    refine (event_mass hT hE).trans ((mul_le_mul' b1
      (ENNReal.rpow_le_rpow hE' (by norm_num))).trans_eq ?_)
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hn0.le _) (by norm_num),
      ← ENNReal.ofReal_mul (by positivity)]
  have u (ω : S) : stickyMass X F n s univ ω =
      ∫⁻ o, ENNReal.ofReal (stickyWeight X s o ω) ∂F.ν n := by
    rw [stickyMass,Measure.restrict_univ]
  simp only [u] at b4
  refine hsplit.trans ((add_le_add (add_le_add b2 b3) b4).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (hsum n h4)

end TetrominoDeposition.Mix
