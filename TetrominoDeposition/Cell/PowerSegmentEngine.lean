/-
Le Chen. L:power-segment, the cover with the whole first scale in the exponent (Chapter 15):
the choice of the slope h and of ε, the tests at every radius 2^j r, and their probabilities C
(1+R)^C exp(−c δ^D (r + R^(1−om))). Both conjuncts of the lemma follow from this form.
-/
module

public import TetrominoDeposition.Cell.PowerSegmentTests
public import TetrominoDeposition.Cell.PowerSegmentProfile
public import TetrominoDeposition.Cell.PowerSegmentNumbers

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set

namespace TetrominoDeposition.Cell

open Graphical SpatialTest Competition

universe u

namespace Traced

/-- E:power-physical-upper on every clock space at the fraction. -/
lemma gap_data {α : unitInterval} (hα : 0 < (α:ℝ)) (hs : PriceSlopes.{u} α) :
    ∃ a₁ γ D₀ : ℝ, 0 < a₁ ∧ a₁ ≤ 1/2 ∧ 0 < γ ∧ 0 < D₀ ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (B : Ω → Bits), MarkedClocks α P N B →
        ∀ u : ℝ, |u| ≤ a₁ →
          velocity P N (marks ∘ B) u ≤ velocity P N (marks ∘ B) 0 + D₀ * |u|^(1+γ) := by
  obtain ⟨a, γ, C, p, cs, ha, hγ, hC, _, _, hX⟩ := hs
  have hd : 0 < Real.sqrt α := Real.sqrt_pos.2 hα
  have hpow : 0 < (α:ℝ)^(1+γ/2) := Real.rpow_pos_of_pos hα _
  refine ⟨min (1/2) (a / Real.sqrt α), γ, C * (α:ℝ)^(1+γ/2),
    lt_min (by norm_num) (div_pos ha hd), min_le_left _ _, hγ, by positivity, ?_⟩
  intro Ω _ P _ N B h u hu
  let X : Ages.Diagram Ω := ⟨α, hα, P, inferInstance, N, B, h⟩
  have hu' : |X.d * u| ≤ a := by
    change |Real.sqrt α * u| ≤ a
    rw [abs_mul, abs_of_pos hd]
    have := hu.trans (min_le_right _ _)
    rw [le_div_iff₀ hd] at this
    linarith
  have hb := ((hX Ω X rfl).1.2 u hu').2.2.2.1
  change velocity P N (marks ∘ B) u - velocity P N (marks ∘ B) 0 ≤ _ at hb
  linarith

/-- The slope h = h₀ δ^(1/γ) of Chapter 15. -/
lemma slope_choice {a₁ γ D₀ : ℝ} (ha₁ : 0 < a₁) (hγ : 0 < γ) (hD₀ : 0 < D₀) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ h₀ ≤ a₁ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      0 < h₀ * δ^(1/γ) ∧ h₀ * δ^(1/γ) ≤ a₁ ∧
      D₀ * (h₀ * δ^(1/γ))^(1+γ) ≤ δ * (h₀ * δ^(1/γ)) / 16 ∧
      δ * (h₀ * δ^(1/γ)) / 100 = h₀ / 100 * δ^(1 + 1/γ) := by
  have hb : 0 < (1 / (16 * D₀))^(1/γ) := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨min a₁ ((1 / (16 * D₀))^(1/γ)), lt_min ha₁ hb, min_le_left _ _, ?_⟩
  intro δ hδ hδ1
  set h₀ := min a₁ ((1 / (16 * D₀))^(1/γ)) with hh₀
  have h₀pos : 0 < h₀ := lt_min ha₁ hb
  set dq := δ^(1/γ) with hdq
  have dq0 : 0 < dq := Real.rpow_pos_of_pos hδ _
  have dq1 : dq ≤ 1 := Real.rpow_le_one hδ.le hδ1 (by positivity)
  have hpos : 0 < h₀ * dq := by positivity
  have e₁ : dq^γ = δ := by
    rw [hdq, ← Real.rpow_mul hδ.le, one_div_mul_cancel hγ.ne', Real.rpow_one]
  have e₂ : h₀^γ ≤ 1 / (16 * D₀) := by
    have := Real.rpow_le_rpow h₀pos.le (min_le_right a₁ ((1 / (16 * D₀))^(1/γ))) hγ.le
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hγ.ne', Real.rpow_one] at this
  refine ⟨hpos, ?_, ?_, ?_⟩
  · have := min_le_left a₁ ((1 / (16 * D₀))^(1/γ))
    nlinarith
  · have e₃ : (h₀ * dq)^(1+γ) = h₀ * dq * (h₀^γ * δ) := by
      rw [Real.rpow_add hpos, Real.rpow_one, Real.mul_rpow h₀pos.le dq0.le, e₁]
    rw [e₃]
    have : D₀ * h₀^γ ≤ 1 / 16 := by
      have := mul_le_mul_of_nonneg_left e₂ hD₀.le
      rwa [show D₀ * (1 / (16 * D₀)) = 1 / 16 by field_simp] at this
    have hx : 0 ≤ h₀ * dq * δ := by positivity
    calc D₀ * (h₀ * dq * (h₀^γ * δ)) = D₀ * h₀^γ * (h₀ * dq * δ) := by ring
      _ ≤ 1 / 16 * (h₀ * dq * δ) := mul_le_mul_of_nonneg_right this hx
      _ = δ * (h₀ * dq) / 16 := by ring
  · rw [Real.rpow_add hδ, Real.rpow_one]; ring

lemma pow_split {δ p₀ D : ℝ} (hδ : 0 < δ) :
    δ^(p₀ * (D+1) + p₀ * 4) = (δ^p₀)^(D+1) * (δ^p₀)^4 := by
  rw [Real.rpow_add hδ, Real.rpow_mul hδ.le, Real.rpow_mul hδ.le]
  congr 1
  exact_mod_cast Real.rpow_natCast (δ^p₀) 4

/-- The cover of the failure at the radii 2^j r, with the whole first scale
in each exponent. -/
theorem segment_engine {α : unitInterval} (hα : 0 < (α:ℝ)) (hs : PriceSlopes.{u} α)
    (hL : LocalCover.{u} α) :
    ∃ D₁ : ℝ, 0 < D₁ ∧ ∀ om : ℝ, 0 < om → om < 1 → ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧
      ∀ t r : Time, 1 ≤ r → r ≤ t → ∀ (i : ℤ) (δ : ℝ), 0 < δ → δ ≤ 1 →
      ∃ F : ℕ → Set ClockField,
        (∀ j, IsLocal (box t (C * ((2:ℝ)^j * r)).toNNReal i (C * ((2:ℝ)^j * r))) (F j)) ∧
        ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (N : Ω → Counts) (B : Ω → Bits), MarkedClocks α P N B →
          (∀ᵐ ω ∂P, Strayed (N ω) (B ω) (velocity P N (marks ∘ B) 0) t r i δ →
            ∃ j, fieldOf (N ω) (B ω) ∈ F j) ∧
          ∀ j, P.real {ω | fieldOf (N ω) (B ω) ∈ F j} ≤
            C * (1 + (2:ℝ)^j * r)^C *
              Real.exp (-(c * δ^D₁ * (r + ((2:ℝ)^j * r)^(1 - om)))) := by
  classical
  obtain ⟨V, hV⟩ := speed_exists.{u} α
  obtain ⟨a₁, γ, D₀, ha₁, ha₁', hγ, hD₀, hgap⟩ := gap_data hα hs
  obtain ⟨h₀, hh₀, hh₀a, hch⟩ := slope_choice ha₁ hγ hD₀
  obtain ⟨K, hK, hdef⟩ := scoreDeficit.{u} α hα (1/2) (by norm_num)
  have hG : 1 ≤ gainBound α (1/2) := gainBound_ge α (by norm_num)
  obtain ⟨D, hD, hP⟩ := profile_cover hL
  have hp₀ : 0 < 1 + 1/γ := by positivity
  have he₀ : 0 < h₀ / 100 := by positivity
  have he₀1 : h₀ / 100 ≤ 1 := by linarith
  refine ⟨(1 + 1/γ) * (D+1) + (1 + 1/γ) * 4, by positivity, fun om hom hom1 => ?_⟩
  obtain ⟨C₁, c₁, hC₁, hc₁, hP⟩ := hP om hom hom1
  have hepow : 0 < (h₀ / 100)^(D+1) := Real.rpow_pos_of_pos he₀ _
  let Mb := 1024 * K^4 / (h₀ / 100)^4
  let C := C₁ + 300 + Real.exp Mb
  let c := min (1/4) (min ((h₀ / 100)^2 / (128 * (gainBound α (1/2))^2)) (c₁ * (h₀ / 100)^(D+1)))
  have hMb : 0 < Real.exp Mb := Real.exp_pos _
  have hC : 1 ≤ C := by simp only [C]; linarith
  have hCC₁ : C₁ + 300 ≤ C := by simp only [C]; linarith
  have hc : 0 < c := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hc4 : c ≤ 1/4 := min_le_left _ _
  have hcG : c ≤ (h₀ / 100)^2 / (128 * (gainBound α (1/2))^2) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hcc : c ≤ c₁ * (h₀ / 100)^(D+1) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨C, c, hC, hc, ?_⟩
  intro t r hr hrt i δ hδ hδ1
  have r1 : (1:ℝ) ≤ r := by exact_mod_cast hr
  have r0 : (0:ℝ) < r := by linarith
  obtain ⟨hh, hha, hκ, hεeq⟩ := hch δ hδ hδ1
  set h := h₀ * δ^(1/γ) with hhdef
  set q := δ^(1 + 1/γ) with hqdef
  have hq0 : 0 < q := Real.rpow_pos_of_pos hδ _
  have hq1 : q ≤ 1 := Real.rpow_le_one hδ.le hδ1 hp₀.le
  set ε := h₀ / 100 * q with hεdef
  have hε : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := (mul_le_mul he₀1 hq1 hq0.le zero_le_one).trans_eq (mul_one 1)
  have hεh : ε = δ * h / 100 := hεeq.symm
  set κ := D₀ * h^(1+γ) with hκdef
  have hh1 : h ≤ 1 := by linarith only [hha, ha₁']
  have hhalf : |h| ≤ 1/2 := by rw [abs_of_pos hh]; linarith only [hha, ha₁']
  have hpow : δ^((1 + 1/γ) * (D+1) + (1 + 1/γ) * 4) = q^(D+1) * q^4 := pow_split hδ
  have hqD : 0 < q^(D+1) := Real.rpow_pos_of_pos hq0 _
  have hqD1 : q^(D+1) ≤ 1 := Real.rpow_le_one hq0.le hq1 (by linarith only [hD])
  have hq4 : q^4 ≤ 1 := pow_le_one₀ hq0.le hq1
  have hq42 : q^4 ≤ q^2 := pow_le_pow_of_le_one hq0.le hq1 (by norm_num)
  set dD := δ^((1 + 1/γ) * (D+1) + (1 + 1/γ) * 4) with hdD
  have hdD0 : 0 < dD := Real.rpow_pos_of_pos hδ _
  have hdD1 : dD ≤ q^(D+1) := by rw [hpow]; exact mul_le_of_le_one_right hqD.le hq4
  have hdD2 : dD ≤ q^2 := by
    rw [hpow]; exact (mul_le_mul hqD1 hq42 (by positivity) zero_le_one).trans_eq (one_mul _)
  have hdD4 : dD ≤ q^4 := by
    rw [hpow]; exact (mul_le_mul hqD1 le_rfl (by positivity) zero_le_one).trans_eq (one_mul _)
  have hdDle1 : dD ≤ 1 := hdD1.trans hqD1
  let k := ⌈73 * (r:ℝ)⌉₊
  have hk : 73 * (r:ℝ) ≤ k := Nat.le_ceil _
  have hk' : (k:ℝ) ≤ 73 * r + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have h4 : 4 * (k:ℝ) ≤ 296 * r := by linarith only [hk', r1]
  let A₀ : Tag → Set Time := box t (C * ((2:ℝ)^0 * r)).toNNReal i (C * ((2:ℝ)^0 * r))
  have hCr : 300 * (r:ℝ) ≤ C * ((2:ℝ)^0 * r) := by
    rw [pow_zero, one_mul]
    have : (300:ℝ) ≤ C := by linarith only [hCC₁, hC₁]
    exact mul_le_mul_of_nonneg_right this r0.le
  have hA₀ : ∀ p : Tag, p.1 ∈ Finset.Icc (i - 4*k) (i + 4*k) → Ioc (t-r) t ⊆ A₀ p := by
    intro p hp v hv
    rw [Finset.mem_Icc] at hp
    have h₁ : (i:ℝ) - 4*k ≤ p.1 := by exact_mod_cast hp.1
    have h₂ : (p.1:ℝ) ≤ i + 4*k := by exact_mod_cast hp.2
    refine ⟨?_, ?_, hv.2⟩
    · rw [abs_le]; constructor <;> linarith only [h₁, h₂, h4, hCr, r0]
    · refine lt_of_le_of_lt (tsub_le_tsub_left ?_ t) hv.1
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by linarith only [hCr, r0])]
      linarith only [hCr, r1]
  by_cases big : K * biasScale r ≤ ε * r / 2
  · obtain ⟨Gp, hGloc, hGp⟩ := hP t r hr hrt i ε hε hε1
    let T₀ := straightTest t r i k h (V 0 * r - ε * r) (r * (V 0 + κ + ε)) A₀
    let F : ℕ → Set ClockField := fun j => Gp j ∪ (if j = 0 then T₀ else ∅)
    refine ⟨F, fun j => ?_, ?_⟩
    · have hx : (0:ℝ) ≤ (2:ℝ)^j * r := by positivity
      refine ((hGloc j).mono (box_mono ?_ ?_)).union ?_
      · exact Real.toNNReal_le_toNNReal
          (mul_le_mul_of_nonneg_right (by linarith only [hCC₁]) hx)
      · rw [sub_self, abs_zero, zero_add]
        exact mul_le_mul_of_nonneg_right (by linarith only [hCC₁]) hx
      · by_cases hj : j = 0
        · subst hj
          rw [ite_eq_left rfl]
          exact straightTest_local _ _ _ _ _ _ _ _
        · rw [ite_eq_right hj]
          exact isLocal_empty _
    intro Ω _ P _ N B hmc
    have hv0 : velocity P N (marks ∘ B) 0 = V 0 := congrFun (hV Ω P N B hmc) 0
    refine ⟨?_, fun j => ?_⟩
    · filter_upwards [(depth_and_good hmc.1).2, (hGp Ω P N B hmc).1] with ω hn hcov hstr
      by_contra hno
      have hno' : ∀ j, fieldOf (N ω) (B ω) ∉ F j := fun j hj => hno ⟨j, hj⟩
      have hT : fieldOf (N ω) (B ω) ∉ T₀ := fun hx =>
        hno' 0 (Or.inr (by rw [ite_eq_left rfl]; exact hx))
      have hsr : ¬ (chain (N ω) (t-r) k i (Ioc (t-r) t) ∨
          flow realStep (N ω) (marks (B ω)) (t-r) (initialLine 0) t i < V 0 * r - ε * r ∨
          r * (V 0 + κ + ε) <
            flow realStep (N ω) (marks (B ω)) (t-r) (initialLine h) t i - h * i ∨
          r * (V 0 + κ + ε) <
            flow realStep (N ω) (marks (B ω)) (t-r) (initialLine (-h)) t i - (-h) * i) :=
        fun hbad => hT (straight_covers hn hA₀ hbad)
      simp only [not_or, not_lt] at hsr
      obtain ⟨hk₀, h0, hp, hm⟩ := hsr
      rw [hv0] at hstr
      refine not_strayed_of_runs (C₀ := 296) (κ := κ) (ε := ε) hn hδ hh hh1 hκ hεh hk₀ h4 h0 hp hm
        ?_ hstr
      intro z hz
      by_contra hc'
      rw [not_le] at hc'
      obtain ⟨J, hJ⟩ := hcov ⟨z, hz, hc'⟩
      exact hno' J (Or.inl hJ)
    · have hx1 : (1:ℝ) ≤ (2:ℝ)^j * r :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) r1
      have hxp : 0 ≤ ((2:ℝ)^j * r)^(1 - om) := Real.rpow_nonneg (by linarith only [hx1]) _
      have hpC : (1 + (2:ℝ)^j * r)^C₁ ≤ (1 + (2:ℝ)^j * r)^C :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [hx1]) (by linarith only [hCC₁])
      have hpC1 : 1 ≤ (1 + (2:ℝ)^j * r)^C := Real.one_le_rpow (by linarith only [hx1]) (by linarith only [hC])
      have hεD : ε^(D+1) = (h₀ / 100)^(D+1) * q^(D+1) := Real.mul_rpow he₀.le hq0.le
      have hexpo : c * dD * (r + ((2:ℝ)^j * r)^(1 - om)) ≤
          c₁ * ε^(D+1) * (r + ((2:ℝ)^j * r)^(1 - om)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by linarith only [r0, hxp])
        rw [hεD, ← mul_assoc]
        exact mul_le_mul hcc hdD1 hdD0.le (by positivity)
      have hGb : P.real {ω | fieldOf (N ω) (B ω) ∈ Gp j} ≤ C₁ * (1 + (2:ℝ)^j * r)^C *
          Real.exp (-(c * dD * (r + ((2:ℝ)^j * r)^(1 - om)))) := by
        refine ((hGp Ω P N B hmc).2 j).trans ?_
        gcongr
      have hE0 : 0 < Real.exp (-(c * dD * (r + ((2:ℝ)^j * r)^(1 - om)))) := Real.exp_pos _
      have hpos : 0 ≤ (1 + (2:ℝ)^j * r)^C *
          Real.exp (-(c * dD * (r + ((2:ℝ)^j * r)^(1 - om)))) := by positivity
      by_cases hj : j = 0
      · subst hj
        have hsplit : {ω | fieldOf (N ω) (B ω) ∈ F 0} ⊆
            {ω | fieldOf (N ω) (B ω) ∈ Gp 0} ∪ {ω | fieldOf (N ω) (B ω) ∈ T₀} := by
          intro ω hω
          rcases hω with g | g
          · exact .inl g
          · exact .inr (by rw [ite_eq_left rfl] at g; exact g)
        have m₁ : ∀ u ∈ ({0, h, -h} : Finset ℝ),
            0 ≤ r * velocity P N (marks ∘ B) u -
              ∫ ω, scoreFromZero N (marks ∘ B) .output u 0 r ω ∂P ∧
            r * velocity P N (marks ∘ B) u -
              ∫ ω, scoreFromZero N (marks ∘ B) .output u 0 r ω ∂P ≤ ε * r / 2 := by
          intro u hu
          have hu' : |u| ≤ 1/2 := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl | rfl
            · norm_num
            · exact hhalf
            · rwa [abs_neg]
          have := (hdef Ω P N B hmc u hu' 0 r).2
          exact ⟨this.1, this.2.trans big⟩
        have hκ' : ∀ u ∈ ({h, -h} : Finset ℝ),
            velocity P N (marks ∘ B) u ≤ velocity P N (marks ∘ B) 0 + κ := by
          intro u hu
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl
          · have := hgap Ω P N B hmc h (by rw [abs_of_pos hh]; exact hha)
            rwa [abs_of_pos hh] at this
          · have := hgap Ω P N B hmc (-h) (by rw [abs_neg, abs_of_pos hh]; exact hha)
            rwa [abs_neg, abs_of_pos hh] at this
        have hsp := straight_prob (κ := κ) hmc hα hrt hk r0 hhalf hε.le hA₀ m₁ hκ'
        rw [hv0] at hsp
        have hrr : ((2:ℝ)^0 * r)^(1 - om) ≤ r := by
          rw [pow_zero, one_mul]
          have := Real.rpow_le_rpow_of_exponent_le r1 (by linarith only [hom] : 1 - om ≤ 1)
          rwa [Real.rpow_one] at this
        have hcd : c * dD ≤ 1/4 :=
          (mul_le_mul hc4 hdDle1 hdD0.le (by norm_num)).trans_eq (mul_one _)
        have hbnd : c * dD * (r + ((2:ℝ)^0 * r)^(1 - om)) ≤ c * dD * (2 * r) :=
          mul_le_mul_of_nonneg_left (by linarith only [hrr]) (by positivity)
        have hE₁ : Real.exp (-(r:ℝ)) ≤
            Real.exp (-(c * dD * (r + ((2:ℝ)^0 * r)^(1 - om)))) := by
          refine Real.exp_le_exp.2 ?_
          have := mul_le_mul_of_nonneg_right hcd (show 0 ≤ 2 * (r:ℝ) by positivity)
          linarith only [hbnd, this, r0]
        have hG2 : 0 < (gainBound α (1/2))^2 := by positivity
        have hE₂ : Real.exp (-(min ((ε * r / 2)^2 / (1 + (r:ℝ))) (ε * r / 2)) /
            (4 * (gainBound α (1/2))^2)) ≤
            Real.exp (-(c * dD * (r + ((2:ℝ)^0 * r)^(1 - om)))) := by
          refine Real.exp_le_exp.2 ?_
          have t₁ := tail_min hε hε1 r1
          have t₂ : c * dD * (2 * r) ≤ ε^2 * r / 8 / (4 * (gainBound α (1/2))^2) := by
            have e : ε^2 * r / 8 / (4 * (gainBound α (1/2))^2) =
                (h₀ / 100)^2 / (128 * (gainBound α (1/2))^2) * q^2 * (4 * r) := by
              rw [hεdef]; field_simp; ring
            rw [e]
            have : c * dD ≤ (h₀ / 100)^2 / (128 * (gainBound α (1/2))^2) * q^2 :=
              mul_le_mul hcG hdD2 hdD0.le (by positivity)
            have h₁ := mul_le_mul_of_nonneg_right this (show 0 ≤ 2 * (r:ℝ) by positivity)
            have h₂ : 0 ≤ (h₀ / 100)^2 / (128 * (gainBound α (1/2))^2) * q^2 * r := by positivity
            linarith only [h₁, h₂]
          have t₃ : ε^2 * r / 8 / (4 * (gainBound α (1/2))^2) ≤
              min ((ε * r / 2)^2 / (1 + (r:ℝ))) (ε * r / 2) / (4 * (gainBound α (1/2))^2) :=
            div_le_div_of_nonneg_right t₁ (by positivity)
          rw [neg_div]
          exact neg_le_neg ((hbnd.trans t₂).trans t₃)
        have hT₀ : P.real {ω | fieldOf (N ω) (B ω) ∈ T₀} ≤
            7 * Real.exp (-(c * dD * (r + ((2:ℝ)^0 * r)^(1 - om)))) := by
          refine hsp.trans ?_
          calc Real.exp (-(r:ℝ)) + 3 * (2 * Real.exp
                (-(min ((ε * r / 2)^2 / (1 + (r:ℝ))) (ε * r / 2)) / (4 * (gainBound α (1/2))^2)))
              ≤ Real.exp (-(c * dD * (r + ((2:ℝ)^0 * r)^(1 - om)))) +
                3 * (2 * Real.exp (-(c * dD * (r + ((2:ℝ)^0 * r)^(1 - om))))) :=
                add_le_add hE₁ (mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hE₂ (by norm_num)) (by norm_num))
            _ = 7 * Real.exp (-(c * dD * (r + ((2:ℝ)^0 * r)^(1 - om)))) := by ring
        refine (measureReal_mono hsplit (measure_ne_top _ _)).trans
          ((measureReal_union_le _ _).trans ?_)
        have hfin : C₁ * (1 + (2:ℝ)^0 * r)^C *
            Real.exp (-(c * dD * (r + ((2:ℝ)^0 * r)^(1 - om)))) +
            7 * Real.exp (-(c * dD * (r + ((2:ℝ)^0 * r)^(1 - om)))) ≤
            C * (1 + (2:ℝ)^0 * r)^C *
              Real.exp (-(c * dD * (r + ((2:ℝ)^0 * r)^(1 - om)))) := by
          have a := mul_le_mul_of_nonneg_right hpC1 hE0.le
          have hC7 : C₁ + 7 ≤ C := by linarith only [hCC₁]
          have b := mul_le_mul_of_nonneg_right hC7 hpos
          linarith only [a, b]
        linarith only [hGb, hT₀, hfin]
      · have hset : {ω | fieldOf (N ω) (B ω) ∈ F j} = {ω | fieldOf (N ω) (B ω) ∈ Gp j} := by
          ext ω
          simp only [F, ite_eq_right hj, union_empty]
        rw [hset]
        refine hGb.trans ?_
        have : C₁ ≤ C := by linarith only [hCC₁]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right this (by positivity)) hE0.le
  · have hsmall : ε^4 * r < 1024 * K^4 :=
      bias_small hK hε r1 (by unfold biasScale at big; exact big)
    let F : ℕ → Set ClockField := fun j => if j = 0 then univ else ∅
    refine ⟨F, fun j => ?_, ?_⟩
    · by_cases hj : j = 0
      · simp only [F, ite_eq_left hj]
        exact ⟨univ, MeasurableSet.univ, preimage_univ.symm⟩
      · simp only [F, ite_eq_right hj]
        exact isLocal_empty _
    intro Ω _ P _ N B hmc
    refine ⟨Filter.Eventually.of_forall fun ω _ => ⟨0, by simp [F]⟩, fun j => ?_⟩
    by_cases hj : j = 0
    · subst hj
      refine (measureReal_mono (subset_univ _) (measure_ne_top _ _)).trans ?_
      rw [probReal_univ]
      have hrr : ((2:ℝ)^0 * r)^(1 - om) ≤ r := by
        rw [pow_zero, one_mul]
        have := Real.rpow_le_rpow_of_exponent_le r1 (by linarith only [hom] : 1 - om ≤ 1)
        rwa [Real.rpow_one] at this
      have hxp : 0 ≤ ((2:ℝ)^0 * r)^(1 - om) := Real.rpow_nonneg (by positivity) _
      have he4 : 0 < (h₀ / 100)^4 := by positivity
      have hq4r : q^4 * r < Mb := by
        simp only [Mb]
        rw [lt_div_iff₀ he4]
        have : ε^4 * r = q^4 * r * (h₀ / 100)^4 := by rw [hεdef]; ring
        linarith only [hsmall, this]
      have hle : c * dD * (r + ((2:ℝ)^0 * r)^(1 - om)) ≤ Mb := by
        have h₁ : c * dD ≤ 1/4 * q^4 := mul_le_mul hc4 hdD4 hdD0.le (by norm_num)
        have h₂ : c * dD * (r + ((2:ℝ)^0 * r)^(1 - om)) ≤ 1/4 * q^4 * (2 * r) :=
          mul_le_mul h₁ (by linarith only [hrr]) (by linarith only [r0, hxp]) (by positivity)
        have : 0 ≤ q^4 * r := by positivity
        calc c * dD * (r + ((2:ℝ)^0 * r)^(1 - om)) ≤ 1/4 * q^4 * (2 * r) := h₂
          _ = q^4 * r / 2 := by ring
          _ ≤ q^4 * r := by linarith only [this]
          _ ≤ Mb := hq4r.le
      have hE : Real.exp (-Mb) ≤ Real.exp (-(c * dD * (r + ((2:ℝ)^0 * r)^(1 - om)))) :=
        Real.exp_le_exp.2 (by linarith only [hle])
      have hpC1 : 1 ≤ (1 + (2:ℝ)^0 * r)^C :=
        Real.one_le_rpow (by rw [pow_zero, one_mul]; linarith only [r0]) (by linarith only [hC])
      have hCM : Real.exp Mb ≤ C := by simp only [C]; linarith only [hC₁]
      have h1 : (1:ℝ) = Real.exp Mb * Real.exp (-Mb) := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hCX : Real.exp Mb ≤ C * (1 + (2:ℝ)^0 * r)^C := by
        have := mul_le_mul hCM hpC1 zero_le_one (le_trans zero_le_one hC)
        rwa [mul_one] at this
      calc (1:ℝ) = Real.exp Mb * Real.exp (-Mb) := h1
        _ ≤ C * (1 + (2:ℝ)^0 * r)^C *
            Real.exp (-(c * dD * (r + ((2:ℝ)^0 * r)^(1 - om)))) :=
          mul_le_mul hCX hE (Real.exp_pos _).le (le_trans (Real.exp_pos _).le hCX)
    · have : {ω | fieldOf (N ω) (B ω) ∈ F j} = ∅ := by
        ext ω; simp [F, hj]
      rw [this, measureReal_empty]
      have : (0:ℝ) ≤ 1 + (2:ℝ)^j * r := by positivity
      positivity

end Traced

end TetrominoDeposition.Cell
