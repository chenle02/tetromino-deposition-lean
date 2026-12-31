/-
Le Chen. Chapter 20. A localized estimate retaining the first scale in every exponent.
Adapt the slope and scale choices of Cell/PowerSegmentEngine to the square score.
-/
module

public import TetrominoDeposition.Sh.Tests.SegmentProfile
public import TetrominoDeposition.Sh.Tests.Segment
public import TetrominoDeposition.Sh.Anchor.Closure

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.AnchorTest

open Graphical
open Cell (Window initialWindow moveWindow)

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

open Cell Cell.SpatialTest
open Cell.Traced (slope_choice pow_split)

theorem segment_engine (hT : TestInputs.{u})
    (hL : AnchorSpatial.{u}) :
    ∃ D₁ : ℝ, 0 < D₁ ∧ ∀ om : ℝ, 0 < om → om < 1 → ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧
      ∀ t r : Time, 1 ≤ r → r ≤ t → ∀ (i : ℤ) (δ : ℝ), 0 < δ → δ ≤ 1 →
      ∃ F : ℕ → Set ClockField,
        (∀ j, IsLocal (box t (C * ((2:ℝ)^j * r)).toNNReal i (C * ((2:ℝ)^j * r))) (F j)) ∧
        ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (N : Ω → Counts), Clocks P N →
          (∀ᵐ ω ∂P, segmentFailure (N ω) (anchorSpeed P N 0) t r i δ →
            ∃ j, fieldOf (N ω) full ∈ F j) ∧
          ∀ j, P.real {ω | fieldOf (N ω) full ∈ F j} ≤
            C * (1 + (2:ℝ)^j * r)^C *
              Real.exp (-(c * δ^D₁ * (r + ((2:ℝ)^j * r)^(1 - om)))) := by
  classical
  obtain ⟨a,γ,D₀,_,V,ha,hγ,hD₀,_,hV,hs,_⟩ := hT.strict.2
  let a₁ := min (4*a) (1/2)
  have ha₁ : 0 < a₁ := lt_min (by positivity) (by norm_num)
  have ha₁' : a₁ ≤ 1/2 := min_le_right _ _
  have hv : ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → anchorSpeed P N = V :=
    fun Ω _ P _ N hn => (hV Ω P N hn).1
  obtain ⟨K,d,hK,hd,_,hB⟩ := bounds hT hv
  obtain ⟨h₀,hh₀,hh₀a,hch⟩ := slope_choice ha₁ hγ hD₀
  obtain ⟨D,hD,hP⟩ := profile_cover hL
  have hp₀ : 0 < 1 + 1/γ := by positivity
  have he₀ : 0 < h₀ / 100 := by positivity
  have he₀1 : h₀ / 100 ≤ 1 := by linarith
  refine ⟨(1 + 1/γ) * (D+1) + (1 + 1/γ) * 4, by positivity, fun om hom hom1 => ?_⟩
  obtain ⟨C₁,c₁,hC₁,hc₁,hP⟩ := hP om hom hom1
  let C := C₁ + 300 + 3*K
  let c := min (d*(h₀/100)^2/2) (c₁*(h₀/100)^(D+1))
  have hC : 1 ≤ C := by unfold C; linarith
  have hCC₁ : C₁ + 300 ≤ C := by unfold C; linarith
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  have hcc : c ≤ c₁ * (h₀ / 100)^(D+1) := min_le_right _ _
  refine ⟨C,c,hC,hc,?_⟩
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
  have er : t-(t-r) = r := tsub_tsub_cancel_of_le hrt
  let U := ({0,h,-h} : Finset ℝ)
  have hu : ∀ u ∈ U, |u| ≤ 1/2 := by
    intro u hu
    simp only [U,Finset.mem_insert,Finset.mem_singleton] at hu
    rcases hu with rfl|rfl|rfl
    · norm_num
    · exact hhalf
    · rwa [abs_neg]
  obtain ⟨T₀,hTloc,hgood,hpr⟩ := group_test hB r1 hε hε1 (tsub_le_self : t-r ≤ t)
    (by rw [er]) {i} U hu k hk (A:=A₀) (by simpa only [Finset.mem_singleton,forall_eq] using hA₀)
  have hprice : c*dD*(r+(r:ℝ)^(1-om)) ≤ d*ε^2*r := by
    have e : r + (r:ℝ)^(1-om) ≤ 2*r := by
      linarith only [Real.rpow_le_self_of_one_le r1 (show 1-om ≤ 1 by linarith)]
    have hcd : c ≤ d*(h₀/100)^2/2 := min_le_left _ _
    calc
      _ ≤ d*(h₀/100)^2/2*q^2*(2*r) := by gcongr
      _ = d*ε^2*r := by rw [hεdef]; ring
  obtain ⟨Gp, hGloc, hGp⟩ := hP t r hr hrt i ε hε hε1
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
        exact hTloc
      · rw [ite_eq_right hj]
        exact isLocal_empty _
  intro Ω _ P _ N hmc
  have hv0 : anchorSpeed P N 0 = V 0 := congrFun (hv Ω P N hmc) 0
  refine ⟨?_, fun j => ?_⟩
  · filter_upwards [(depth_and_good hmc).2, (hGp Ω P N hmc).1] with ω hn hcov hstr
    by_contra hno
    have hno' : ∀ j, fieldOf (N ω) full ∉ F j := fun j hj => hno ⟨j, hj⟩
    have hT : fieldOf (N ω) full ∉ T₀ := fun hx =>
      hno' 0 (Or.inr (by rw [ite_eq_left rfl]; exact hx))
    have htest := hgood _ hn hT i (Finset.mem_singleton_self _)
    rw [er] at htest
    have hflat := htest 0 (by simp [U])
    have hupp : ∀ u ∈ ({h,-h} : Finset ℝ),
        Sh.score 1 (N ω) full i ⟨(t-r,t),tsub_le_self⟩ .output u ≤ r * (V 0 + κ + ε) := by
      intro u hu
      have he : |u| = h := by
        simp only [Finset.mem_insert,Finset.mem_singleton] at hu
        rcases hu with rfl|rfl <;> simp [abs_of_pos hh]
      have hv' : V u - V 0 ≤ κ := by
        have hh' := (hs.2.2 u (by rwa [he]) (by rw [he]; exact hha.trans (min_le_left _ _))).2
        rwa [he] at hh'
      have hup := (abs_le.mp (htest u (Finset.mem_insert_of_mem hu)).2).2
      rw [← straight_eq hn tsub_le_self]
      linarith only [hup,mul_le_mul_of_nonneg_left hv' r0.le]
    rw [hv0] at hstr
    refine segment_of_straight Anchor.pathAgreement pathMaxima scoreMaxima wordLaw hn
      hδ hh hh1 hκ hεh (R:=296*r) ?_ (hupp h (by simp)) (hupp (-h) (by simp)) ?_ hstr
    · dsimp only
      rw [← straight_eq hn tsub_le_self]
      refine ⟨by linarith only [(abs_le.mp hflat.2).1],?_⟩
      exact (flat_short hn tsub_le_self hflat.1).trans (by linarith only [h4,Nat.cast_nonneg (α:=ℝ) k])
    · intro z hz
      by_contra hc'
      obtain ⟨J,hJ⟩ := hcov ⟨z,hz,not_le.mp hc'⟩
      exact hno' J (Or.inl hJ)
  · have hx1 : (1:ℝ) ≤ (2:ℝ)^j * r :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) r1
    have hxp : 0 ≤ ((2:ℝ)^j * r)^(1 - om) := Real.rpow_nonneg (by linarith only [hx1]) _
    have hpC : (1 + (2:ℝ)^j * r)^C₁ ≤ (1 + (2:ℝ)^j * r)^C :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hx1]) (by linarith only [hCC₁])
    have hεD : ε^(D+1) = (h₀ / 100)^(D+1) * q^(D+1) := Real.mul_rpow he₀.le hq0.le
    have hexpo : c * dD * (r + ((2:ℝ)^j * r)^(1 - om)) ≤
        c₁ * ε^(D+1) * (r + ((2:ℝ)^j * r)^(1 - om)) := by
      refine mul_le_mul_of_nonneg_right ?_ (by linarith only [r0, hxp])
      rw [hεD, ← mul_assoc]
      exact mul_le_mul hcc hdD1 hdD0.le (by positivity)
    have hGb : P.real {ω | fieldOf (N ω) full ∈ Gp j} ≤ C₁ * (1 + (2:ℝ)^j * r)^C *
        Real.exp (-(c * dD * (r + ((2:ℝ)^j * r)^(1 - om)))) := by
      refine ((hGp Ω P N hmc).2 j).trans ?_
      gcongr
    by_cases hj : j = 0
    · subst hj
      have hsplit : {ω | fieldOf (N ω) full ∈ F 0} ⊆
          {ω | fieldOf (N ω) full ∈ Gp 0} ∪ {ω | fieldOf (N ω) full ∈ T₀} := by
        intro ω hω
        rcases hω with g | g
        · exact .inl g
        · exact .inr (by rw [ite_eq_left rfl] at g; exact g)
      have hT₀ : P.real {ω | fieldOf (N ω) full ∈ T₀} ≤
          3*K * (1+(2:ℝ)^0*r)^C * Real.exp (-(c*dD*(r+((2:ℝ)^0*r)^(1-om)))) := by
        refine (hpr Ω P N hmc).trans ?_
        rw [pow_zero,one_mul,Finset.card_singleton,Nat.cast_one,one_mul,← mul_assoc,← mul_assoc]
        have hu3 : (U.card : ℝ) ≤ 3 := by exact_mod_cast Finset.card_le_three
        have hp : 1+(r:ℝ) ≤ (1+(r:ℝ))^C :=
          Real.self_le_rpow_of_one_le (by linarith) hC
        gcongr
      refine (measureReal_mono hsplit (measure_ne_top _ _)).trans
        ((measureReal_union_le _ _).trans ((add_le_add hGb hT₀).trans ?_))
      rw [← add_mul,← add_mul]
      gcongr
      unfold C
      linarith
    · have hset : {ω | fieldOf (N ω) full ∈ F j} = {ω | fieldOf (N ω) full ∈ Gp j} := by
        ext ω
        simp only [F,ite_eq_right hj,union_empty]
      rw [hset]
      refine hGb.trans ?_
      have : C₁ ≤ C := by linarith only [hCC₁]
      gcongr

end TetrominoDeposition.Sh.AnchorTest
