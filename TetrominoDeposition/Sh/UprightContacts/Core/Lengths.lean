/-
Le Chen. I5. Book, Chapter 20. Adapted from SQ1 Q7, Sh/Contacts/ Lengths, RowRates,
SiteSupply, OnFull.
-/
module

public import TetrominoDeposition.Sh.UprightContacts.LocalTests
public import TetrominoDeposition.Cell.SlabLengths
public import TetrominoDeposition.Sh.UprightContacts.Core.SuccessRates
public import TetrominoDeposition.Sh.UprightScalesTarget
public import TetrominoDeposition.Cell.ExpectedScore

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

section
open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Upright.IntegerContacts

open Graphical Cell.SpatialTest
open BarTest (returns fast twoFast)

universe u

variable {I : ℝ → ℝ}

/-- Save half a power of h even after paying for the width and a fixed
constant K. The exponent e may be any of the prescribed slab powers. -/
private lemma width_reserve {D D₃ K C b h : ℝ} {w ℓ : ℕ}
    (hD₃ : 0 < D₃) (hK : 1 ≤ K) (hC : 1 ≤ C) (hb : 0 < b) (hb1 : b ≤ 1)
    (hh : 0 < h) (hl : h ≤ (ℓ : ℝ))
    (hs : K*(C+1) * b^(-(D₃ + max D 0)) ≤ h^(1/2 : ℝ))
    (hw : (w : ℝ) ≤ C * b^(-D₃)) :
    (w : ℝ)+1 ≤ h^(1/2 : ℝ) ∧
    ∀ e ≤ D, K*((w : ℝ)+1) * h^(1/2 : ℝ) ≤ b^e * ℓ := by
  have hbD : 1 ≤ b^(-D₃) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hb hb1 (neg_nonpos.mpr hD₃.le)
  have hw' : (w : ℝ)+1 ≤ (C+1)*b^(-D₃) := by
    rw [add_mul, one_mul]
    exact add_le_add hw hbD
  have hK₀ := zero_le_one.trans hK
  have hC₀ := zero_le_one.trans hC
  have bound (e : ℝ) (he : e ≤ max D 0) :
      K*((w : ℝ)+1) ≤ b^e * h^(1/2 : ℝ) := by
    calc
      _ ≤ K*((C+1)*b^(-D₃)) := mul_le_mul_of_nonneg_left hw' hK₀
      _ = K*(C+1)*b^(-D₃) := (mul_assoc _ _ _).symm
      _ ≤ K*(C+1)*b^(e + -(D₃ + max D 0)) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge hb hb1 (by linarith only [he])) (by positivity)
      _ = b^e * (K*(C+1)*b^(-(D₃ + max D 0))) := by rw [Real.rpow_add hb]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hs (Real.rpow_nonneg hb.le _)
  have h0 := bound 0 (le_max_right _ _)
  rw [Real.rpow_zero, one_mul] at h0
  refine ⟨(le_mul_of_one_le_left (by positivity) hK).trans h0, fun e he => ?_⟩
  calc
    _ ≤ b^e * h^(1/2 : ℝ) * h^(1/2 : ℝ) :=
      mul_le_mul_of_nonneg_right (bound e (he.trans (le_max_left _ _))) (by positivity)
    _ = b^e * h := by
      rw [mul_assoc, ← Real.rpow_add hh, show (1/2 : ℝ) + 1/2 = 1 by norm_num, Real.rpow_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left hl (Real.rpow_nonneg hb.le _)

/-- Choose η before L and K. The slab length is a positive multiple of
the unit from BarReturn. For each origin and centre the event F is common to
all clock spaces. No exceptional event or fast-path threshold is changed. -/
lemma bar_lengths (hI : BarRate.{u} I) (hr : BarReturn.{u} I)
    {ρ : ℝ} (hρ : 0 < ρ) (D : ℝ) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ L K : ℝ, 1 ≤ L → 1 ≤ K → ∃ C H : ℝ, 1 ≤ C ∧ 1 ≤ H ∧
    ∀ h : ℝ, H ≤ h → ∃ (b : ℝ) (w ℓ : ℕ),
      Cell.Slab.Lengths I ρ η L C h b w ℓ ∧ I (2*b) ≤ 8 * I b ∧
      (w : ℝ)+1 ≤ h^(1/2 : ℝ) ∧
      (∀ e ≤ D, K*((w : ℝ)+1) * h^(1/2 : ℝ) ≤ b^e * ℓ) ∧
      ∀ (s : Time) (i : ℤ),
        let l : Time := (ℓ : Time)
        ∃ F : Set Cell.ClockField, IsLocal (box (s+l) l i w) F ∧
          ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
            (N : Ω → Counts), Clocks P N →
            let v := Growth.speed P N 0
            Real.exp (-(1.1 * (l : ℝ) * I b)) ≤ P.real {z | Cell.fieldOf (N z) full ∈ F} ∧
            (∀ᵐ z ∂P, Cell.fieldOf (N z) full ∈ F → returns (N z) s l i w ((v+b) * l)) ∧
            P.real {z | twoFast (N z) v s l i w (0.995 * b * l)} ≤
              Real.exp (-(1.75 * (l : ℝ) * I b)) ∧
            P.real {z | ∃ p, fast (N z) v s l i w (3 * b * l) p} ≤
              Real.exp (-(1.75 * (l : ℝ) * I b)) := by
  obtain ⟨_,_,_,_,⟨σ,c,CI,hσ,hσ1,hc,hCI,hpow⟩,hdbl⟩ := hI
  obtain ⟨D₃,C₃,hD₃,hC₃,hret⟩ := hr
  have hD := add_pos_of_pos_of_nonneg hD₃ (le_max_right D 0)
  obtain ⟨η,hη,hη1,hlen⟩ := Cell.Slab.lengths_exist hσ hσ1 hc hCI hpow hdbl hD hρ
  refine ⟨η,hη,hη1, fun L K hL hK => ?_⟩
  have hbig : C₃+1 ≤ K*(C₃+1) := le_mul_of_one_le_left (by linarith only [hC₃]) hK
  obtain ⟨C,H,hC,hH,chooseB⟩ := hlen L (K*(C₃+1)) hL (by linarith only [hC₃,hbig])
  refine ⟨C,H,hC,hH, fun h hh => ?_⟩
  obtain ⟨b,hb,hb2,hdb,hs,chooseM⟩ := chooseB h hh
  obtain ⟨w,l₀,hw,hl₀,hw',hl₀',ret⟩ := hret b hb hb2 hdb
  have hb1 : b ≤ 1 := by linarith only [hb2]
  have hwide : C₃*b^(-D₃) ≤ K*(C₃+1)*b^(-(D₃ + max D 0)) :=
    mul_le_mul (by linarith only [hbig])
      (Real.rpow_le_rpow_of_exponent_ge hb hb1 (by linarith only [le_max_right D 0]))
      (Real.rpow_nonneg hb.le _) (by linarith only [hC₃,hbig])
  obtain ⟨m,_,hl⟩ := chooseM w l₀ hw hl₀ (hw'.trans hwide) (hl₀'.trans hwide)
  have hh1 := hH.trans hh
  have hlen' : h ≤ ((m*l₀ : ℕ) : ℝ) := by
    have blo := hl.2.2.2.2.2.2.1
    exact ((le_mul_of_one_le_left (zero_le_one.trans hh1) hL).trans blo).trans
      (mul_le_of_le_one_left (by positivity) hb1)
  have hgoal := (hwide.trans hs).trans
    ((Real.rpow_le_self_of_one_le hh1 (show (1/2 : ℝ) ≤ 1 by norm_num)).trans hlen')
  obtain ⟨hwid,hroom⟩ := width_reserve hD₃ hK hC₃ hb hb1 (zero_lt_one.trans_le hh1)
    hlen' hs hw'
  exact ⟨b,w,m*l₀,hl,hdb,hwid,hroom,ret m hgoal⟩

end TetrominoDeposition.Sh.Upright.IntegerContacts

end

section
open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Upright.IntegerContacts

open Graphical

namespace RowRates
variable {h l b d K L w om y : ℝ}

lemma rescale (hb : 0 < b) (hd : 0 < d) (hK : d^L ≤ K)
    (hw : 1 ≤ w) (hh : 1 ≤ h) (hr : K * w * h^(1/2:ℝ) ≤ b^L * l) :
    w * h^(1/2:ℝ) ≤ (b/d)^L * l := by
  rw [Real.div_rpow hb.le hd.le, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  apply le_trans _ hr
  calc
    _ = d^L * w * h^(1/2:ℝ) := by ring
    _ ≤ _ := by gcongr

lemma segment (hh : 1 ≤ h) (hl : 1 ≤ l) (hl' : l ≤ h^3) (ho : 0 < om) (ho' : om < 1/4)
    (hy : 1 ≤ y) {a : ℝ} (ha' : h^(1/2:ℝ) ≤ a * l) :
    h^(1/4:ℝ) * y^(1-om/4) ≤ a * (y*l)^(1-om/4) := by
  have h0 : 0 < h := by linarith
  have l0 : 0 < l := by linarith
  have r : l^(om/4) ≤ h^(1/4:ℝ) := calc
    _ ≤ (h^3)^(om/4) := by gcongr
    _ ≤ h^(1/4:ℝ) := by
      rw [← Real.rpow_natCast_mul h0.le]
      exact Real.rpow_le_rpow_of_exponent_le hh (by norm_num; linarith)
  have s : h^(1/4:ℝ) ≤ a * l^(1-om/4) := by
    rw [Real.rpow_sub l0, Real.rpow_one, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    calc
      _ ≤ h^(1/4:ℝ) * h^(1/4:ℝ) := by gcongr
      _ = h^(1/2:ℝ) := by rw [← Real.rpow_add h0]; norm_num
      _ ≤ _ := ha'
  rw [Real.mul_rpow (by linarith : 0 ≤ y) l0.le, mul_left_comm, ← mul_assoc]
  nlinarith only [mul_le_mul_of_nonneg_right s (Real.rpow_nonneg (by linarith : 0 ≤ y) (1-om/4))]

lemma connection (hh : 1 ≤ h) (hw : 1 ≤ w) (hb : 0 < b) (hd : 0 < d)
    {C c : ℝ} (hC : 1 ≤ C) (hc : 0 < c) (hK : C*d^L ≤ K) (hK' : c⁻¹*d^2 ≤ K)
    (hr : K * w * h^(1/2:ℝ) ≤ b^L * l)
    (hr' : K * w * h^(1/2:ℝ) ≤ b^(2:ℝ) * l) :
    C * (b/d)^(-L) ≤ l ∧ w ≤ c * (b/d)^2 * l ∧ h^(1/2:ℝ) ≤ (b/d)^L * l := by
  have h1 := Real.one_le_rpow hh (by norm_num : (0:ℝ) ≤ 1/2)
  have hk : d^L ≤ K := (le_mul_of_one_le_left (by positivity : 0 ≤ d^L) hC).trans hK
  have hK0 : 0 < K := lt_of_lt_of_le (by positivity) hk
  have h2 := rescale hb hd hk hw hh hr
  refine ⟨?_,?_,(le_mul_of_one_le_left (by positivity) hw).trans h2⟩
  · rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, div_le_iff₀ (by positivity),
      Real.div_rpow hb.le hd.le, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    calc
      _ ≤ K := hK
      _ ≤ K*w*h^(1/2:ℝ) := le_trans (le_mul_of_one_le_right (by positivity) hw)
        (le_mul_of_one_le_right (by positivity) h1)
      _ ≤ _ := hr
      _ = _ := mul_comm _ _
  · rw [mul_assoc c, div_pow, div_mul_eq_mul_div, ← mul_div_assoc,
      le_div_iff₀ (by positivity), ← div_le_iff₀' hc, div_eq_inv_mul]
    rw [Real.rpow_two] at hr'
    calc
      _ = c⁻¹*d^2*w := by ring
      _ ≤ K*w := by gcongr
      _ ≤ K*w*h^(1/2:ℝ) := le_mul_of_one_le_right (by positivity) h1
      _ ≤ _ := hr'

end RowRates

end TetrominoDeposition.Sh.Upright.IntegerContacts

end

section
open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Upright.IntegerContacts

open Graphical

open Cell (fieldOf)
open Cell.Slab (Lengths)
open Cell.SpatialTest (box IsLocal)
open BarTest (returns fast twoFast)

universe u

/-- A common speed on the physical diagrams of the same universe. -/
def OnClocks (v : ℝ) : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts), Clocks P N → Growth.speed P N 0 = v

/-- A slab of sufficient price has duration between h and h³. -/
lemma slab_size {I : ℝ → ℝ} {ρ lam A C h b : ℝ} {w ℓ : ℕ}
    (hl : Lengths I ρ lam A C h b w ℓ) (hA : 1 ≤ A)
    (hρ : ρ ≤ 1) (hh : 2*A ≤ h) : h ≤ (ℓ:ℝ) ∧ (ℓ:ℝ) ≤ h^3 := by
  obtain ⟨hb,hb',hlow,_,_,_,hal,hcap,_⟩ := hl
  have h1 : 1 ≤ h := by linarith
  have h0 : 0 < h := by linarith
  have hm := (Real.rpow_le_rpow_of_exponent_le h1 (show -1 ≤ -ρ by linarith)).trans hlow
  rw [Real.rpow_neg_one, inv_le_iff_one_le_mul₀ h0] at hm
  constructor
  · nlinarith only [hal, hb', hA, h0, Nat.cast_nonneg (α := ℝ) ℓ]
  calc
    _ ≤ b*h*ℓ := le_mul_of_one_le_left (by positivity) hm
    _ = h*(b*ℓ) := by ring
    _ ≤ h*(2*A*h) := by gcongr
    _ ≤ h*(h*h) := by gcongr
    _ = _ := by ring

set_option maxHeartbeats 600000 in
lemma site_supply {v : ℝ} (hv : OnClocks.{u} v) (hv0 : 0 ≤ v)
    (hsg : BarSegment.{u}) (hcn : BarConnection.{u}) {I : ℝ → ℝ}
    (hI : BarRate.{u} I) (hr : BarReturn.{u} I) {ρ A : ℝ} (hρ : 0 < ρ)
    (hρ' : ρ ≤ 1) (hA : 1 ≤ A) :
    ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧ ∀ om : ℝ, 0 < om → om < lam/4 →
    ∃ C₀ C K c H : ℝ, 1 ≤ C₀ ∧ 1 ≤ C ∧ 1 ≤ K ∧ 0 < c ∧ 1 ≤ H ∧
    ∀ h : ℝ, H ≤ h → ∃ (b : ℝ) (w ℓ : ℕ),
      Lengths I ρ lam A C₀ h b w ℓ ∧ h ≤ (ℓ:ℝ) ∧ (ℓ:ℝ) ≤ h^3 ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts), MarkedClocks 1 P N (fun _ => full) →
        ∀ (s : Time) (i : ℤ), SiteTests P N s ℓ i h w v b (I b) C om K c := by
  obtain ⟨D₂,_,_,hseg⟩ := hsg
  obtain ⟨D₄,C,c,_,hC,hc,hcon⟩ := hcn
  let d := 10^5 * (1+v)
  have hd : 1 ≤ d := by unfold d; linarith
  have hd0 := zero_lt_one.trans_le hd
  let J : ℝ := max 1 (max ((10^5:ℝ)^D₂) (max (C*d^D₄) (c⁻¹*d^2)))
  have hJ : 1 ≤ J := le_max_left _ _
  obtain ⟨lam,hlam,hlam',hs⟩ := bar_lengths hI hr hρ (max D₂ (max D₄ 2))
  obtain ⟨C₀,H,hC₀,hH,hs⟩ := hs A J hA hJ
  refine ⟨lam,hlam,hlam',?_⟩
  intro om ho ho'
  have ho4 : om < 1/4 := by linarith
  obtain ⟨B,a,hB,ha,hsg⟩ := hseg om ho (by linarith)
  let K := max 293 (max (1+C+B) D₂)
  let c' := min (1/4) (min c a)
  have hK : 1 ≤ K := by exact le_trans (by norm_num) (le_max_left _ _)
  have hc' : 0 < c' := by unfold c'; positivity
  refine ⟨C₀,C,K,c',max H (max (2*A) (SuccessRates.threshold C₀ lam)),
    hC₀,hC,hK,hc',hH.trans (le_max_left _ _),?_⟩
  intro h hh
  obtain ⟨hh,hhA,hh'⟩ := show H ≤ h ∧ 2*A ≤ h ∧ SuccessRates.threshold C₀ lam ≤ h by
    simpa only [max_le_iff] using hh
  obtain ⟨b,w,ℓ,hl,_,_,hres,hret⟩ := hs h hh
  have hh1 := hH.trans hh
  obtain ⟨hℓ,hℓ'⟩ := slab_size hl hA hρ' hhA
  refine ⟨b,w,ℓ,hl,hℓ,hℓ',?_⟩
  intro Ω _ P _ N hn s i
  obtain ⟨F,hloc,hF⟩ := hret s i
  obtain ⟨U,hU,hPu,hUs⟩ := available_test hn hl hA (zero_le_one.trans hC₀) hlam hh'
    hv (s := s) hloc (by simpa only [NNReal.coe_natCast] using hF)
  have hb := hl.1
  have hb1 : b ≤ 1 := by linarith [hl.2.1]
  have hw : 1 ≤ (w:ℝ)+1 := by simp
  have es : b/d = b/10^5/(1+v) := by unfold d; rw [div_div]
  obtain ⟨hth,hwidth,hcost⟩ := RowRates.connection hh1 hw hb hd0 hC hc
    (K := J) (L := D₄) (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))) (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))
    (hres D₄ (le_max_of_le_right (le_max_left _ _))) (hres 2 (le_max_of_le_right (le_max_right _ _)))
  have he := div_pos hb hd0
  have he' := (div_le_self hb.le hd).trans hb1
  obtain ⟨V,hV,hV'⟩ := hcon (b/d) he he' ℓ (by simpa using hth) (w+1)
    (by positivity) (by simpa using hwidth) s i
  obtain ⟨hPv,hVs⟩ := hV' Ω P N hn.1
  have hℓ1 : 1 ≤ (ℓ:Time) := by exact_mod_cast hl.2.2.2.2.2.1
  obtain ⟨G,hG,hG'⟩ := hsg (s+ℓ) ℓ hℓ1 le_add_self i (b/10^5) (by positivity)
    ((div_le_self hb.le (by norm_num)).trans hb1)
  obtain ⟨hGs,hPg⟩ := hG' Ω P N hn.1
  have hspeed := hv Ω P N hn.1
  rw [hspeed] at hGs hVs
  rw [es] at hVs
  have he₁ : h^(1/4:ℝ) ≤ h^(1/2:ℝ) := Real.rpow_le_rpow_of_exponent_le hh1 (by norm_num)
  have he₂ := RowRates.rescale hb (by norm_num : (0:ℝ)<10^5)
    (K := J) (L := D₂) (le_max_of_le_right (le_max_left _ _)) hw hh1 (hres D₂ (le_max_left _ _))
  have seg := RowRates.segment hh1 (hh1.trans hℓ) hℓ' ho ho4
    (y := 1) le_rfl ((le_mul_of_one_le_left (by positivity) hw).trans he₂)
  rw [Real.one_rpow, mul_one, one_mul] at seg
  have g : c' * h^(1/4:ℝ) ≤ a * (b/10^5)^D₂ * (ℓ:ℝ)^(1-om/4) := by
    rw [mul_assoc]
    exact mul_le_mul (min_le_of_right_le (min_le_right _ _)) seg (by positivity) ha.le
  refine joint_site (B := B) (D := D₂) (e := 1/4 * ℓ * I b) (f := c*(b/d)^D₄*ℓ)
    (z := a*(b/10^5)^D₂*(ℓ:ℝ)^(1-om/4)) hK hC hB ?_ ?_ (le_max_of_le_right (le_max_left _ _))
    (le_max_of_le_right (le_max_right _ _)) (le_max_left _ _) ?_ ?_ g ?_ hV hG hPu ?_ ?_ ?_
  · simpa using hh1.trans hℓ
  · rw [NNReal.coe_natCast]; linarith [hl.2.2.2.2.1]
  · rw [mul_assoc]
    exact mul_le_mul (min_le_left _ _) (he₁.trans hl.2.2.2.2.2.2.2.2.1)
      (by positivity) (by norm_num)
  · rw [mul_assoc]
    exact mul_le_mul (min_le_of_right_le (min_le_left _ _)) (he₁.trans hcost) (by positivity) hc.le
  · simpa only [NNReal.coe_natCast] using hU
  · rw [← ofReal_measureReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal (by simpa only [NNReal.coe_natCast] using hPv)
  · intro j
    rw [← ofReal_measureReal (measure_ne_top _ _)]
    apply ENNReal.ofReal_le_ofReal
    have h' := hPg j
    dsimp only at h'
    rw [Real.mul_rpow (by positivity : 0 ≤ (2:ℝ)^j) (NNReal.coe_nonneg _)] at h'
    simp only [NNReal.coe_natCast] at h' ⊢
    convert h' using 3; ring
  · filter_upwards [hUs,hVs,hGs] with x hu hvc hgs
    exact fun h₁ h₂ h₃ => ⟨hu h₁,hvc h₂,fun hs' => (hgs hs').elim fun j hj => h₃ j hj⟩

end TetrominoDeposition.Sh.Upright.IntegerContacts

end

section
open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Upright.IntegerContacts

open Graphical

open ProbabilityTheory
universe u

/-- The marking at parameter one is deterministic. Same argument as
Mix.PathSumCount.plain_clocks, here for the bar's full marking. -/
lemma mark_full {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} (h : Clocks P N) : MarkedClocks 1 P N (fun _ => full) := by
  refine ⟨h,measurable_const,indepFun_const_right _ _,?_,fun j => ?_⟩
  · rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S A _
    by_cases hA : ∀ i ∈ S, true ∈ A i
    · rw [Finset.prod_congr rfl fun i hi => show P ((fun _ => full i) ⁻¹' A i) = 1 by
        rw [show (fun _ : Ω => full i) ⁻¹' A i = univ from
          preimage_const_of_mem (hA i hi), measure_univ], Finset.prod_const_one]
      rw [show (⋂ i ∈ S, (fun _ : Ω => full i) ⁻¹' A i) = univ from
        eq_univ_of_forall fun ω => mem_iInter₂.mpr hA, measure_univ]
    · push Not at hA
      obtain ⟨i,hi,hA⟩ := hA
      have hz : (fun _ : Ω => full i) ⁻¹' A i = ∅ := preimage_const_of_notMem hA
      rw [Finset.prod_eq_zero hi (by rw [hz, measure_empty])]
      exact measure_mono_null (biInter_subset_of_mem hi) (by rw [hz, measure_empty])
  · rw [bernoulliMeasure_one]
    exact hasLaw_dirac_iff.mpr (ae_of_all _ fun _ => rfl)

lemma physical_speed (h : UprightGrowth.{u}) :
    ∃ v : ℝ, 0 ≤ v ∧ OnClocks.{u} v := by
  obtain ⟨g,hg,_⟩ := h.2.1
  exact ⟨g 0,hg.2.2.1,fun Ω _ P _ N hc => (hg.2.2.2 Ω P N hc).1 0⟩

end TetrominoDeposition.Sh.Upright.IntegerContacts

end
