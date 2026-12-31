/-
Le Chen. T:sh-order. Supply the slab tests from Q6. All numerical choices precede
the sample space (Chapter 20).
-/
module

public import TetrominoDeposition.Sh.Contacts.PerSite
public import TetrominoDeposition.Sh.Contacts.RowRates

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Contacts

open Graphical

open Cell (fieldOf)
open Cell.Slab (Lengths)
open Cell.SpatialTest (box IsLocal)
open AnchorTest (returns fast twoFast)

universe u

/-- A common speed on the physical diagrams of the same universe. -/
def OnClocks (v : ℝ) : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts), Clocks P N → anchorSpeed P N 0 = v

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
    (hsg : AnchorSegment.{u}) (hcn : AnchorConnection.{u}) {I : ℝ → ℝ}
    (hI : AnchorRate.{u} I) (hr : AnchorReturn.{u} I) {ρ A : ℝ} (hρ : 0 < ρ)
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
  obtain ⟨lam,hlam,hlam',hs⟩ := anchor_lengths hI hr hρ (max D₂ (max D₄ 2))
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

end TetrominoDeposition.Sh.Contacts
