/-
Le Chen. T:sh-order, I10f. Without significant gain the long winner has many cheap
pieces. Adapted from Shells.GainFinal. Book, Chapters 16 and 20.
-/
module

public import TetrominoDeposition.Sh.UprightForceProofRange
public import TetrominoDeposition.Sh.UprightForceProofPieces
public import TetrominoDeposition.Sh.UprightForceProofJoin
public import TetrominoDeposition.Sh.UprightForceProofBox
public import TetrominoDeposition.Shells.GainFinal

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Upright.Forcing

open Graphical (Counts Time Clocks regular good)
open Shells Shells.Variables
open Cell (AxisZ)

open Diameter (ClockLaw)
open Common (site_bounds)
open Free (bin)
open Interior
open GainFinal (window_connected)
open Repetition (joined_read)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {f : Ω → AxisZ} {S : Scales} {v : ℝ → ℝ}

/-- Without a connection that gains, a return is made of cheap pieces. -/
theorem likely (mf : Measurable f) (reg : ∀ᵐ w ∂P, RegularAxis (f w))
    (cut : ∀ X, RegularAxis X → Cutting X) (hS : S.Physical v) (hc : Forcing.Costs P f S v)
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ (N : ℕ) (ζ κ T₁ : ℝ), 1 ≤ N ∧ 0 < ζ ∧ 0 < κ ∧ S.t₀ ≤ T₁ ∧ ∀ T, T₁ ≤ T →
      (∀ l, 0 < l → l ≤ T → ∀ b i j, odds (P.map f) b l (v 0) (-(κ*S.B T)) {i} {j} < ζ) →
        P.real {w | ¬ Good S (v 0) (0+T/4) (T/(2*N)) (η*S.B (T/(2*N))) 0 N (f w)} ≤ 1/4 := by
  have hc' := hc
  have ht0 := hS.t₀_pos
  have hb0 := (hS.a_pos.trans hS.ab).le
  obtain ⟨B₀,_,hcost⟩ := hc
  obtain ⟨F,C,k₀,hF,hC,_,hprob⟩ := hcost (1/8) (by constructor <;> norm_num)
  obtain ⟨u,hu,hu'⟩ := exit_tail hC (show (0:ℝ) < 1/8 by norm_num)
  obtain ⟨G,hG,hconn⟩ := link_all (ε := 1/8) hS hF (by norm_num) hC hu k₀ 1 one_pos
  obtain ⟨A,_,hA,hrange⟩ := stay_in_range (ε := 1/8) hS hF (by norm_num) (by norm_num) hC hu k₀
    0 G le_rfl
  obtain ⟨N,hN,hNL⟩ := ForceProof.pieces_enough (b := S.b) (L := G*S.R)
    (show S.b < 1 by linarith [hS.b_lt]) (show 0 < η/10 by positivity)
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hR0 : 0 < S.R := zero_lt_one.trans_le hS.R_ge
  let κ := η/(20*(S.R*(2*(N:ℝ))^S.b))
  have hκ : 0 < κ := by positivity
  obtain ⟨ζ,T₁,hζ,hT₁,hbox⟩ := box mf reg cut hS hc' (A := A) (θ := 1/8)
    (by linarith) hκ (by norm_num)
  obtain ⟨T₂,hT₂⟩ := eventually_atTop.mp (hconn.and hrange)
  refine ⟨N,ζ,κ,max T₁ (2*N*max T₂ S.t₀),hN,hζ,hκ,hT₁.trans (le_max_left _ _),?_⟩
  intro T hT hno
  have hbad := hbox T ((le_max_left _ _).trans hT) hno 0 0
  let s := T/(2*N)
  have hNs : T = 2*(N*s) := by simp only [s]; field_simp
  have hs2 : max T₂ S.t₀ ≤ s := (le_div_iff₀ (by positivity)).mpr
    (by rw [mul_comm]; exact (le_max_right _ _).trans hT)
  have hst : S.t₀ ≤ s := (le_max_right _ _).trans hs2
  have hsp : 0 < s := ht0.trans_le hst
  have hsN : s ≤ N*s := le_mul_of_one_le_left hsp.le hN1
  have hNp : 0 < N*s := hsp.trans_le hsN
  have hTp : 0 < T := by rw [hNs]; positivity
  obtain ⟨conn,ran⟩ := hT₂ (N*s) (((le_max_left _ _).trans hs2).trans hsN)
  have hB := hS.pos s hsp
  let ρ := η/10*S.B s
  have hρ : 0 < ρ := by positivity
  have hBN : G*S.B (N*s) ≤ N*ρ := by
    have h1 := (hS.ratios s (N*s) hst hsN).2.1
    rw [mul_div_cancel_right₀ _ hsp.ne',div_le_iff₀ hB] at h1
    calc _ ≤ G*(S.R*(N:ℝ)^S.b*S.B s) := by gcongr
      _ = G*S.R*(N:ℝ)^S.b*S.B s := by ring
      _ ≤ η/10*N*S.B s := by gcongr
      _ = _ := by simp only [ρ]; ring
  have hBT : 2*κ*S.B T ≤ ρ := by
    have h1 := (hS.ratios s T hst (by rw [hNs]; linarith)).2.1
    rw [show T/s = 2*N by rw [hNs]; field_simp,div_le_iff₀ hB] at h1
    calc _ ≤ 2*κ*(S.R*(2*(N:ℝ))^S.b*S.B s) := by gcongr
      _ = ρ := by simp only [κ,ρ]; field_simp; norm_num
  have hWT : S.W (N*s) ≤ S.W T :=
    pow_le_pow_left₀ (hS.pos _ hNp).le (hS.mono (mem_Ioi.mpr hNp) (mem_Ioi.mpr hTp)
      (by rw [hNs]; linarith)) 2
  have hcc := (hprob (N*s) (hst.trans hsN) (0+T/4) 0 u hu).trans hu'
  refine le_trans (le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
    (measureReal_union_le _ _)) (show _ ≤ (1:ℝ)/4 from (add_le_add hbad hcc).trans_eq (by norm_num))
  filter_upwards [reg] with w hw hgood
  by_contra hcon
  have hcon' : w ∉ ({w | ¬ Low S (v 0) (2*κ*S.B T) 0 T 0 A (f w)} ∪
    {w | ¬ Ordinary.Estimate S (v 0) F (1/8) C k₀ (0+T/4) (N*s) ((0:ℤ):ℝ) u (f w)}) := hcon
  rw [mem_union,not_or] at hcon'
  have low := not_not.mp hcon'.1
  have hcmp := not_not.mp hcon'.2
  have hzero : |((0:ℤ):ℝ)-((0:ℤ):ℝ)| ≤ 1*S.W (N*s) := by
    rw [sub_self,abs_zero,one_mul]; exact sq_nonneg _
  obtain ⟨p,hp,h1,h2,h3⟩ := conn (0+T/4) 0 _ hcmp 0 0 hzero hzero
  have hconf := ran (0+T/4) 0 _ (cut _ hw) hcmp p hp.1 (by rw [hp.2.1]; exact le_rfl)
    (by rw [hp.2.2]; exact le_rfl) (by rw [h1]; simp) h3
  have hX := cut _ hw
  apply hgood
  have key : Good S (v 0) (0+T/4) s (10*ρ) 0 N (f w) := by
    refine pieces hX hsp hρ hp h1 (fun x z hx hz hxz => ?_) (h3.trans hBN) ?_
    · obtain ⟨e1,e2,e3⟩ := Variables.cut_endpoints hX hp.1 hx hz hxz
      have inbox : ∀ c, p.On none c → |((p.site c:ℤ):ℝ)-((0:ℤ):ℝ)| ≤ A*S.W T := fun c hc =>
        (hconf c hc).trans (mul_le_mul_of_nonneg_left hWT (by linarith))
      have t1 : 0+T/4 ≤ time x := by
        have := Variables.time_mono hx.2.1
        rwa [hp.2.1] at this
      have t2 : time z ≤ 0+3*T/4 := by
        have := Variables.time_mono hz.2.2
        rw [hp.2.2] at this
        change time z ≤ 0+T/4+N*s at this
        linarith
      have := low _ e1.1 (by rw [e1.2.1]; exact t1) (by rw [e1.2.2]; exact t2)
        (by rw [e2]; exact inbox _ hx) (by rw [e3]; exact inbox _ hz)
      linarith
    · refine (h3.trans hBN).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      calc ρ ≤ 1*S.B s := mul_le_mul_of_nonneg_right (by linarith) hB.le
        _ = _ := one_mul _
  rwa [show 10*ρ = η*S.B s by simp only [ρ]; ring] at key

end TetrominoDeposition.Sh.Upright.Forcing
