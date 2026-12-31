/-
Le Chen. The gain in a box from a return with a gain. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.GainTarget
public import TetrominoDeposition.Shells.GainConnect
public import TetrominoDeposition.Shells.GainLinks
public import TetrominoDeposition.Shells.Interior.ExitOne
public import TetrominoDeposition.Shells.Diameter.Association
public import TetrominoDeposition.Shells.Variables.UnitRates

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter

namespace TetrominoDeposition.Shells.GainConfined

open Cell (AxisZ)
open Diameter (panel slab Region ClockLaw)
open Variables (Scales)
open GainLinks Interior

/-- P:tt-force, part 1, from L:tt-return. -/
theorem confined {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → AxisZ} (mf : Measurable f) (reg : ∀ᵐ w ∂P, RegularAxis (f w))
    (cut : ∀ X, RegularAxis X → Cutting X) {S : Scales} {v : ℝ → ℝ}
    (law : ClockLaw (P.map f)) (hS : S.Physical v) (hc : Costs P f S v)
    (ret : ReturnGain (P.map f) S (v 0)) : Diameter.ConfinedGain (P.map f) S (v 0) := by
  intro A H hA hH
  have hμ : IsProbabilityMeasure (P.map f) :=
    (Measure.isProbabilityMeasure_map_iff mf.aemeasurable).mpr inferInstance
  have ht0 := hS.t₀_pos
  let ρ := S.R * (4:ℝ)^S.b
  have hb0 := (hS.a_pos.trans hS.ab).le
  have hρ : 1 ≤ ρ := one_le_mul_of_one_le_of_one_le hS.R_ge
    (Real.one_le_rpow (by norm_num) hb0)
  obtain ⟨B₀,_,hcost⟩ := hc
  obtain ⟨F,C,k,hF,hC,_,hprob⟩ := hcost (1/8) (by constructor <;> norm_num)
  obtain ⟨u,hu,hu'⟩ := exit_tail hC (show (0:ℝ) < 1/2 by norm_num)
  let A₁ := (A+1)*ρ^2
  have hA₁ : 0 < A₁ := by positivity
  obtain ⟨G,hG,hconn⟩ := GainConnect.connect (ε := 1/8) hS hF (by norm_num) hC hu k A₁ hA₁
  obtain ⟨D₁,_,hD₁,hr₁⟩ := ForceRange.range (ε := 1/8) hS hF (by norm_num) (by norm_num) hC hu k
    A₁ G hA₁.le
  obtain ⟨q,t₁,hq,_,hret⟩ := ret ((H+2*G)*ρ) (by positivity)
  obtain ⟨w,hw,hw'⟩ := exit_tail hC (show (0:ℝ) < q/2 by positivity)
  obtain ⟨D₂,_,hD₂,hr₂⟩ := ForceRange.range (ε := 1/8) hS hF (by norm_num) (by norm_num) hC hw k
    0 0 le_rfl
  let D := A + D₁ + D₂ + 1
  have big : ∀ᶠ s : ℝ in atTop, 1 ≤ S.B s := hS.grow.eventually_ge_atTop 1
  obtain ⟨s₁,hs₁⟩ := eventually_atTop.mp (((hconn.and hr₁).and hr₂).and
    ((eventually_ge_atTop (max S.t₀ t₁)).and big))
  refine ⟨D,1/2*(q/2)*(1/2),4*max s₁ S.t₀,by simp only [D]; linarith,by positivity,?_,?_⟩
  · linarith [le_max_right s₁ S.t₀]
  intro t ht a z R
  have ht4 : max s₁ S.t₀ ≤ t/4 := by linarith
  let s := t/4
  have hss : s₁ ≤ s := (le_max_left _ _).trans ht4
  obtain ⟨⟨⟨conn,range₁⟩,-⟩,hst,-⟩ := hs₁ s hss
  have hs0 : S.t₀ ≤ s := (le_max_left _ _).trans hst
  have hsp : 0 < s := ht0.trans_le hs0
  have h2s : s₁ ≤ 2*s := by linarith
  obtain ⟨⟨-,range₂⟩,h2t,-⟩ := hs₁ (2*s) h2s
  have hts : t = 4*s := by simp only [s]; ring
  have htp : 0 < t := by linarith
  obtain ⟨-,-,hBt1⟩ := hs₁ t (by linarith)
  have ratio {l : ℝ} (h1 : s ≤ l) (h2 : l ≤ t) : S.B t ≤ ρ * S.B l ∧ S.B l ≤ S.B t := by
    have hl : 0 < l := hsp.trans_le h1
    have h3 := (hS.ratios l t (hs0.trans h1) h2).2.1
    have h4 : t/l ≤ 4 := (div_le_iff₀ hl).mpr (by linarith)
    have h5 : (t/l)^S.b ≤ (4:ℝ)^S.b := Real.rpow_le_rpow (by positivity) h4 hb0
    refine ⟨(div_le_iff₀ (hS.pos l hl)).mp (h3.trans ?_),
      hS.mono (mem_Ioi.mpr hl) (mem_Ioi.mpr htp) h2⟩
    exact mul_le_mul_of_nonneg_left h5 (zero_le_one.trans hS.R_ge)
  obtain ⟨rs,rs'⟩ := ratio le_rfl (show s ≤ t by linarith)
  obtain ⟨r2,r2'⟩ := ratio (show s ≤ 2*s by linarith) (show 2*s ≤ t by linarith)
  have hBs := hS.pos s hsp
  have hB2 := hS.pos (2*s) (by linarith)
  have hBt := hS.pos t htp
  have wide {l : ℝ} (h1 : 0 < S.B l) (h2 : S.B l ≤ S.B t) : S.W l ≤ S.W t :=
    pow_le_pow_left₀ h1.le h2 2
  have hWt : 1 ≤ S.W t := one_le_pow₀ hBt1
  let y : ℤ := ⌊z⌋
  have hy : |(y:ℝ)-z| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [Int.floor_le z,Int.lt_floor_add_one z]
  let I := siteWindow z (A*S.W t)
  let J := siteWindow z (D*S.W t)
  have start {i : ℤ} (hi : i ∈ I) : |(i:ℝ)-y| ≤ A₁*S.W s := by
    have h1 : |(i:ℝ)-z| ≤ A*S.W t := hi
    have h2 := abs_sub_le (i:ℝ) z y
    rw [abs_sub_comm z (y:ℝ)] at h2
    have h3 : S.W t ≤ ρ^2*S.W s := by
      change S.B t^2 ≤ ρ^2*S.B s^2
      rw [← mul_pow]; exact pow_le_pow_left₀ hBt.le rs 2
    calc |(i:ℝ)-y| ≤ (A+1)*S.W t := by linarith
      _ ≤ (A+1)*(ρ^2*S.W s) := by gcongr
      _ = A₁*S.W s := by simp only [A₁]; ring
  have box {E l : ℝ} (hE : 0 ≤ E) (hED : E+1 ≤ D) (h1 : 0 < S.B l) (h2 : S.B l ≤ S.B t) :
      siteWindow y (E*S.W l) ⊆ J := by
    intro i hi
    have h3 : |(i:ℝ)-y| ≤ E*S.W l := hi
    have h4 := abs_sub_le (i:ℝ) y z
    have h5 := mul_le_mul_of_nonneg_left (wide h1 h2) hE
    have h6 := mul_le_mul_of_nonneg_right hED (zero_le_one.trans hWt)
    change |(i:ℝ)-z| ≤ D*S.W t
    linarith
  have hy₁ : (|(y:ℝ)-y|) ≤ A₁*S.W s := by
    rw [sub_self,abs_zero]; exact mul_nonneg hA₁.le (sq_nonneg _)
  have real_map {E : Set AxisZ} (hE : MeasurableSet E) :
      (P.map f).real E = P.real (f ⁻¹' E) := by
    rw [measureReal_def,measureReal_def,Measure.map_apply mf hE]
  obtain ⟨E₁,hE₁⟩ := links_read a s (v 0) (G*S.B s) I {y} J
  obtain ⟨E₂,hE₂⟩ := links_read (a+s) (2*s) (v 0) (-((H+2*G)*ρ*S.B (2*s))) {y} {y} J
  obtain ⟨E₃,hE₃⟩ := links_read (a+s+2*s) s (v 0) (G*S.B s) {y} I J
  have quarter {b : ℝ} {I₁ I₂ : Set ℤ} (h1 : ∀ i ∈ I₁, |(i:ℝ)-y| ≤ A₁*S.W s)
      (h2 : ∀ i ∈ I₂, |(i:ℝ)-y| ≤ A₁*S.W s) {E : Set AxisZ}
      (hE : Reads (Links b s (v 0) (G*S.B s) I₁ I₂ J) E) : 1/2 ≤ (P.map f).real E := by
    have h3 : (P.map f).real Eᶜ ≤ 1/2 := by
      rw [real_map hE.1.compl]
      refine le_trans ?_ ((hprob s hs0 b y u hu).trans hu')
      refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
      filter_upwards [reg] with x hx hmem hcc
      refine hmem ((hE.2 _ hx).mpr fun i hi j hj => ?_)
      obtain ⟨p,hp,hs,hf,hl⟩ := conn b y _ hcc i j (h1 i hi) (h2 j hj)
      refine ⟨p,⟨hp,fun c hc => ?_⟩,hs,hf,hl⟩
      refine box (E := D₁) (by linarith) (by simp only [D]; linarith) hBs rs' ?_
      exact range₁ b y _ (cut _ hx) hcc p hp.1 (by rw [hp.2.1]; exact le_rfl)
        (by rw [hp.2.2]; exact le_rfl) (by rw [hs]; exact h1 i hi) hl c hc
    rw [probReal_compl_eq_one_sub hE.1] at h3
    linarith
  have p₁ := quarter (fun i hi => start hi) (fun i hi => by rw [hi]; exact hy₁) hE₁
  have p₃ := quarter (fun i hi => by rw [hi]; exact hy₁) (fun i hi => start hi) hE₃
  have p₂ : q/2 ≤ (P.map f).real E₂ := by
    obtain ⟨E,hE,hp⟩ := hret (2*s) ((le_max_right _ _).trans h2t) (a+s) y
    have h1 : (P.map f).real (E \ E₂) ≤ q/2 := by
      rw [real_map (hE.1.diff hE₂.1)]
      refine le_trans ?_ ((hprob (2*s) ((le_max_left _ _).trans h2t) (a+s) y w hw).trans hw')
      refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
      filter_upwards [reg] with x hx hmem hcc
      obtain ⟨p,hp,hs,hf,hl⟩ := (hE.2 _ hx).mp hmem.1
      refine hmem.2 ((hE₂.2 _ hx).mpr ?_)
      rintro i rfl j rfl
      refine ⟨p,⟨hp,fun c hc => ?_⟩,hs,hf,hl⟩
      refine box (E := D₂) (by linarith) (by simp only [D]; linarith) hB2 r2' ?_
      refine range₂ (a+s) y _ (cut _ hx) hcc p hp.1 (by rw [hp.2.1]; exact le_rfl)
        (by rw [hp.2.2]; exact le_rfl) (by rw [hs]; simp) (hl.trans ?_) c hc
      rw [zero_mul,neg_nonpos]; positivity
    have h2 : (P.map f).real E ≤ (P.map f).real E₂ + (P.map f).real (E \ E₂) := by
      refine (measureReal_mono (fun x hx => ?_)).trans (measureReal_union_le _ _)
      by_cases h : x ∈ E₂
      exacts [.inl h,.inr ⟨hx,h⟩]
    linarith
  have fin : R.sites.Finite := Diameter.site_finite _ _
  have hR : R.lo < R.hi := show a < a+t by linarith
  have l₁ : R.Local (fun X => X ∈ E₁) :=
    links_local (show a ≤ a from le_rfl) (show a+s ≤ a+t by linarith) subset_rfl hE₁
  have l₃ : R.Local (fun X => X ∈ E₃) := links_local (show a ≤ a+s+2*s by linarith)
    (show a+s+2*s+s ≤ a+t by linarith) subset_rfl hE₃
  have i₁ := links_increasing cut hE₁ R
  have i₂ := links_increasing cut hE₂ R
  have i₃ := links_increasing cut hE₃ R
  have m₁₂ := hE₁.1.inter hE₂.1
  have i₁₂ : R.Increasing (E₁ ∩ E₂) := fun X Y hX hY b hb z hz hq hn hx =>
    ⟨i₁ X Y hX hY b hb z hz hq hn hx.1,i₂ X Y hX hY b hb z hz hq hn hx.2⟩
  have q₁ := law.association R hR fin E₁ E₂ hE₁.1 hE₂.1 l₁ i₁ i₂
  have q₂ := law.association R hR fin E₃ (E₁ ∩ E₂) hE₃.1 m₁₂ l₃ i₃ i₁₂
  obtain ⟨E,hE⟩ := links_read a t (v 0) (-(H*S.B t)) I I J
  refine ⟨E,⟨hE.1,fun X hX => (hE.2 X hX).trans gain_iff.symm⟩,
    links_local (show a ≤ a from le_rfl) (show a+t ≤ a+t from le_rfl) subset_rfl hE,
    links_increasing cut hE R,?_⟩
  have hlow : 1/2*(q/2)*(1/2) ≤ (P.map f).real (E₃ ∩ (E₁ ∩ E₂)) := by
    calc 1/2*(q/2)*(1/2) = 1/2*(1/2*(q/2)) := by ring
      _ ≤ (P.map f).real E₃ * ((P.map f).real E₁ * (P.map f).real E₂) := by gcongr
      _ ≤ (P.map f).real E₃ * (P.map f).real (E₁ ∩ E₂) := by gcongr
      _ ≤ _ := q₂
  refine hlow.trans ?_
  rw [real_map (hE₃.1.inter m₁₂),real_map hE.1]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [reg] with x hx hmem
  obtain ⟨h₃,h₁,h₂⟩ := hmem
  have g₁ := links_join (cut _ hx) ((hE₁.2 _ hx).mp h₁) ((hE₂.2 _ hx).mp h₂)
  have g₂ := links_join (cut _ hx) g₁ (by
    rw [← add_assoc]; exact (hE₃.2 _ hx).mp h₃)
  rw [show s+2*s+s = t by rw [hts]; ring] at g₂
  refine (hE.2 _ hx).mpr fun i hi j hj => ?_
  obtain ⟨p,hp,h4,h5,h6⟩ := g₂ i hi j hj
  refine ⟨p,hp,h4,h5,h6.trans ?_⟩
  have e1 := mul_le_mul_of_nonneg_left r2 (show 0 ≤ H+2*G by positivity)
  have e2 := mul_le_mul_of_nonneg_left rs' hG.le
  have e3 : (H+2*G)*ρ*S.B (2*s) = (H+2*G)*(ρ*S.B (2*s)) := by ring
  rw [e3]
  linarith

end TetrominoDeposition.Shells.GainConfined
