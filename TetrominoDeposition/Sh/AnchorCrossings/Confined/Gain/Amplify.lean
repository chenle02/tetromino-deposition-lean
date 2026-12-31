/- Le Chen. D1–D3, IV.1. Amplification by reflected pairs of square paths. Adapted from
Shells.GainRepeat. -/
module

public import TetrominoDeposition.Sh.AnchorCrossings.Confined.Gain.Connect
public import TetrominoDeposition.Sh.AnchorCrossings.Confined.Gain.Costs
public import TetrominoDeposition.Sh.AnchorCrossings.Confined.Gain.Law
public import TetrominoDeposition.Shells.GainRepeat

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.Crossing.Confined.Gain

open Graphical (Counts Clocks)
open Shells Shells.Diameter
open Cell (AxisZ Tag)
open Refill (cost)
open Variables (Scales Shape)

open Interior (exit_tail)
open GainMove (siteAt)
open GainLaw (Regular)

variable {μ : Measure AxisZ} [IsProbabilityMeasure μ] {v : ℝ}

/-- A gain and its reflection return to the site. -/
lemma pair (h : Regular μ) (law : ClockLaw μ) (cut : ∀ X, RegularAxis X → Cutting X)
    (st : Steady μ v) {b l r ζ : ℝ} {i j : ℤ} (hl : 0 < l) (hζ : 0 ≤ ζ)
    (hg : ζ ≤ odds μ b l v r {i} {j}) (a : ℝ) (y : ℤ) :
    ζ^2 ≤ odds μ a (l+l) v (r+r) {y} {y} := by
  have h1 := hg.trans (st b a l r 1 (y-i) i j)
  have h2 := hg.trans (st b (a+l) l r (-1) (y+j) i j)
  -- the first ends at y+j-i, the second starts at y+j-i
  have e1 : siteAt 1 (y-i) i = y := by simp [siteAt]
  have e2 : siteAt 1 (y-i) j = siteAt (-1) (y+j) i := by simp [siteAt]; ring
  have e3 : siteAt (-1) (y+j) j = y := by simp [siteAt]
  rw [e1,e2] at h1
  rw [e3] at h2
  rw [pow_two]
  exact (mul_le_mul h1 h2 hζ (hζ.trans h1)).trans (odds_mul h law cut hl hl)

/-- n pairs, then a return in the remaining time. -/
lemma repeated (h : Regular μ) (law : ClockLaw μ) (cut : ∀ X, RegularAxis X → Cutting X)
    (st : Steady μ v) {b l r ζ w r' : ℝ} {i j y : ℤ} (hl : 0 < l) (hw : 0 < w) (hζ : 0 ≤ ζ)
    (hg : ζ ≤ odds μ b l v r {i} {j}) (rest : ∀ a, 1/2 ≤ odds μ a w v r' {y} {y})
    (n : ℕ) (a : ℝ) :
    (ζ^2)^n * (1/2) ≤ odds μ a (n*(l+l)+w) v (n*(r+r)+r') {y} {y} := by
  induction n generalizing a with
  | zero => simpa using rest a
  | succ n ih =>
    have h1 := pair h law cut st hl hζ hg a y
    have h2 := ih (a+(l+l))
    have h3 := odds_mul (r := r+r) (r' := n*(r+r)+r') (v := v) (I := {y}) (I' := {y}) (y := y)
      (a := a) h law cut (show 0 < l+l by linarith)
      (show 0 < (n:ℝ)*(l+l)+w by positivity)
    rw [show ((n+1:ℕ):ℝ)*(l+l)+w = (l+l)+(n*(l+l)+w) by push_cast; ring,
      show ((n+1:ℕ):ℝ)*(r+r)+r' = (r+r)+(n*(r+r)+r') by push_cast; ring]
    refine le_trans ?_ h3
    rw [pow_succ,mul_assoc,mul_comm (ζ^2),← mul_assoc,mul_comm]
    exact mul_le_mul h1 h2 (by positivity) ((sq_nonneg ζ).trans h1)

/-- A connection with a gain of order b(T) gives a return with any gain, at a
fixed multiple of the duration. -/
theorem returns {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → AxisZ} (mf : Measurable f) (reg : ∀ᵐ w ∂P, RegularAxis (f w))
    (cut : ∀ X, RegularAxis X → Cutting X) {S : Scales} {v : ℝ → ℝ}
    (law : ClockLaw (P.map f)) (st : Steady (P.map f) (v 0)) (hS : S.Physical v)
    (hc : Costs P f S v) {H η ζ : ℝ} (hH : 0 < H) (hη : 0 < η) (hζ : 0 < ζ) :
    ∃ m p T₁ : ℝ, 1 ≤ m ∧ 0 < p ∧ S.t₀ ≤ T₁ ∧ ∀ T, T₁ ≤ T →
      ∀ l, 0 < l → l ≤ T → ∀ b i j, ζ ≤ odds (P.map f) b l (v 0) (-(η*S.B T)) {i} {j} →
        ∀ a y, p ≤ odds (P.map f) a (m*T) (v 0) (-(H*S.B (m*T))) {y} {y} := by
  have hμ : IsProbabilityMeasure (P.map f) :=
    (Measure.isProbabilityMeasure_map_iff mf.aemeasurable).mpr inferInstance
  have hR := GainLaw.regular mf reg
  have ht0 := hS.t₀_pos
  have hb0 := (hS.a_pos.trans hS.ab).le
  obtain ⟨B₀,_,hcost⟩ := hc
  obtain ⟨F,C,k,hF,hC,_,hprob⟩ := hcost (1/8) (by constructor <;> norm_num)
  obtain ⟨u,hu,hu'⟩ := exit_tail hC (show (0:ℝ) < 1/2 by norm_num)
  obtain ⟨G,hG,hconn⟩ := connect (ε := 1/8) hS hF (by norm_num) hC hu k 1 one_pos
  let ρ := S.R * (3:ℝ)^S.b
  obtain ⟨n,hn,hnL⟩ := ForceProof.pieces_enough (b := S.b) (L := (H+G)*ρ)
    (show S.b < 1 by linarith [hS.b_lt]) (show 0 < 2*η by positivity)
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨T₁,hT₁⟩ := eventually_atTop.mp hconn
  refine ⟨2*n+1,(ζ^2)^n*(1/2),max T₁ S.t₀,by linarith,by positivity,le_max_right _ _,?_⟩
  intro T hT l hl hlT b i j hg a y
  have hT0 : S.t₀ ≤ T := (le_max_right _ _).trans hT
  have hTp : 0 < T := ht0.trans_le hT0
  let w := (2*n+1)*T - n*(l+l)
  have hnl : (n:ℝ)*(l+l) ≤ n*(T+T) := by gcongr
  have hw : T ≤ w := by simp only [w]; linarith
  have hwm : w ≤ (2*n+1)*T := by
    have : 0 ≤ (n:ℝ)*(l+l) := by positivity
    simp only [w]; linarith
  have hwp : 0 < w := hTp.trans_le hw
  have hBw := hS.pos w hwp
  have hBT := hS.pos T hTp
  have rest : ∀ a, 1/2 ≤ odds (P.map f) a w (v 0) (G*S.B w) {y} {y} := by
    intro a
    have h1 := odds_reads a w (v 0) (G*S.B w) {y} {y}
    unfold odds
    have h3 : (P.map f).real (links_read a w (v 0) (G*S.B w) {y} {y} univ).chooseᶜ ≤ 1/2 := by
      rw [measureReal_def,Measure.map_apply mf h1.1.compl]
      refine le_trans ?_ ((hprob w (hT0.trans hw) a y u hu).trans hu')
      refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
      filter_upwards [reg] with x hx hmem hcc
      refine hmem ((h1.2 _ hx).mpr ?_)
      rintro i rfl j rfl
      have h0 : |(j:ℝ)-j| ≤ 1*S.W w := by
        rw [sub_self,abs_zero,one_mul]; exact sq_nonneg _
      obtain ⟨p,hp,hs,hf,hl⟩ := hT₁ w ((le_max_left _ _).trans (hT.trans hw)) a j _ hcc j j h0 h0
      exact ⟨p,⟨hp,fun _ _ => mem_univ _⟩,hs,hf,hl⟩
    rw [probReal_compl_eq_one_sub h1.1] at h3
    linarith
  have key := repeated hR law cut st hl hwp hζ.le hg rest n a
  rw [show (n:ℝ)*(l+l)+w = (2*n+1)*T by simp only [w]; ring] at key
  refine key.trans (odds_le hR fun X _ hx i hi j hj => ?_)
  obtain ⟨p,hp,h1,h2,h3⟩ := hx i hi j hj
  refine ⟨p,hp,h1,h2,h3.trans ?_⟩
  have hmT : 0 < (2*n+1)*T := by positivity
  have hB1 : S.B w ≤ S.B ((2*n+1)*T) := hS.mono (mem_Ioi.mpr hwp) (mem_Ioi.mpr hmT) hwm
  have hB2 : S.B ((2*n+1)*T) ≤ ρ*(n:ℝ)^S.b*S.B T := by
    have h4 := (hS.ratios T ((2*n+1)*T) hT0 (le_mul_of_one_le_left hTp.le (by linarith))).2.1
    rw [mul_div_cancel_right₀ _ hTp.ne',div_le_iff₀ hBT] at h4
    refine h4.trans (mul_le_mul_of_nonneg_right ?_ hBT.le)
    have h5 : (2*(n:ℝ)+1)^S.b ≤ (3*(n:ℝ))^S.b :=
      Real.rpow_le_rpow (by positivity) (by linarith) hb0
    rw [Real.mul_rpow (by norm_num) (by positivity)] at h5
    calc _ ≤ S.R*((3:ℝ)^S.b*(n:ℝ)^S.b) :=
          mul_le_mul_of_nonneg_left h5 (zero_le_one.trans hS.R_ge)
      _ = _ := by simp only [ρ]; ring
  have h6 : (H+G)*S.B ((2*n+1)*T) ≤ 2*η*n*S.B T := by
    calc _ ≤ (H+G)*(ρ*(n:ℝ)^S.b*S.B T) := by gcongr
      _ = (H+G)*ρ*(n:ℝ)^S.b*S.B T := by ring
      _ ≤ _ := by gcongr
  have h7 := mul_le_mul_of_nonneg_left hB1 hG.le
  linarith

end TetrominoDeposition.Sh.Crossing.Confined.Gain
