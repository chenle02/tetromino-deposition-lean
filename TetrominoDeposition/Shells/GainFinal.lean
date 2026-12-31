/-
Le Chen. L:tt-return, the contradiction with the shortfall. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.GainReturn

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter

namespace TetrominoDeposition.Shells.GainFinal

open Cell (AxisZ)
open Diameter (panel ClockLaw Bins)
open Variables (Scales)
open Common (site_bounds)
open Free (bin)
open GainLinks GainLaw GainPeak GainBins GainReturn Interior

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {f : Ω → AxisZ} {S : Scales} {v : ℝ → ℝ}

/-- The free-end shortfall in the form used here. -/
def Loss (P : Measure Ω) (f : Ω → AxisZ) (S : Scales) (v : ℝ) : Prop :=
  ∃ δ t₁ c : ℝ, 0 < δ ∧ 0 < c ∧ ∀ t, t₁ ≤ t → ∀ (a : ℝ) (y : ℤ),
    c ≤ P.real {w | ∀ q, panel a t (f w) q → |(q.start:ℝ)-y| ≤ 1*S.B t^2 →
      δ*S.B t ≤ q.cost v}

lemma window_connected (y r : ℝ) : (siteWindow y r).OrdConnected := by
  refine ⟨fun i hi j hj k hk => ?_⟩
  obtain ⟨h1,_⟩ := abs_le.mp (show |(i:ℝ)-y| ≤ r from hi)
  obtain ⟨_,h2⟩ := abs_le.mp (show |(j:ℝ)-y| ≤ r from hj)
  have h3 : (i:ℝ) ≤ k := by exact_mod_cast hk.1
  have h4 : (k:ℝ) ≤ j := by exact_mod_cast hk.2
  change |(k:ℝ)-y| ≤ r
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- No pair of bins is joined at a small cost with probability above p₀. -/
theorem unlikely (mf : Measurable f) (reg : ∀ᵐ w ∂P, RegularAxis (f w))
    (cut : ∀ X, RegularAxis X → Cutting X) (hS : S.Physical v) (hc : Costs P f S v)
    (hR : Repeated P f S (v 0)) (loss : Loss P f S (v 0)) {p₀ : ℝ} (hp₀ : 0 < p₀) :
    ∃ η s₁ : ℝ, 0 < η ∧ η ≤ 1 ∧ S.t₀ ≤ s₁ ∧ ∀ s, s₁ ≤ s → ∀ (a : ℝ) (y : ℤ) (j : ℕ) (i i' : ℤ),
      (P.map f).real (hit S (v 0) a s (η*S.B s) y j i i') ≤ p₀ := by
  obtain ⟨δ,t₁,c,hδ,hc0,hloss⟩ := loss
  obtain ⟨B₀,_,hcost⟩ := hc
  obtain ⟨F,C,k₀,hF,hC,_,hprob⟩ := hcost (1/8) (by constructor <;> norm_num)
  obtain ⟨u,hu,hu'⟩ := exit_tail hC (show (0:ℝ) < p₀/2 by positivity)
  obtain ⟨D,_,hD,hrange⟩ := ForceRange.range (ε := 1/8) hS hF (by norm_num) (by norm_num) hC hu k₀
    1 1 zero_le_one
  let q₀ := min (p₀/2) (1/2)
  have hq₀ : 0 < q₀ := lt_min (by positivity) (by norm_num)
  have hq₁ : q₀ ≤ 1/2 := min_le_right _ _
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (show 0 < c/4 by positivity)
    (show 1-q₀ < 1 by linarith)
  have hk' : (1-q₀)^(k+1) ≤ c/4 :=
    (pow_le_pow_of_le_one (by linarith) (by linarith) (Nat.le_succ k)).trans hk.le
  obtain ⟨K,hK,hrep⟩ := hR (k+1) (Nat.le_add_left 1 k)
  let η := min 1 (δ/(2*K))
  have hη : 0 < η := lt_min one_pos (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hKη : K*η < δ := by
    have h1 : K*η ≤ K*(δ/(2*K)) := mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)
    have h2 : K*(δ/(2*K)) = δ/2 := by field_simp
    linarith
  obtain ⟨s₂,hs₂,hrep⟩ := hrep η D D (c/4) hη (by linarith) le_rfl (by positivity)
  obtain ⟨s₃,hs₃⟩ := eventually_atTop.mp (hrange.and (hS.grow.eventually_ge_atTop 1))
  refine ⟨η,max (max s₂ s₃) t₁,hη,hη1,hs₂.trans ((le_max_left _ _).trans (le_max_left _ _)),?_⟩
  intro s hs a y j i i'
  by_contra! hp
  have hs2 : s₂ ≤ s := ((le_max_left _ _).trans (le_max_left _ _)).trans hs
  obtain ⟨hran,hB1⟩ := hs₃ s (((le_max_right _ _).trans (le_max_left _ _)).trans hs)
  have hst : S.t₀ ≤ s := hs₂.trans hs2
  have hB : 0 < S.B s := by linarith
  have hW : 1 ≤ S.W s := one_le_pow₀ hB1
  let b := a+j*s
  let z : ℤ := y+i*⌈S.W s⌉
  let J := siteWindow z (D*S.W s)
  have start : ∀ x ∈ bin S s y i, |(x:ℝ)-z| ≤ 1*S.W s := by
    intro x hx
    obtain ⟨h1,h2⟩ := hx
    have h3 : x ≤ z+⌈S.W s⌉-1 := by
      have : (i+1)*⌈S.W s⌉ = i*⌈S.W s⌉+⌈S.W s⌉ := by ring
      simp only [z]; omega
    have h4 : (z:ℝ) ≤ x := by exact_mod_cast h1
    have h5 : (x:ℝ) ≤ (z:ℝ)+⌈S.W s⌉-1 := by exact_mod_cast h3
    rw [abs_of_nonneg (by linarith)]
    linarith [Int.ceil_lt_add_one (S.W s)]
  have hAJ : bin S s y i ⊆ J := fun x hx =>
    (start x hx).trans (mul_le_mul_of_nonneg_right hD (by linarith))
  let B := bin S s y i' ∩ J
  obtain ⟨E,hE⟩ := joined_read (v 0) b s (η*S.B s) (bin S s y i) B J
  have hh := hit_reads S (v 0) a s (η*S.B s) y j i i'
  have h1 : p₀/2 ≤ P.real (f ⁻¹' E) := by
    rw [measureReal_def,Measure.map_apply mf hh.1] at hp
    have h2 : P.real (f ⁻¹' hit S (v 0) a s (η*S.B s) y j i i') ≤ P.real (f ⁻¹' E) +
        P.real {w | ¬ CostComparison S (v 0) F (1/8) C k₀ b s z u (f w)} := by
      refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
        (measureReal_union_le _ _)
      filter_upwards [reg] with w hw hx
      by_cases hcc : CostComparison S (v 0) F (1/8) C k₀ b s z u (f w)
      · refine .inl ((hE.2 _ hw).mpr ?_)
        obtain ⟨p,hp1,hp2,hp3,-,hp4⟩ := (hh.2 _ hw).mp hx
        have hcst : p.cost (v 0) ≤ 1*S.B s := (peak_cost (cut _ hw) hp1.1 hp4).trans
          (mul_le_mul_of_nonneg_right hη1 hB.le)
        have hconf := hran b z _ (cut _ hw) hcc p hp1.1 (by rw [hp1.2.1]; exact le_rfl)
          (by rw [hp1.2.2]; exact le_rfl) (start _ hp2) hcst
        exact ⟨p,hp1,hp2,⟨hp3,hconf _ ⟨hp1.1.2.1,hp1.1.2.2.1,le_rfl⟩⟩,hconf,hp4⟩
      · exact .inr hcc
    have h3 := (hprob s hst b z u hu).trans hu'
    have hp' : p₀ < P.real (f ⁻¹' hit S (v 0) a s (η*S.B s) y j i i') := hp
    linarith
  have hBne : B.Nonempty := by
    by_contra hne
    have h2 : P.real (f ⁻¹' E) ≤ P.real (∅ : Set Ω) := by
      refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
      filter_upwards [reg] with w hw hx
      obtain ⟨p,-,-,h3,-⟩ := (hE.2 _ hw).mp hx
      exact absurd ⟨_,h3⟩ hne
    rw [measureReal_empty] at h2
    linarith
  have hAne : (bin S s y i).Nonempty := by
    have hm : 0 < ⌈S.W s⌉ := Int.ceil_pos.mpr (by linarith)
    exact ⟨z,le_rfl,by have : (i+1)*⌈S.W s⌉ = i*⌈S.W s⌉+⌈S.W s⌉ := by ring
                       simp only [z]; omega⟩
  have h2 : P.real {w | ¬ JoinedIn (v 0) b s (η*S.B s) (bin S s y i) B J (f w)} ≤ 1-q₀ := by
    have h3 : P.real {w | ¬ JoinedIn (v 0) b s (η*S.B s) (bin S s y i) B J (f w)} ≤
        P.real (f ⁻¹' E)ᶜ := by
      refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
      filter_upwards [reg] with w hw hx hmem
      exact hx ((hE.2 _ hw).mp hmem)
    rw [probReal_compl_eq_one_sub (mf hE.1)] at h3
    linarith [min_le_left (p₀/2) (1/2)]
  have h3 := hrep s hs2 b z (bin S s y i) B J hAne hBne hAJ inter_subset_right
    (window_connected _ _) hAJ inter_subset_right subset_rfl
  have h4 := (pow_le_pow_left₀ measureReal_nonneg h2 (k+1)).trans hk'
  have h5 : c ≤ P.real {w | ¬ Joined (v 0) b s (K*(η*S.B s)) (bin S s y i) B (f w)} := by
    refine (hloss s ((le_max_right _ _).trans hs) b z).trans
      (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
    filter_upwards [reg] with w hw hx hj
    obtain ⟨p,hp1,hp2,-,hp4⟩ := hj
    have h6 := hx p hp1 (start _ hp2)
    have h7 := peak_cost (cut _ hw) hp1.1 hp4
    have h8 := mul_lt_mul_of_pos_right hKη hB
    linarith
  linarith

/-- Without a connection that gains, a return is made of cheap pieces. -/
theorem likely (mf : Measurable f) (reg : ∀ᵐ w ∂P, RegularAxis (f w))
    (cut : ∀ X, RegularAxis X → Cutting X) (hS : S.Physical v) (hc : Costs P f S v)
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
  obtain ⟨G,hG,hconn⟩ := GainConnect.connect (ε := 1/8) hS hF (by norm_num) hC hu k₀ 1 one_pos
  obtain ⟨A,_,hA,hrange⟩ := ForceRange.range (ε := 1/8) hS hF (by norm_num) (by norm_num) hC hu k₀
    0 G le_rfl
  obtain ⟨N,hN,hNL⟩ := ForceProof.pieces_enough (b := S.b) (L := G*S.R)
    (show S.b < 1 by linarith [hS.b_lt]) (show 0 < η/10 by positivity)
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hR0 : 0 < S.R := zero_lt_one.trans_le hS.R_ge
  let κ := η/(20*(S.R*(2*(N:ℝ))^S.b))
  have hκ : 0 < κ := by positivity
  obtain ⟨ζ,T₁,hζ,hT₁,hbox⟩ := GainBox.box mf reg cut hS hc' (A := A) (θ := 1/8)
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
  have hcon' : w ∉ ({w | ¬ GainBox.Low S (v 0) (2*κ*S.B T) 0 T 0 A (f w)} ∪
    {w | ¬ CostComparison S (v 0) F (1/8) C k₀ (0+T/4) (N*s) ((0:ℤ):ℝ) u (f w)}) := hcon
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

/-- L:tt-return. -/
theorem return_gain (mf : Measurable f) (reg : ∀ᵐ w ∂P, RegularAxis (f w))
    (cut : ∀ X, RegularAxis X → Cutting X) (law : ClockLaw (P.map f))
    (st : Steady (P.map f) (v 0)) (hS : S.Physical v) (hc : Costs P f S v)
    (hB : Bins P f S (v 0)) (hR : Repeated P f S (v 0)) (loss : Loss P f S (v 0)) :
    ReturnGain (P.map f) S (v 0) := by
  intro H hH
  obtain ⟨p₀,s₁,hp₀,_,hrare⟩ := rare mf reg law hS hB
  obtain ⟨η,s₂,hη,hη1,_,hun⟩ := unlikely mf reg cut hS hc hR loss hp₀
  obtain ⟨N,ζ,κ,T₁,hN,hζ,hκ,hT₁,hlike⟩ := likely mf reg cut hS hc hη hη1
  obtain ⟨m,p,T₂,hm,hp,hT₂,hret⟩ := GainRepeat.returns mf reg cut law st hS hc hH hκ hζ
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hm0 : 0 < m := by linarith
  let T₀ := max (max T₁ T₂) (2*N*max s₁ s₂)
  have h0 : S.t₀ ≤ T₀ := hT₁.trans ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨p,m*T₀,hp,h0.trans (le_mul_of_one_le_left (hS.t₀_pos.le.trans h0) hm),?_⟩
  intro t ht a y
  let T := t/m
  have hmT : m*T = t := mul_div_cancel₀ t hm0.ne'
  have hT : T₀ ≤ T := (le_div_iff₀' hm0).mpr ht
  have hTa : T₁ ≤ T := ((le_max_left _ _).trans (le_max_left _ _)).trans hT
  have hTb : T₂ ≤ T := ((le_max_right _ _).trans (le_max_left _ _)).trans hT
  have key : ∃ l, 0 < l ∧ l ≤ T ∧ ∃ b i j,
      ζ ≤ odds (P.map f) b l (v 0) (-(κ*S.B T)) {i} {j} := by
    by_contra! hno
    have h1 := hlike T hTa fun l h1 h2 b i j => hno l h1 h2 b i j
    have hs : max s₁ s₂ ≤ T/(2*N) := (le_div_iff₀ (by positivity)).mpr
      (by rw [mul_comm]; exact (le_max_right _ _).trans hT)
    have h2 := hrare (T/(2*N)) ((le_max_left _ _).trans hs) N hN (0+T/4)
      (η*S.B (T/(2*N))) 0 fun j i i' => hun _ ((le_max_right _ _).trans hs) _ _ _ _ _
    have h3 := measureReal_union_le (μ := P)
      {w | Good S (v 0) (0+T/4) (T/(2*N)) (η*S.B (T/(2*N))) 0 N (f w)}
      {w | ¬ Good S (v 0) (0+T/4) (T/(2*N)) (η*S.B (T/(2*N))) 0 N (f w)}
    rw [show {w | Good S (v 0) (0+T/4) (T/(2*N)) (η*S.B (T/(2*N))) 0 N (f w)} ∪
      {w | ¬ Good S (v 0) (0+T/4) (T/(2*N)) (η*S.B (T/(2*N))) 0 N (f w)} = univ from
        eq_univ_of_forall fun w => em _,probReal_univ] at h3
    have h4 : Real.exp (-1) ≤ 1/2 := by
      rw [Real.exp_neg,inv_eq_one_div]
      exact one_div_le_one_div_of_le two_pos (by linarith [Real.exp_one_gt_d9])
    linarith
  obtain ⟨l,h1,h2,b,i,j,h3⟩ := key
  have h4 := hret T hTb l h1 h2 b i j h3 a y
  rw [hmT] at h4
  have h5 := odds_reads a t (v 0) (-(H*S.B t)) {y} {y}
  refine ⟨_,⟨h5.1,fun X hX => (h5.2 X hX).trans ⟨fun h => ?_,?_⟩⟩,h4⟩
  · obtain ⟨p,hp,h6,h7,h8⟩ := h y rfl y rfl
    exact ⟨p,hp.1,h6,h7,h8⟩
  · rintro ⟨p,hp,h6,h7,h8⟩ _ rfl _ rfl
    exact ⟨p,⟨hp,fun _ _ => mem_univ _⟩,h6,h7,h8⟩

end TetrominoDeposition.Shells.GainFinal
