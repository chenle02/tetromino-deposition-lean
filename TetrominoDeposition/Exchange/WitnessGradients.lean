/-
Le Chen. E:tt-gradients at every cut, from the ordinary intervals. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.WitnessGradient
public import TetrominoDeposition.Exchange.WitnessScale
public import TetrominoDeposition.Exchange.WitnessTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical

namespace TetrominoDeposition.Exchange.Weights

open Shells PriceSample PriceTable
open Shells.Variables (Scales)
open Graphical (Counts good Time chain)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

lemma union_bound {ι : Type*} (s : Finset ι) {f : ι → Set Ω} {q : ℝ}
    (h : ∀ i ∈ s, P (f i) ≤ ENNReal.ofReal q) :
    P (⋃ i ∈ s, f i) ≤ ENNReal.ofReal (s.card*q) := by
  refine (measure_biUnion_finset_le s f).trans ((Finset.sum_le_card_nsmul s _ _ h).trans ?_)
  rw [nsmul_eq_mul,ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]

lemma add_bound {s t : Set Ω} {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h : P s ≤ ENNReal.ofReal p) (g : P t ≤ ENNReal.ofReal q) :
    P (s ∪ t) ≤ ENNReal.ofReal (p+q) := by
  rw [ENNReal.ofReal_add hp hq]
  exact (measure_union_le _ _).trans (add_le_add h g)

/-- The sites and times of the experiment lie in a box of size n². -/
lemma box_size {ζ : ℝ} (hζ : 0 < ζ) (hζ' : ζ < 1/2) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C*(n:ℝ)^(1+ζ)+8 ≤ (n:ℝ)^2 := by
  filter_upwards [((tendsto_rpow_atTop (show 0 < 1-ζ by linarith)).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop (C+8),eventually_ge_atTop 1] with n h1 h2
  have hn : (1:ℝ) ≤ n := by exact_mod_cast h2
  have h3 : 1 ≤ (n:ℝ)^(1+ζ) := Real.one_le_rpow hn (by linarith)
  have h4 : (n:ℝ)^2 = (n:ℝ)^(1-ζ)*(n:ℝ)^(1+ζ) := by
    rw [← Real.rpow_add (by linarith),show 1-ζ+(1+ζ) = ((2:ℕ):ℝ) by push_cast; ring,
      Real.rpow_natCast]
  rw [h4]
  have h5 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ (n:ℝ)^(1+ζ) by linarith)
  simp only [Function.comp_apply] at h5
  linarith

variable [IsProbabilityMeasure P] {N : Ω → Counts} {B : Ω → Cell.Bits}

/-- L:tt-gradients for the physical family. -/
theorem gradients {α : unitInterval} (hα : 0 < α) (hcl : MarkedClocks α P N B) {S : Scales}
    {v : ℝ → ℝ} (hS : S.Physical v)
    (hO : Diameter.Ordinary (P.prod P)
      (Prod.map (Cell.stored N B) (Cell.stored N B)) S (v 0)) :
    ∃ β : ℝ, 0 < β ∧ ∀ (ζ : ℝ) (G : Set Ω), 0 < ζ → ζ < 1/2 → GoodSet P N B ζ G →
      ∀ C J : ℝ, 1 ≤ C → 0 < J → ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
        P {ω | ¬GradientsAt (N ω) (B ω) ((n:ℝ)^(1+ζ)) C (Real.log (2+n)^β)} ≤
          ENNReal.ofReal (K*(n:ℝ)^(-J)) := by
  obtain ⟨C₁,k₀,m₀,hC₁,hE⟩ := hO 1 le_rfl
  obtain ⟨d,hd,hcon⟩ := Cell.connection_bound (Cell.cell_inputs hcl) (Cell.cell_interacts hα)
  have ht0 : 0 < S.t₀ := one_pos.trans_le hS.t₀_ge
  have hW0 : 0 < S.W S.t₀ := pow_pos (hS.pos _ ht0) 2
  have hK : 0 ≤ 5+Real.log (4+1/S.W S.t₀) := by
    have h1 : 0 < 1/S.W S.t₀ := by positivity
    have := Real.log_nonneg (show 1 ≤ 4+1/S.W S.t₀ by linarith)
    linarith
  set K := 5+Real.log (4+1/S.W S.t₀) with hKd
  obtain ⟨A,X,-,hT⟩ := tuned hS hd (by linarith : (0:ℝ) ≤ C₁) hK k₀ m₀
  refine ⟨((A+1:ℕ):ℝ),by positivity,fun ζ G hζ hζ' hG C J hC hJ =>
    ⟨30*(C₁+2),by positivity,?_⟩⟩
  filter_upwards [ell_tendsto.eventually_ge_atTop X,eventually_ge_atTop 1,rare_power hJ.le,
    ell_power (A+1) d,box_size hζ hζ' C] with n hX hn1 hrare hpow hbox
  obtain ⟨w,w1,w2,w3,w4,w5,w6⟩ := hT (ell n) hX
  have hn : (1:ℝ) ≤ n := by exact_mod_cast hn1
  have hl := ell_ge hn1
  have hw1 : (1:ℝ) ≤ w := by exact_mod_cast w1
  have hWw : 0 ≤ S.W w := (pow_pos (hS.pos _ (ht0.trans_le w2)) 2).le
  set Q : ℕ := n^2 with hQ
  have hQr : (Q:ℝ) = (n:ℝ)^2 := by rw [hQ]; push_cast; rfl
  have hQ1 : (1:ℝ) ≤ Q := by rw [hQr]; exact one_le_pow₀ hn
  set ρ := C₁*(K*ell n^2)^k₀*S.W w with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hρQ : ρ ≤ Q := by
    have h1 : d*w ≤ d*ell n^(A+1) := mul_le_mul_of_nonneg_left (by linarith) hd.le
    have h2 : (n:ℝ) ≤ (n:ℝ)^2 := by nlinarith
    rw [hQr]
    nlinarith [sq_nonneg (ell n)]
  set e := Real.exp (-ell n^2) with he
  have he0 : 0 ≤ e := (Real.exp_pos _).le
  let lo (c : ℕ) : Time := ((c-w:ℕ):Time)
  let Far (c : ℕ) (y : ℤ) : Set Ω := {ω | w ≤ c ∧ ω ∈ G ∧ ∃ p, Exit (N ω) (B ω) (c:Time) y p ∧
    ρ < |(y:ℝ) - p.site (before (-(lo c:ℝ)))|}
  let Slow (c : ℕ) (y : ℤ) : Set Ω := {ω | chain (N ω) (lo c) (200*w+1) y (Ioc (lo c) (c:Time))}
  let Miss (c : ℕ) (x z : ℤ) : Set Ω := {ω | |((z-x:ℤ):ℝ)| ≤ ρ+3 ∧
    ¬0 ≤ Cell.passage (N ω) (Cell.marks (B ω)) (lo c) (lo c+(w-1:ℕ)) z x}
  let I := Finset.Icc (-(Q:ℤ)) Q
  let I₂ := Finset.Icc (-(2*Q:ℤ)) (2*Q)
  let Bad : Set Ω := Gᶜ ∪ ⋃ c ∈ Finset.range (Q+1), ⋃ y ∈ I,
    ((Far c y ∪ Slow c y) ∪ ⋃ z ∈ I₂, Miss c y z)
  have mem_I {y : ℤ} (h : |(y:ℝ)| ≤ Q) : y ∈ I := by
    obtain ⟨h1,h2⟩ := abs_le.mp h
    exact Finset.mem_Icc.mpr ⟨by exact_mod_cast h1,by exact_mod_cast h2⟩
  have hsub : {ω | ¬GradientsAt (N ω) (B ω) ((n:ℝ)^(1+ζ)) C (Real.log (2+n)^((A+1:ℕ):ℝ))} ⊆
      Bad := by
    intro ω hω
    by_contra hb
    refine hω ?_
    simp only [Bad,mem_union,mem_iUnion,not_or,not_exists,mem_compl_iff,not_not] at hb
    obtain ⟨hgG,hb⟩ := hb
    have hg := hG.2.2.1 ω hgG
    have hR : Real.log (2+n)^((A+1:ℕ):ℝ) = ell n^(A+1) := Real.rpow_natCast _ _
    intro t t0 tN x x' hx hxx
    set r : Time := ((n:ℝ)^(1+ζ)-t).toNNReal with hr
    have hrr : (r:ℝ) = (n:ℝ)^(1+ζ)-t := Real.coe_toNNReal _ (by linarith)
    set c := ⌈(r:ℝ)⌉₊ with hc
    have c1 : (r:ℝ) ≤ c := Nat.le_ceil _
    have c2 : (c:ℝ) < r+1 := Nat.ceil_lt_add_one r.coe_nonneg
    have hNC : (n:ℝ)^(1+ζ) ≤ C*(n:ℝ)^(1+ζ) := le_mul_of_one_le_left (by positivity) hC
    have hcQ : c ∈ Finset.range (Q+1) := by
      have : (c:ℝ) ≤ Q := by rw [hQr]; linarith
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (by exact_mod_cast this))
    have hrc : r ≤ (c:Time) := by rw [← NNReal.coe_le_coe,NNReal.coe_natCast]; exact c1
    have near {y u : ℤ} (hy : |(y:ℝ)| ≤ Q) (hu : |(u:ℝ)| ≤ Q) (hyu : |((y-u:ℤ):ℝ)| ≤ 3) :
        cont (N ω) (B ω) r y ≤ cont (N ω) (B ω) r u + ell n^(A+1) := by
      have b1 := (hb c hcQ y (mem_I hy)).1
      have b2 := (hb c hcQ u (mem_I hu)).2
      have hs : ¬chain (N ω) (lo c) (200*w+1) y (Ioc (lo c) (c:Time)) := b1.2
      have hkw : ((200*w:ℕ):ℝ) = 200*(w:ℝ) := by push_cast; rfl
      by_cases hwc : w ≤ c
      · have h1 : lo c+((w-1:ℕ):Time) ≤ r := by
          rw [← NNReal.coe_le_coe]
          simp only [lo,NNReal.coe_add,NNReal.coe_natCast]
          rw [Nat.cast_sub hwc,Nat.cast_sub w1]
          push_cast
          linarith
        have h2 := gradient_one (b := B ω) (x := u) (y := y) (ρ := ρ) hg h1 hrc hs
          (fun p hp => not_lt.mp fun h => b1.1 ⟨hwc,hgG,p,hp,h⟩) (fun z hz => by
            by_contra h0
            obtain ⟨z1,z2⟩ := abs_le.mp hz
            obtain ⟨y1,y2⟩ := abs_le.mp hy
            push_cast at hyu
            obtain ⟨u1,u2⟩ := abs_le.mp hyu
            refine b2 z (Finset.mem_Icc.mpr ⟨?_,?_⟩) ⟨?_,h0⟩
            · have : -(2*(Q:ℝ)) ≤ z := by linarith
              exact_mod_cast this
            · have : (z:ℝ) ≤ 2*Q := by linarith
              exact_mod_cast this
            · push_cast
              exact abs_le.mpr ⟨by linarith,by linarith⟩)
        rw [hkw] at h2
        linarith
      · have h0 : lo c = 0 := by
          change ((c-w:ℕ):Time) = 0
          rw [Nat.sub_eq_zero_of_le (not_le.mp hwc).le,Nat.cast_zero]
        rw [h0] at hs
        have h1 := cont_short (b := B ω) hg hs
        rw [hkw] at h1
        linarith [cont_mono (b := B ω) (y := y) hg hrc,cont_nonneg (b := B ω) (r := r) (y := u) hg]
    have hx1 : |(x:ℝ)| ≤ Q := by rw [hQr]; linarith
    have hxx' : |((x'-x:ℤ):ℝ)| ≤ 3 := by exact_mod_cast hxx
    have hx2 : |(x':ℝ)| ≤ Q := by
      push_cast at hxx'
      have := abs_add_le ((x':ℝ)-x) x
      rw [sub_add_cancel] at this
      rw [hQr]; linarith
    have hxx2 : |((x-x':ℤ):ℝ)| ≤ 3 := by
      push_cast at hxx' ⊢
      rwa [abs_sub_comm]
    dsimp only
    rw [hR,cont_coe hg,cont_coe hg,← WithBot.coe_add,← WithBot.coe_add]
    exact ⟨WithBot.coe_le_coe.mpr (near hx2 hx1 hxx'),WithBot.coe_le_coe.mpr (near hx1 hx2 hxx2)⟩
  have hsB : 0 ≤ S.B w := (hS.pos _ (ht0.trans_le w2)).le
  have pFar (c : ℕ) (hc : c ∈ Finset.range (Q+1)) (y : ℤ) (hy : y ∈ I) :
      P (Far c y) ≤ ENNReal.ofReal (C₁*e) := by
    by_cases hwc : w ≤ c
    swap
    · rw [show Far c y = ∅ from eq_empty_of_forall_notMem fun ω h => hwc h.1,measure_empty]
      exact bot_le
    have hwc' : (w:ℝ) ≤ c := by exact_mod_cast hwc
    have hcT : (((c:ℕ):Time):ℝ) = c := NNReal.coe_natCast c
    have hcQ : (c:ℝ) ≤ (n:ℝ)^2 := by
      rw [← hQr]; exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hc)
    have hp := param_le hn1 hW0 hw1 (Nat.cast_nonneg c) hcQ
    have hp0 : 0 ≤ ell n^2 + Real.log (2+(c:ℝ)/w) +
        Real.log (2+(1+(n:ℝ)^2/S.W S.t₀)+1) := by
      have q1 : 0 ≤ (c:ℝ)/w := by positivity
      have q2 : 0 ≤ (n:ℝ)^2/S.W S.t₀ := by positivity
      have := Real.log_nonneg (show 1 ≤ 2+(c:ℝ)/w by linarith)
      have := Real.log_nonneg (show 1 ≤ 2+(1+(n:ℝ)^2/S.W S.t₀)+1 by linarith)
      positivity
    have hy' : |(y:ℝ)| ≤ Q := by
      obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hy
      exact abs_le.mpr ⟨by exact_mod_cast h1,by exact_mod_cast h2⟩
    have hWc := width_mono hS (w2.trans hwc')
    have hfit : |(y:ℝ)| ≤ (1+(n:ℝ)^2/S.W S.t₀)*S.W c := by
      have h1 : (n:ℝ)^2 = (n:ℝ)^2/S.W S.t₀*S.W S.t₀ := by field_simp
      have h2 : (n:ℝ)^2/S.W S.t₀*S.W S.t₀ ≤ (n:ℝ)^2/S.W S.t₀*S.W c := by gcongr
      rw [hQr] at hy'
      linarith
    have h := hE (-(((c:ℕ):Time):ℝ)) ((c:ℕ):Time) w (1+(n:ℝ)^2/S.W S.t₀) (ell n^2) w2
      (by rw [hcT]; exact hwc') (by have : 0 ≤ (n:ℝ)^2/S.W S.t₀ := by positivity
                                    linarith) (one_le_pow₀ hl)
      (by rw [hcT]
          exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp0 hp m₀) (by linarith)).trans w4)
      (point y).size (.free (point y).site) (fun _ => by rw [hcT]; exact hfit) (point y).offer
    refine (measure_mono ?_).trans (far_prob (a := lo c) (c := ((c:ℕ):Time)) (y := y)
      hG.2.2.1 hsB (Nat.cast_nonneg w) (by rw [hcT]; exact hwc')
      (by rw [hcT]; simp only [lo,NNReal.coe_natCast]; exact Nat.cast_sub hwc) h)
    rintro ω ⟨-,h1,p,h2,h3⟩
    refine ⟨h1,p,h2,lt_of_le_of_lt ?_ h3⟩
    rw [hcT,hρ]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp0 hp k₀) (by linarith)) hWw
  have pSlow (c : ℕ) (y : ℤ) : P (Slow c y) ≤ ENNReal.ofReal e := by
    have h0 : lo c ≤ ((c:ℕ):Time) := Nat.cast_le.mpr (Nat.sub_le _ _)
    have h1 : 200*((((c:ℕ):Time):ℝ)-(lo c:ℝ)) ≤ ((200*w+1:ℕ):ℝ) := by
      have : (c:ℝ) ≤ ((c-w:ℕ):ℝ)+w := by exact_mod_cast (by omega : c ≤ (c-w)+w)
      simp only [lo,NNReal.coe_natCast]
      push_cast at this ⊢
      linarith
    refine (chain_prob hcl.1 h0 h1 (by omega)).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [he,Real.exp_le_exp]
    push_cast
    linarith
  have pMiss (c : ℕ) (x z : ℤ) : P (Miss c x z) ≤ ENNReal.ofReal e := by
    by_cases h : |((z-x:ℤ):ℝ)| ≤ ρ+3
    · refine (measure_mono (show Miss c x z ⊆ _ from fun ω hω => hω.2)).trans (miss_prob hcon ?_)
      rw [Nat.cast_sub w1]
      push_cast at h ⊢
      nlinarith
    · rw [show Miss c x z = ∅ from eq_empty_of_forall_notMem fun ω h1 => h h1.1,measure_empty]
      exact bot_le
  have cI : (I.card:ℝ) = 2*Q+1 := by
    have : (I.card:ℤ) = 2*Q+1 := by
      simp only [I,Int.card_Icc]; rw [Int.toNat_of_nonneg (by omega)]; ring
    exact_mod_cast this
  have cI₂ : (I₂.card:ℝ) = 4*Q+1 := by
    have : (I₂.card:ℤ) = 4*Q+1 := by
      simp only [I₂,Int.card_Icc]; rw [Int.toNat_of_nonneg (by omega)]; ring
    exact_mod_cast this
  have hG0 : P Gᶜ = 0 := hG.2.1
  calc _ ≤ P Bad := measure_mono hsub
    _ ≤ P Gᶜ + P (⋃ c ∈ Finset.range (Q+1), ⋃ y ∈ I,
        ((Far c y ∪ Slow c y) ∪ ⋃ z ∈ I₂, Miss c y z)) := measure_union_le _ _
    _ ≤ 0 + ENNReal.ofReal ((Finset.range (Q+1)).card*(I.card*((C₁*e+e)+I₂.card*e))) := by
        rw [hG0]
        refine add_le_add le_rfl (union_bound _ fun c hc => union_bound _ fun y hy => ?_)
        exact add_bound (by positivity) (by positivity)
          (add_bound (by positivity) he0 (pFar c hc y hy) (pSlow c y))
          (union_bound _ fun z _ => pMiss c y z)
    _ ≤ _ := by
        rw [zero_add]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Finset.card_range,cI,cI₂]
        push_cast
        have h6 : (n:ℝ)^(6:ℕ) = (Q:ℝ)^3 := by rw [hQr]; ring
        rw [h6] at hrare
        have h7 : ((Q:ℝ)+1)*((2*Q+1)*((C₁+1)+(4*Q+1))) ≤ 30*(C₁+2)*(Q:ℝ)^3 := by
          have s1 : (Q:ℝ)+1 ≤ 2*Q := by linarith
          have s2 : 2*(Q:ℝ)+1 ≤ 3*Q := by linarith
          have s3 : (C₁+1)+(4*(Q:ℝ)+1) ≤ (C₁+6)*Q := by nlinarith
          calc _ ≤ (2*(Q:ℝ))*((3*Q)*((C₁+6)*Q)) := by gcongr
            _ = (6*C₁+36)*(Q:ℝ)^3 := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        calc _ = (((Q:ℝ)+1)*((2*Q+1)*((C₁+1)+(4*Q+1))))*e := by ring
          _ ≤ 30*(C₁+2)*(Q:ℝ)^3*e := mul_le_mul_of_nonneg_right h7 he0
          _ = 30*(C₁+2)*((Q:ℝ)^3*e) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hrare (by positivity)

end TetrominoDeposition.Exchange.Weights
