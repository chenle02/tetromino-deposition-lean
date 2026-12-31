/-
Le Chen. The upper half of the comparison for two prescribed bins. Book, Chapter 16
(L:tt-bins, upper bound).
-/
module

public import TetrominoDeposition.Shells.Costs.MiddlePlace
public import TetrominoDeposition.Shells.Tilted.Split
public import TetrominoDeposition.Shells.Tilted.Lower

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Shells.Costs

open Cell.Chord
open Graphical (Counts Time)
open Variables (Scales)

universe u

lemma scale_large {S : Scales} {v : ℝ → ℝ} (h : S.Physical v) :
    ∃ r₀ : ℝ, S.t₀ ≤ r₀ ∧ ∀ r : ℝ, r₀ ≤ r → 1 ≤ S.B r := by
  have ht₀ : 0 < S.t₀ := zero_lt_one.trans_le h.t₀_ge
  have hB := h.pos _ ht₀
  have hR : 0 < S.R := zero_lt_one.trans_le h.R_ge
  let y := max 1 ((S.R/S.B S.t₀)^(1/S.a))
  have hy : 1 ≤ y := le_max_left _ _
  refine ⟨y*S.t₀,le_mul_of_one_le_left ht₀.le hy,fun r hr => ?_⟩
  have hyr : y ≤ r/S.t₀ := (le_div_iff₀ ht₀).mpr hr
  have h₁ := h.lowerRatio le_rfl ((le_mul_of_one_le_left ht₀.le hy).trans hr)
  have h₂ : S.R/S.B S.t₀ ≤ (r/S.t₀)^S.a := by
    calc S.R/S.B S.t₀ = ((S.R/S.B S.t₀)^(1/S.a))^S.a := by
          rw [← Real.rpow_mul (by positivity),one_div_mul_cancel h.a_pos.ne',Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow (by positivity) ((le_max_right _ _).trans hyr) h.a_pos.le
  have h₃ : S.R*1 ≤ S.R*S.B r := by
    rw [mul_one]
    exact ((div_le_iff₀ hB).mp h₂).trans h₁
  exact le_of_mul_le_mul_left h₃ hR

/-- The number of blocks and their unit of time. -/
lemma block_choice {m : ℕ} (hm : 1 ≤ m) {θ K r : ℝ} (hθ₀ : 0 < θ) (hθ : θ ≤ 1/4)
    (hK : 2*m ≤ K) (hr : 0 < r) :
    ∃ (n : ℕ) (r' : Time), 1 ≤ n ∧ K/(4*m) ≤ n ∧ (n:ℝ)*m ≤ K ∧ r ≤ r' ∧ (r':ℝ) ≤ 2*r ∧
      (n:ℝ)*(m*r') = (1-2*θ)*K*r := by
  have hm₀ : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hm₁ : (0:ℝ) < m := by linarith
  have hK₀ : 0 < K := by linarith
  let y := (1-2*θ)*K/m
  have hy : 1 ≤ y := by rw [le_div_iff₀ hm₁]; nlinarith
  let n := ⌊y⌋₊
  have hn₁ : 1 ≤ n := Nat.le_floor (by exact_mod_cast hy)
  have hn₀ : (1:ℝ) ≤ n := by exact_mod_cast hn₁
  have hn₂ : (n:ℝ) ≤ y := Nat.floor_le (by linarith)
  have hn₃ : y < 2*n := by linarith [Nat.lt_floor_add_one y]
  have h₁ : (n:ℝ)*m ≤ (1-2*θ)*K := (le_div_iff₀ hm₁).mp hn₂
  have h₂ : (1-2*θ)*K < 2*n*m := (div_lt_iff₀ hm₁).mp hn₃
  have hnm : 0 < (n:ℝ)*m := by positivity
  have hθK : 0 < (1-2*θ)*K := by nlinarith
  refine ⟨n,⟨(1-2*θ)*K*r/(n*m),by positivity⟩,hn₁,?_,?_,?_,?_,?_⟩
  · rw [div_le_iff₀ (by positivity)]; nlinarith
  · nlinarith
  · change r ≤ (1-2*θ)*K*r/(n*m)
    rw [le_div_iff₀ hnm]; nlinarith
  · change (1-2*θ)*K*r/(n*m) ≤ 2*r
    rw [div_le_iff₀ hnm]; nlinarith
  · change (n:ℝ)*(m*((1-2*θ)*K*r/(n*m))) = _
    field_simp

/-- The windows which cover the last site of the middle part. -/
lemma window_index {R W y : ℝ} (hW : 0 < W) (hy : |y| ≤ (R+1)*W) :
    ∃ k ∈ Finset.Icc (-(⌊R⌋+2)) (⌊R⌋+2), |y-k*W| ≤ W := by
  let k : ℤ := round (y/W)
  have hk : |y/W-k| ≤ 1/2 := abs_sub_round (y/W)
  refine ⟨k,?_,?_⟩
  · have h₂ : |y/W| ≤ R+1 := by rwa [abs_div,abs_of_pos hW,div_le_iff₀ hW]
    have h₃ : |(k:ℝ)| ≤ |y/W| + |y/W-k| := by
      have := abs_sub (y/W) (y/W-k)
      rwa [sub_sub_cancel] at this
    have h₄ : ((|k|:ℤ):ℝ) < ((⌊R⌋+3:ℤ):ℝ) := by
      push_cast
      linarith [Int.lt_floor_add_one R]
    have h₅ : |k| < ⌊R⌋+3 := by exact_mod_cast h₄
    exact Finset.mem_Icc.mpr (abs_le.mp (by omega))
  · have e : y-k*W = (y/W-k)*W := by rw [sub_mul,div_mul_cancel₀ _ hW.ne']
    rw [e,abs_mul,abs_of_pos hW]
    nlinarith

/-- The three failures together, with one exponent `ν` for all. -/
lemma failure_sum {C₁ c₁ c₂ θ ν₁ : ℝ} {m : ℕ} (hC₁ : 0 < C₁) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hθ : 0 < θ) (hν₁ : 0 < ν₁) (hm : 1 ≤ m) :
    ∃ C c ν : ℝ, 0 < C ∧ 0 < c ∧ 0 < ν ∧ ∀ K n g : ℝ, 1 ≤ K → 1 ≤ θ*K → K/(4*m) ≤ n →
      0 ≤ g → g ≤ 7*K →
      (C₁*Real.exp (-(c₁*(θ*K)^ν₁))+3*Real.exp (-(c₂*n)))+
        g*(C₁*Real.exp (-(c₁*(θ*K)^ν₁))) ≤ C*Real.exp (-(c*K^ν)) := by
  have hm₀ : (1:ℝ) ≤ m := by exact_mod_cast hm
  let ν := min ν₁ 1
  have hν : 0 < ν := lt_min hν₁ one_pos
  let c₀ := min (c₁*θ^ν) (c₂/(4*m))
  have hc₀ : 0 < c₀ := by positivity
  obtain ⟨A,hA,hdec⟩ := Tilted.power_decay (half_pos hc₀) hν 1
  refine ⟨8*C₁*A+3,c₀/2,ν,by positivity,by positivity,hν,?_⟩
  intro K n g hK₅ hK₁ hn₂ hg₀ hg
  have hK₀ : 0 < K := by linarith
  set E₀ := Real.exp (-(c₀*K^ν)) with hE₀
  have hE : 0 < E₀ := Real.exp_pos _
  have q₁ : Real.exp (-(c₁*(θ*K)^ν₁)) ≤ E₀ := by
    refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    calc c₀*K^ν ≤ c₁*θ^ν*K^ν := by gcongr; exact min_le_left _ _
      _ = c₁*(θ*K)^ν := by rw [Real.mul_rpow hθ.le hK₀.le]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hK₁ (min_le_left _ _)) hc₁.le
  have q₂ : Real.exp (-(c₂*n)) ≤ E₀ := by
    refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    have h₁ : K^ν ≤ K := by
      calc K^ν ≤ K^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hK₅ (min_le_right _ _)
        _ = K := Real.rpow_one K
    calc c₀*K^ν ≤ c₂/(4*m)*K :=
          mul_le_mul (min_le_right _ _) h₁ (by positivity) (by positivity)
      _ = c₂*(K/(4*m)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hn₂ hc₂.le
  let t := Real.exp (-(c₀/2*K^ν))
  have ht : 0 < t := Real.exp_pos _
  have ht₁ : t ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have htt : E₀ = t*t := by
    simp only [t]; rw [← Real.exp_add,hE₀]; congr 1; ring
  have hKt : K*t ≤ A := by
    have := hdec K hK₅; rwa [pow_one] at this
  calc _ ≤ (C₁*E₀+3*E₀)+7*K*(C₁*E₀) := by gcongr
    _ ≤ (K*C₁+3+7*K*C₁)*E₀ := by
        have := mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hC₁.le hK₅) hE.le
        linarith
    _ = 8*C₁*(K*t)*t+3*t*t := by rw [htt]; ring
    _ ≤ 8*C₁*A*t+3*1*t := by gcongr
    _ = _ := by ring

/-- The dual function at the slope between two sites and between the centres. -/
lemma slope_cost {S : Scales} {v : ℝ → ℝ} (h : Dual.Standing S v) {r K D P₀ ξ : ℝ}
    (hr : 0 < r) (hK : 1 ≤ K) (hP : 1 ≤ P₀) (hξ : 0 < ξ) (hKP : 8*P₀/ξ ≤ K)
    {z₁ z₂ x y : ℝ} (hz : |z₁-z₂| ≤ D*K*S.B r^2) (hx : |x-z₁| ≤ S.B r^2)
    (hy : |y-z₂| ≤ S.B r^2)
    (hc : ∀ q' : ℝ, |q'| ≤ (D+2)*S.u r → r*Dual.phi v ((z₂-z₁)/(K*r)) ≤
      r*Dual.phi v q'+(ξ/4+P₀*(|(z₂-z₁)/(K*r)-q'|/S.u r))*S.B r) :
    K*r*Dual.phi v ((z₂-z₁)/(K*r)) ≤ K*r*Dual.phi v ((y-x)/(K*r))+ξ/2*K*S.B r := by
  have hK₀ : 0 < K := by linarith
  have hKr : 0 < K*r := by positivity
  have hB := h.B_pos hr
  have hu := h.u_pos hr
  set W := S.B r^2 with hW
  have hW₀ : 0 < W := by positivity
  have hKW : W ≤ K*W := le_mul_of_one_le_left hW₀.le hK
  have slope : ∀ d E : ℝ, |d| ≤ E*K*W → |d/(K*r)| ≤ E*S.u r := by
    intro d E hE
    rw [abs_div,abs_of_pos hKr,div_le_iff₀ hKr,Dual.u_eq]
    refine hE.trans (le_of_eq ?_)
    rw [← hW]
    field_simp
  have hxy : |(z₂-z₁)-(y-x)| ≤ 2*W := by
    have e₁ : (z₂-z₁)-(y-x) = (x-z₁)-(y-z₂) := by ring
    rw [e₁]
    exact (abs_sub _ _).trans (by linarith)
  have hq : |(y-x)/(K*r)| ≤ (D+2)*S.u r := by
    refine slope _ _ ?_
    have e₁ : y-x = (z₂-z₁)-((z₂-z₁)-(y-x)) := by ring
    rw [e₁]
    refine (abs_sub _ _).trans ?_
    rw [abs_sub_comm z₂ z₁]
    linarith
  have hqq : |(z₂-z₁)/(K*r)-(y-x)/(K*r)| ≤ 2/K*S.u r := by
    rw [← sub_div]
    refine slope _ _ ?_
    rwa [div_mul_cancel₀ _ hK₀.ne']
  have hP' : P₀*(|(z₂-z₁)/(K*r)-(y-x)/(K*r)|/S.u r) ≤ ξ/4 := by
    have h₂ : P₀*(2/K) ≤ ξ/4 := by
      rw [div_le_iff₀ hξ] at hKP
      rw [← mul_div_assoc,div_le_iff₀ hK₀]
      linarith
    exact (mul_le_mul_of_nonneg_left ((div_le_iff₀ hu).mpr hqq) (by linarith)).trans h₂
  have h₁ := mul_le_mul_of_nonneg_left (hc _ hq) hK₀.le
  have h₅ := mul_le_mul_of_nonneg_right (add_le_add_right hP' (ξ/4))
    (by positivity : 0 ≤ K*S.B r)
  linarith

theorem upper_bins (shift : AxisShift.{u}) (joins : Ring.Joins.{u}) {α : unitInterval}
    (hα : 0 < (α:ℝ)) {S : Scales} {v : ℝ → ℝ} (h : Dual.Standing S v)
    (hv : Cell.CommonVelocityOn.{u} α v) (hF : Cell.FixedTailBounds.{u} α v S.B)
    (hM : Tilted.MeanLimit.{u} α S v) (hd : Ring.Join.Directions.{u} α (v 0) S.B)
    {D ξ : ℝ} (hD : 0 < D) (hξ : 0 < ξ) :
    ∃ C c ν K₀ r₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < ν ∧ 1 ≤ K₀ ∧ S.t₀ ≤ r₀ ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (M : Ω → Cell.Bits), MarkedClocks α P N M →
        let f := Prod.map (Cell.stored N M) (Cell.stored N M)
        ∀ K r e z₁ z₂ : ℝ, K₀ ≤ K → r₀ ≤ r → |z₁-z₂| ≤ D*K*S.B r^2 →
          (P.prod P).real {w | ¬ ∀ (a b : Layer) (x y : ℤ),
            IsLayer none a → IsLayer none b → time a = e → time b = e+K*r →
            |(x:ℝ)-z₁| ≤ S.B r^2 → |(y:ℝ)-z₂| ≤ S.B r^2 →
            Connected (f w) (v 0) a b x y
              (K*r*Dual.phi v (((y:ℝ)-x)/(K*r))+ξ*K*S.B r)} ≤ C*Real.exp (-(c*K^ν)) := by
  obtain ⟨C₁,c₁,ν₁,r₁,hC₁,hc₁,hν₁,hJ⟩ := Tilted.long_join shift joins hα
    (Tilted.ratios h.physical) hv hd (D := 2*D+3) (by linarith)
  let θ := min (1/4) (ξ/(8*C₁))
  have hθ₀ : 0 < θ := by positivity
  have hθ : θ ≤ 1/4 := min_le_left _ _
  have hθC : 2*(C₁*θ) ≤ ξ/4 := by
    have : C₁*θ ≤ C₁*(ξ/(8*C₁)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC₁.le
    rw [show C₁*(ξ/(8*C₁)) = ξ/8 by field_simp] at this
    linarith
  let η := min (ξ/8) (θ/2)
  have hη₀ : 0 < η := by positivity
  have hη₁ : 2*η ≤ ξ/4 := by linarith [min_le_left (ξ/8) (θ/2)]
  have hη₂ : 2*η ≤ θ := by linarith [min_le_right (ξ/8) (θ/2)]
  obtain ⟨m,c₂,n₀,r₂,hm,hc₂,hr₂,hmid⟩ := middle.{u} hα hv h.physical hF hM
    (Q := 2*(D+2)) (by positivity) hη₀
  obtain ⟨P₀,r₃,hP,hr₃,hphi⟩ := phi_close h (Q := D+2) (by positivity)
    (by positivity : 0 < ξ/4)
  obtain ⟨r₄,hr₄,hlarge⟩ := scale_large h.physical
  have hm₀ : (1:ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨C,c,ν,hC,hc,hν,hsum⟩ := failure_sum hC₁ hc₁ hc₂ hθ₀ hν₁ hm
  refine ⟨C,c,ν,max (max (1/θ) (2*m)) (max (4*m*n₀) (8*P₀/ξ)),
    max (max r₁ r₂) (max r₃ r₄),hC,hc,hν,?_,?_,?_⟩
  · refine le_trans ?_ ((le_max_right _ _).trans (le_max_left _ _)); linarith
  · exact hr₂.trans ((le_max_right _ _).trans (le_max_left _ _))
  intro Ω _ P _ N M hk f K r e z₁ z₂ hK hr hz
  have hK₁ : 1 ≤ θ*K := by
    have := ((le_max_left _ _).trans (le_max_left _ _)).trans hK
    rw [div_le_iff₀ hθ₀] at this; linarith
  have hK₂ : 2*m ≤ K := ((le_max_right _ _).trans (le_max_left _ _)).trans hK
  have hK₃ : 4*m*n₀ ≤ K := ((le_max_left _ _).trans (le_max_right _ _)).trans hK
  have hK₄ : 8*P₀/ξ ≤ K := ((le_max_right _ _).trans (le_max_right _ _)).trans hK
  have hK₅ : 1 ≤ K := by linarith
  have hK₀ : 0 < K := by linarith
  have hrr₁ : r₁ ≤ r := ((le_max_left _ _).trans (le_max_left _ _)).trans hr
  have hrr₂ : r₂ ≤ r := ((le_max_right _ _).trans (le_max_left _ _)).trans hr
  have hrr₃ : r₃ ≤ r := ((le_max_left _ _).trans (le_max_right _ _)).trans hr
  have hrr₄ : r₄ ≤ r := ((le_max_right _ _).trans (le_max_right _ _)).trans hr
  have hrt : S.t₀ ≤ r := hr₂.trans hrr₂
  have hr' : 0 < r := h.t₀_pos.trans_le hrt
  have hB₁ := hlarge r hrr₄
  have hB : 0 < S.B r := by linarith
  have hu := h.u_pos hr'
  set W := S.B r^2 with hW
  have hW₁ : 1 ≤ W := one_le_pow₀ hB₁
  have hW₀ : 0 < W := by linarith
  have hur : S.u r = W/r := rfl
  obtain ⟨ρ,_,hρ,-⟩ := build_model hk
  obtain ⟨n,s,hn₁,hn₂,hn₃,hs₁,hs₂,hT⟩ := block_choice hm hθ₀ hθ hK₂ hr'
  have hs₀ : (0:ℝ) < s := by linarith
  have hBs : S.B s ≤ 2*S.B r := by
    have h₁ := (div_le_iff₀ hB).mp (h.physical.ratios r s hrt hs₁).2.2
    refine h₁.trans (mul_le_mul_of_nonneg_right ?_ hB.le)
    rw [Real.sqrt_le_left (by norm_num)]
    exact ((div_le_iff₀ hr').mpr hs₂).trans (by norm_num)
  have hBs' := h.B_mono hr' hs₁
  have hWs : S.W s ≤ 2*W := by
    have h₁ := (div_le_iff₀ hB).mp (h.physical.ratios r s hrt hs₁).2.2
    have h₂ : (Real.sqrt (s/r)*S.B r)^2 = s/r*W := by
      rw [mul_pow,Real.sq_sqrt (by positivity)]
    calc S.W s = S.B s^2 := rfl
      _ ≤ (Real.sqrt (s/r)*S.B r)^2 := pow_le_pow_left₀ (h.B_pos hs₀).le h₁ 2
      _ = s/r*W := h₂
      _ ≤ 2*W := mul_le_mul_of_nonneg_right ((div_le_iff₀ hr').mpr hs₂) hW₀.le
  -- the slope between the centres
  let q₀ := (z₂-z₁)/(K*r)
  have hKr : 0 < K*r := by positivity
  have slope : ∀ d E : ℝ, |d| ≤ E*K*W → |d/(K*r)| ≤ E*S.u r := by
    intro d E hE
    rw [abs_div,abs_of_pos hKr,div_le_iff₀ hKr,hur]
    refine hE.trans (le_of_eq ?_)
    field_simp
  have hq₀ : |q₀| ≤ D*S.u r := slope _ _ (by rwa [abs_sub_comm])
  have hq₁ : |q₀| ≤ (D+2)*S.u r := hq₀.trans (by linarith only [hu])
  have hq₂ : |q₀| ≤ 2*(D+2)*S.u s := by
    have h₁ : S.u r ≤ 2*S.u s := by
      rw [hur,Dual.u_eq,← mul_div_assoc,div_le_div_iff₀ hr' hs₀]
      have : W ≤ S.B s^2 := pow_le_pow_left₀ hB.le hBs' 2
      have := mul_le_mul this hs₂ hs₀.le (sq_nonneg _)
      linarith only [this]
    have := mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ D+2)
    linarith only [this,hq₁]
  have hb₀ := (hphi r q₀ hrr₃ hq₁).1
  have hφ₀ : 0 ≤ Dual.phi v q₀ := Dual.phi_nonneg hb₀
  let x₀ : ℤ := ⌊z₁⌋
  have hx₀ : |(x₀:ℝ)-z₁| ≤ 1 := by
    have h₁ := Int.floor_le z₁
    have h₂ := Int.lt_floor_add_one z₁
    exact abs_le.mpr ⟨by simp only [x₀]; linarith,by simp only [x₀]; linarith⟩
  -- the three kinds of failure
  let T := (1-2*θ)*K*r
  let a₂ := e+(1-θ)*K*r
  let J : ℤ → ℝ → Prop := fun d c => |(d:ℝ)-n*(m*s)*q₀| ≤ η*(n*m)*S.W s ∧
    c ≤ n*(m*s)*Dual.phi v q₀+η*(n*m)*S.B s
  let E₁ : Set (Ω × Ω) := {w | ¬ ∀ (a b : Layer) (x y : ℤ), IsLayer none a → IsLayer none b →
    time a = e → time b = e+θ*K*r → |(x:ℝ)-z₁| ≤ S.B r^2 → |(y:ℝ)-z₁| ≤ S.B r^2 →
      Connected (f w) (v 0) a b x y (C₁*(θ*K)*S.B r)}
  let E₂ : Set (Ω × Ω) := {w | ¬ ∃ (d : ℤ) (c : ℝ), J d c ∧ Connected (f w) (v 0)
    (before (a₂-n*(m*s:Time))) (before a₂) x₀ (x₀+d) c}
  let ζ : ℤ → ℝ := fun k => z₁+T*q₀+k*W
  let E₃ : ℤ → Set (Ω × Ω) := fun k => {w | ¬ ∀ (a b : Layer) (x y : ℤ),
    IsLayer none a → IsLayer none b → time a = a₂ → time b = a₂+θ*K*r →
      |(x:ℝ)-ζ k| ≤ S.B r^2 → |(y:ℝ)-z₂| ≤ S.B r^2 →
      Connected (f w) (v 0) a b x y (C₁*(θ*K)*S.B r)}
  let L : ℤ := ⌊θ*K⌋+2
  let G := Finset.Icc (-L) L
  have hL : (L:ℝ) ≤ θ*K+2 := by
    have := Int.floor_le (θ*K)
    simp only [L]; push_cast; linarith
  have hL₀ : 0 ≤ L := by
    have : 0 ≤ ⌊θ*K⌋ := Int.floor_nonneg.mpr (by linarith)
    simp only [L]; omega
  have hTq : T*q₀ = (1-2*θ)*(z₂-z₁) := by simp only [T,q₀]; field_simp
  have p₁ : (P.prod P).real E₁ ≤ C₁*Real.exp (-(c₁*(θ*K)^ν₁)) :=
    hJ Ω P N M hk e r (θ*K) z₁ z₁ hrr₁ hK₁ (by simp; positivity)
  have p₃ : ∀ k ∈ G, (P.prod P).real (E₃ k) ≤ C₁*Real.exp (-(c₁*(θ*K)^ν₁)) := by
    intro k hk'
    refine hJ Ω P N M hk a₂ r (θ*K) (ζ k) z₂ hrr₁ hK₁ ?_
    have hk₁ : |(k:ℝ)| ≤ θ*K+2 := by
      have h₁ := Finset.mem_Icc.mp hk'
      refine le_trans ?_ hL
      rw [← Int.cast_abs]
      exact_mod_cast abs_le.mpr h₁
    have e₁ : ζ k-z₂ = 2*θ*(z₁-z₂)+k*W := by simp only [ζ]; rw [hTq]; ring
    rw [e₁]
    calc _ ≤ |2*θ*(z₁-z₂)|+|(k:ℝ)*W| := abs_add_le _ _
      _ = 2*θ*|z₁-z₂| + |(k:ℝ)| * W := by
        rw [abs_mul,abs_mul (k:ℝ),abs_of_pos hW₀,abs_of_pos (by positivity : 0 < 2*θ)]
      _ ≤ 2*θ*(D*K*W)+(θ*K+2)*W := by gcongr
      _ ≤ 2*θ*(D*K*W)+(3*(θ*K))*W := by gcongr; linarith
      _ = _ := by rw [← hW]; ring
  have p₂ : (P.prod P).real E₂ ≤ 3*Real.exp (-(c₂*n)) := by
    refine (place_stack shift hρ hk (v 0) (m*s) n a₂ x₀ J).trans ?_
    have h₁ : n₀ ≤ n := le_trans ((le_div_iff₀ (by positivity)).mpr (by linarith)) hn₂
    have := hmid ρ hρ s q₀ (Dual.phi v q₀) n (hrr₂.trans hs₁) hq₂
      (fun _ hy => le_csSup hb₀ hy) h₁ hn₁
    simpa only [J,and_assoc] using this
  -- outside the failures
  have incl : {w | ¬ ∀ (a b : Layer) (x y : ℤ), IsLayer none a → IsLayer none b →
      time a = e → time b = e+K*r → |(x:ℝ)-z₁| ≤ W → |(y:ℝ)-z₂| ≤ W →
      Connected (f w) (v 0) a b x y (K*r*Dual.phi v (((y:ℝ)-x)/(K*r))+ξ*K*S.B r)} ⊆
        (E₁ ∪ E₂) ∪ ⋃ k ∈ G, E₃ k := by
    intro w hw
    by_contra hn
    rw [mem_union,mem_union,not_or,not_or] at hn
    obtain ⟨⟨g₁,g₂⟩,g₃⟩ := hn
    have g₁ := not_not.mp g₁
    obtain ⟨d,k₀,⟨hd₁,hd₂⟩,g₂⟩ := not_not.mp g₂
    refine hw fun a b x y ha hb ta tb hx hy => ?_
    have eT : (n:ℝ)*(m*s:Time) = T := by push_cast; exact hT
    have ea : a₂-T = e+θ*K*r := by simp only [a₂,T]; ring
    rw [eT,ea] at g₂
    rw [hT] at hd₁ hd₂
    have hnm : (0:ℝ) ≤ n*m := by positivity
    have hd₃ : |(d:ℝ)-T*q₀| ≤ θ*K*W := by
      refine hd₁.trans ?_
      have hWp : 0 ≤ S.W s := sq_nonneg _
      calc η*(n*m)*S.W s ≤ η*K*(2*W) := by gcongr
        _ = 2*η*(K*W) := by ring
        _ ≤ θ*(K*W) := by gcongr
        _ = _ := by ring
    let y' : ℝ := ((x₀+d:ℤ):ℝ)-(z₁+T*q₀)
    have hy' : |y'| ≤ (θ*K+1)*W := by
      have e₁ : y' = ((x₀:ℝ)-z₁)+(d-T*q₀) := by simp only [y']; push_cast; ring
      rw [e₁]
      refine (abs_add_le _ _).trans ?_
      linarith only [hx₀.trans hW₁,hd₃]
    obtain ⟨k,hk₃,hk₁⟩ := window_index hW₀ hy'
    have hk₂ : |((x₀+d:ℤ):ℝ)-ζ k| ≤ W := by
      have e₁ : ((x₀+d:ℤ):ℝ)-ζ k = y'-k*W := by simp only [y',ζ]; ring
      rwa [e₁]
    have g₃ : w ∉ E₃ k := fun hh => g₃ (mem_biUnion hk₃ hh)
    have g₃ := not_not.mp g₃
    have j₁ := g₁ a (before (e+θ*K*r)) x x₀ ha (.inl rfl) ta rfl hx (hx₀.trans hW₁)
    have j₃ := g₃ (before a₂) b (x₀+d) y (.inl rfl) hb rfl
      (tb.trans (by simp only [a₂]; ring)) hk₂ hy
    obtain ⟨p,hp₁,hp₂,hp₃,hp₄⟩ := connected_join (connected_join j₁ g₂) j₃
    refine ⟨p,hp₁,hp₂,hp₃,hp₄.trans ?_⟩
    -- the total cost
    have h₁ := slope_cost h hr' hK₅ hP hξ hK₄ hz hx hy (hphi r q₀ hrr₃ hq₁).2
    have h₂ : k₀ ≤ K*(r*Dual.phi v q₀)+2*η*(K*S.B r) := by
      refine hd₂.trans (add_le_add ?_ ?_)
      · have : T ≤ K*r := by simp only [T]; linarith only [mul_pos hθ₀ hKr]
        calc _ ≤ K*r*Dual.phi v q₀ := mul_le_mul_of_nonneg_right this hφ₀
          _ = _ := by ring
      · calc η*(n*m)*S.B s ≤ η*K*(2*S.B r) := by
              have := (h.B_pos hs₀).le
              gcongr
          _ = _ := by ring
    have hKB : 0 < K*S.B r := by positivity
    have h₃ : 2*η*(K*S.B r) ≤ ξ/4*(K*S.B r) := mul_le_mul_of_nonneg_right hη₁ hKB.le
    have h₄ : 2*(C₁*θ)*(K*S.B r) ≤ ξ/4*(K*S.B r) := mul_le_mul_of_nonneg_right hθC hKB.le
    linarith only [h₁,h₂,h₃,h₄]
  -- the total probability
  have hcard : (G.card:ℝ) ≤ 7*K := by
    have h₁ : (G.card:ℤ) = 2*L+1 := by
      simp only [G,Int.card_Icc]; omega
    have h₂ : (G.card:ℝ) = 2*L+1 := by exact_mod_cast h₁
    rw [h₂]
    linarith only [hL,mul_le_mul_of_nonneg_right hθ hK₀.le,hK₅]
  calc _ ≤ (P.prod P).real ((E₁ ∪ E₂) ∪ ⋃ k ∈ G, E₃ k) :=
        measureReal_mono incl (measure_ne_top _ _)
    _ ≤ ((P.prod P).real E₁+(P.prod P).real E₂)+∑ k ∈ G, (P.prod P).real (E₃ k) :=
        (measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _)
          (measureReal_biUnion_finset_le _ _))
    _ ≤ (C₁*Real.exp (-(c₁*(θ*K)^ν₁))+3*Real.exp (-(c₂*n)))+
          ∑ _k ∈ G, C₁*Real.exp (-(c₁*(θ*K)^ν₁)) :=
        add_le_add (add_le_add p₁ p₂) (Finset.sum_le_sum p₃)
    _ ≤ _ := by
        rw [Finset.sum_const,nsmul_eq_mul]
        exact hsum K n G.card hK₅ hK₁ hn₂ (Nat.cast_nonneg _) hcard

end TetrominoDeposition.Shells.Costs
