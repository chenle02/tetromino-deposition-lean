/-
Le Chen. Every nearly best continuation has a slab that starts at a good site, with a small
displacement and a small reward. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.SlabLists
public import TetrominoDeposition.Cell.SlabLevels
public import TetrominoDeposition.Cell.SlabAlong
public import TetrominoDeposition.Cell.PowerSegmentEngine

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal

namespace TetrominoDeposition.Cell

open Graphical SpatialTest IncrementSupply Traced Competition

universe u

namespace Slab

/-- The number of lists of sites and levels, for one slab. -/
lemma list_count {R N m : ℝ} (hR : 1 ≤ R) (hN' : N ≤ 600*R) (hm : 0 ≤ m)
    (hm' : m ≤ 2*R) : 5 * (N * m) ≤ Real.exp (15 * Real.log (2+R)) := by
  have e : Real.exp (15 * Real.log (2+R)) = (2+R)^15 := by
    rw [show (15:ℝ) * Real.log (2+R) = ((15:ℕ):ℝ) * Real.log (2+R) by norm_num,
      Real.exp_natCast_mul, Real.exp_log (by linarith)]
  rw [e]
  have h₁ : N * m ≤ 600*R * (2*R) := mul_le_mul hN' hm' hm (by linarith)
  have h₂ : (3:ℝ)^13 ≤ (2+R)^13 := pow_le_pow_left₀ (by norm_num) (by linarith) 13
  have h₃ : R^2 ≤ (2+R)^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  calc 5 * (N * m) ≤ 3^13 * R^2 := by nlinarith [sq_nonneg R]
    _ ≤ (2+R)^13 * (2+R)^2 := by gcongr
    _ = (2+R)^15 := by ring

/-- The lists against the probability of one list. -/
lemma list_small {X W S θ : ℝ} {k : ℕ} (hX : 0 ≤ X) (h : X ≤ Real.exp (15*W))
    (hS : 30*W ≤ θ*S) : X^k * Real.exp (-(k*(θ*S))) ≤ Real.exp (-(θ/2*(k*S))) := by
  calc X^k * Real.exp (-(k*(θ*S))) ≤ Real.exp (15*W)^k * Real.exp (-(k*(θ*S))) := by gcongr
    _ = Real.exp (k*(15*W) + -(k*(θ*S))) := by rw [← Real.exp_natCast_mul, Real.exp_add]
    _ ≤ _ := by
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_left hS (k.cast_nonneg : (0:ℝ) ≤ k)
      linarith

/-- The lists of total level M for a family of tests, at the level bound 5 exp(−S'). -/
theorem list_prob {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval} (hm : MarkedClocks α μ N B) {k M : ℕ}
    {E : Fin k → ℤ → ℕ → Set ClockField} {A : Fin k → Tag → Set Time}
    (hd : ∀ p, Pairwise fun a b => Disjoint (A a p) (A b p)) {Λ : Finset ℤ}
    (hE : ∀ j, ∀ x ∈ Λ, ∀ a ≤ M, IsLocal (A j) (E j x a)) {r S S' θ : ℝ} (hr : 1 ≤ r)
    (hΛ : (Λ.card:ℝ) ≤ 600*r) (hMk : M ≤ k) (hMr : (M:ℝ)+1 ≤ 2*r)
    (hS : 30*Real.log (2+r) ≤ θ*S) (hkM : k*(θ*S) ≤ M*S')
    (hP : ∀ j, ∀ x ∈ Λ, ∀ a ≤ M,
      μ {ω | fieldOf (N ω) (B ω) ∈ E j x a} ≤ ENNReal.ofReal ((5*Real.exp (-S'))^a)) :
    μ {ω | fieldOf (N ω) (B ω) ∈ chosen E Λ M} ≤ ENNReal.ofReal (Real.exp (-(θ/2*(k*S)))) := by
  refine (chosen_prob hm hd hE (by positivity) hP).trans (ENNReal.ofReal_le_ofReal ?_)
  have h₁ := list_small (k := k) (X := 5*((Λ.card:ℝ)*(M+1))) (by positivity)
    (list_count hr hΛ (by positivity) hMr) hS
  have h₂ : (5:ℝ)^M ≤ 5^k := pow_le_pow_right₀ (by norm_num) hMk
  have h₃ : Real.exp (-(M*S')) ≤ Real.exp (-(k*(θ*S))) := Real.exp_le_exp.2 (neg_le_neg hkM)
  calc ((Λ.card:ℝ)*(M+1))^k * (5*Real.exp (-S'))^M
      = ((Λ.card:ℝ)*(M+1))^k * (5^M * Real.exp (-(M*S'))) := by
        rw [mul_pow 5, ← Real.exp_natCast_mul, mul_neg]
    _ ≤ ((Λ.card:ℝ)*(M+1))^k * (5^k * Real.exp (-(k*(θ*S)))) := by gcongr
    _ = (5*((Λ.card:ℝ)*(M+1)))^k * Real.exp (-(k*(θ*S))) := by rw [mul_pow 5]; ring
    _ ≤ _ := h₁

/-- The test of the whole time, at a small bias. -/
theorem straight_small {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval} (hm : MarkedClocks α μ N B)
    (hα : 0 < (α:ℝ)) {s T : Time} {i : ℤ} {K : ℕ} {ζ κ ε y : ℝ} {A : Tag → Set Time}
    (hTs : T ≤ s) (hK : 73*(T:ℝ) ≤ K) (hT : 1 ≤ (T:ℝ)) (hζ : |ζ| ≤ 1/2) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hA : ∀ p : Tag, p.1 ∈ Finset.Icc (i - 4*K) (i + 4*K) → Ioc (s-T) s ⊆ A p)
    (hdef : ∀ x : ℝ, |x| ≤ 1/2 →
      0 ≤ T * velocity μ N (marks ∘ B) x - ∫ ω, scoreFromZero N (marks ∘ B) .output x 0 T ω ∂μ ∧
      T * velocity μ N (marks ∘ B) x - ∫ ω, scoreFromZero N (marks ∘ B) .output x 0 T ω ∂μ ≤
        ε * T / 2)
    (hκ : ∀ x ∈ ({ζ, -ζ} : Finset ℝ),
      velocity μ N (marks ∘ B) x ≤ velocity μ N (marks ∘ B) 0 + κ)
    (hy : y ≤ T) (hy' : y ≤ ε^2/(32*(gainBound α (1/2))^2)*T) :
    μ {ω | fieldOf (N ω) (B ω) ∈ straightTest s T i K ζ
      (velocity μ N (marks ∘ B) 0 * T - ε * T) (T * (velocity μ N (marks ∘ B) 0 + κ + ε)) A} ≤
      ENNReal.ofReal (7*Real.exp (-y)) := by
  have hsp := straight_prob (κ := κ) hm hα hTs hK (by linarith) hζ hε.le hA (fun x hx => by
    refine hdef x ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · rw [abs_zero]; norm_num
    · exact hζ
    · rw [abs_neg]; exact hζ) hκ
  refine (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).2 (hsp.trans ?_)
  have hG : 0 < gainBound α (1/2) := one_pos.trans_le (gainBound_ge α (by norm_num))
  have x₂ : y ≤ min ((ε*T/2)^2/(1+(T:ℝ))) (ε*T/2)/(4*(gainBound α (1/2))^2) := by
    refine hy'.trans ?_
    calc ε^2/(32*(gainBound α (1/2))^2)*T = ε^2*T/8/(4*(gainBound α (1/2))^2) := by
          field_simp; ring
      _ ≤ _ := by gcongr; exact tail_min hε hε1 hT
  have y₁ : Real.exp (-(T:ℝ)) ≤ Real.exp (-y) := Real.exp_le_exp.2 (neg_le_neg hy)
  have y₂ : Real.exp (-(min ((ε*T/2)^2/(1+(T:ℝ))) (ε*T/2))/(4*(gainBound α (1/2))^2)) ≤
      Real.exp (-y) := by
    rw [neg_div]; exact Real.exp_le_exp.2 (neg_le_neg x₂)
  linarith

/-- The given test of a start, as the level one. -/
def once (U : Set ClockField) : ℕ → Set ClockField
  | 0 => univ
  | 1 => U
  | _ => ∅

/-- The slab j within r of i. -/
def slabBox (s : Time) (ℓ j : ℕ) (i : ℤ) (r : ℝ) : Tag → Set Time :=
  fun p => {v | |(p.1:ℝ) - i| ≤ r ∧ v ∈ Ioc (level s ℓ (j+1)) (level s ℓ j)}

lemma slabBox_disjoint (s : Time) (ℓ k : ℕ) (i : ℤ) (r : ℝ) (p : Tag) :
    Pairwise fun a b : Fin k => Disjoint (slabBox s ℓ a i r p) (slabBox s ℓ b i r p) := by
  have key : ∀ a b : ℕ, a < b → Disjoint (slabBox s ℓ a i r p) (slabBox s ℓ b i r p) := by
    intro a b hab
    refine disjoint_left.2 fun v h₁ h₂ => ?_
    exact absurd (h₁.2.1.trans_le (h₂.2.2.trans (level_anti s ℓ hab))) (lt_irrefl _)
  intro a b hab
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with h | h
  · exact key a b h
  · exact (key b a h).symm

lemma slabBox_sub {s : Time} {ℓ k j : ℕ} (hj : j < k) {i : ℤ} {r : ℝ}
    (hr : ((k*ℓ : ℕ):ℝ) ≤ r) (p : Tag) : slabBox s ℓ j i r p ⊆ box s r.toNNReal i r p := by
  rintro v ⟨h₁,h₂⟩
  refine ⟨h₁,lt_of_le_of_lt ((tsub_le_tsub_left ?_ s).trans (level_anti s ℓ hj)) h₂.1,
    h₂.2.trans (level_le s ℓ j)⟩
  rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ ((Nat.cast_nonneg _).trans hr), NNReal.coe_natCast]
  exact hr

lemma site_in {i x : ℤ} {K : ℕ} (hx : x ∈ Finset.Icc (i - 4*(K:ℤ)) (i + 4*K)) :
    |(x:ℝ) - i| ≤ 4*K := by
  rw [Finset.mem_Icc] at hx
  have a₁ : (i:ℝ) - 4*K ≤ x := by exact_mod_cast hx.1
  have a₂ : (x:ℝ) ≤ i + 4*K := by exact_mod_cast hx.2
  rw [abs_le]; constructor <;> linarith

lemma sites_near {i x y : ℤ} {K K' : ℕ} (hx : x ∈ Finset.Icc (i - 4*(K:ℤ)) (i + 4*K))
    (hy : y ∈ Finset.Icc (x - 4*(K':ℤ)) (x + 4*K')) : |(y:ℝ) - i| ≤ 4*K + 4*K' := by
  rw [Finset.mem_Icc] at hx hy
  have a₁ : (i:ℝ) - 4*K ≤ x := by exact_mod_cast hx.1
  have a₂ : (x:ℝ) ≤ i + 4*K := by exact_mod_cast hx.2
  have b₁ : (x:ℝ) - 4*K' ≤ y := by exact_mod_cast hy.1
  have b₂ : (y:ℝ) ≤ x + 4*K' := by exact_mod_cast hy.2
  rw [abs_le]; constructor <;> linarith

lemma above_list (a b c d e : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ a ≤ C ∧ b ≤ C ∧ c ≤ C ∧ d ≤ C ∧ e ≤ C :=
  ⟨max 1 (max a (max b (max c (max d e)))),by simp⟩

end Slab

open Slab

set_option maxHeartbeats 800000 in
-- the constants of the three parts are fixed in one statement
theorem slabPath : SlabPathSupply.{u} := by
  intro α hα hs hL _ C₃ E hC₃ hE
  obtain ⟨a₁,γ,D₀,ha₁,ha₁',hγ,hD₀,hgap⟩ := gap_data hα hs
  obtain ⟨h₀,hh₀,hh₀a,hch⟩ := slope_choice ha₁ hγ hD₀
  obtain ⟨Kd,hKd,hdef⟩ := scoreDeficit.{u} α hα (1/2) (by norm_num)
  obtain ⟨Dp,hDp,hprof⟩ := profile_cover hL
  let G := gainBound α (1/2)
  have hG : 1 ≤ G := gainBound_ge α (by norm_num)
  let a := 1 + 1/γ
  have ha : 0 < a := by positivity
  let e₀ := h₀/100
  have he₀ : 0 < e₀ := by positivity
  have he₀1 : e₀ ≤ 1 := by dsimp only [e₀]; linarith
  let D := E + a*(Dp+1) + a*4
  have haD : 0 < a*(Dp+1) := by positivity
  refine ⟨D,by positivity,fun om hom hom1 => ?_⟩
  obtain ⟨C₁,c₁,hC₁,hc₁,hprof⟩ := hprof om hom hom1
  let θ := e₀^2/(32*G^2)
  have hθ : 0 < θ := by positivity
  have hθ1 : θ ≤ 1 := by
    refine (div_le_one (by positivity)).2 ?_
    have : e₀^2 ≤ 1 := pow_le_one₀ he₀.le he₀1
    have : 1 ≤ G^2 := one_le_pow₀ hG
    linarith
  have hep : 0 < e₀^(Dp+1) := Real.rpow_pos_of_pos he₀ _
  let c := min (θ/8) (c₁*e₀^(Dp+1))
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  have hcθ : c ≤ θ/8 := min_le_left _ _
  have hcp : c ≤ c₁*e₀^(Dp+1) := min_le_right _ _
  obtain ⟨C,hC1,hCa,hCb,hCc,hCd,hCe⟩ := above_list (C₁+9) (600+C₃) (120/θ)
    (1024*Kd^4/e₀^4) (1/e₀)
  refine ⟨C,c,hC1,hc,?_⟩
  intro Ω _ μ _ N M hm v ℓ k hℓ hk s hks i δ g hδ hδ1 hg hCg hlog U hU R
  -- the numbers
  let q := δ^a
  have hq : 0 < q := Real.rpow_pos_of_pos hδ _
  have hq1 : q ≤ 1 := Real.rpow_le_one hδ.le hδ1 ha.le
  let d := δ^D
  have hd : 0 < d := Real.rpow_pos_of_pos hδ _
  have mono : ∀ {x y : ℝ}, y ≤ x → δ^x ≤ δ^y := fun h =>
    Real.rpow_le_rpow_of_exponent_ge hδ hδ1 h
  have hdE : d ≤ δ^E := mono (by dsimp only [D]; linarith)
  have hdp : d ≤ q^(Dp+1) := by
    rw [← Real.rpow_mul hδ.le]; exact mono (by dsimp only [D]; linarith)
  have hd4 : d ≤ q^4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hδ.le]
    exact mono (by dsimp only [D]; push_cast; linarith)
  have hd2 : d ≤ q^2 := hd4.trans (pow_le_pow_of_le_one hq.le hq1 (by norm_num))
  have hdq : d ≤ q := hd4.trans (pow_le_of_le_one hq.le hq1 (by norm_num))
  have hd1 : d ≤ 1 := hdq.trans hq1
  obtain ⟨hζ,hζa,hκ,hεe⟩ := hch δ hδ hδ1
  let ζ := h₀*δ^(1/γ)
  let κ := D₀*ζ^(1+γ)
  let ε := e₀*q
  have hεz : ε = δ*ζ/100 := hεe.symm
  have hε : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := (mul_le_of_le_one_left hq.le he₀1).trans hq1
  have hζ1 : ζ ≤ 1/2 := hζa.trans ha₁'
  have hζabs : |ζ| = ζ := abs_of_pos hζ
  have hκ0 : 0 ≤ κ := by positivity
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have ℓ1 : (1:ℝ) ≤ ℓ := by exact_mod_cast hℓ
  let r : ℝ := k*ℓ
  have hr : 1 ≤ r := one_le_mul_of_one_le_of_one_le k1 ℓ1
  have hkr : (k:ℝ) ≤ r := le_mul_of_one_le_right (by linarith) ℓ1
  have hℓr : (ℓ:ℝ) ≤ r := le_mul_of_one_le_left (by linarith) k1
  let T : Time := ((k*ℓ : ℕ) : Time)
  have hT : (T:ℝ) = r := by dsimp only [T, r]; rw [NNReal.coe_natCast, Nat.cast_mul]
  have hT1 : 1 ≤ T := by rw [← NNReal.coe_le_coe, hT]; exact hr
  have hlevel : level s ℓ k = s - T := rfl
  let W := Real.log (2+r)
  have hW : 1 ≤ W := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_three]
  let S := d*ℓ
  have hS : C*W ≤ S := hlog
  have hS0 : 0 < S := by positivity
  have hdr : k*S = d*r := by dsimp only [S, r]; ring
  have hSW : 120*W ≤ θ*S := by
    have h₁ := mul_le_mul_of_nonneg_right hCc (show 0 ≤ W by linarith)
    have h₂ := mul_le_mul_of_nonneg_left (h₁.trans hS) hθ.le
    have : θ*(120/θ*W) = 120*W := by field_simp
    linarith
  have hC600 : 600 + C₃ ≤ C := hCb
  -- the sites
  let K := ⌈73*r⌉₊
  have hK : 73*r ≤ K := Nat.le_ceil _
  have hK' : (K:ℝ) ≤ 73*r + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have h4K : 4*(K:ℝ) ≤ 296*r := by linarith
  let Λ := Finset.Icc (i - 4*(K:ℤ)) (i + 4*K)
  have hΛ : (Λ.card:ℝ) ≤ 600*r := by
    have : Λ.card = 8*K+1 := by simp only [Λ, Int.card_Icc]; omega
    rw [this]; push_cast; linarith
  let A : Tag → Set Time := box s (C*r).toNNReal i (C*r)
  let A' : ℕ → Tag → Set Time := fun j => slabBox s ℓ j i (C*r)
  have hrC : r ≤ C*r := le_mul_of_one_le_left (by linarith) hC1
  have hA' : ∀ j < k, ∀ p, A' j p ⊆ A p := fun j hj p =>
    slabBox_sub hj (by push_cast; exact hrC) p
  have hA : ∀ p : Tag, p.1 ∈ Finset.Icc (i - 4*K) (i + 4*K) → Ioc (s-T) s ⊆ A p := by
    intro p hp w hw
    have hp' := site_in hp
    refine ⟨?_,lt_of_le_of_lt (tsub_le_tsub_left ?_ s) hw.1,hw.2⟩
    · have : 600*r ≤ C*r := by gcongr; linarith
      linarith
    · rw [← NNReal.coe_le_coe, hT, Real.coe_toNNReal _ (by linarith)]; exact hrC
  have hlev : ∀ j < k, (ℓ:Time) ≤ level s ℓ j := by
    intro j hj
    refine le_tsub_of_add_le_left (le_trans ?_ hks)
    rw [← Nat.cast_add]
    exact_mod_cast (show j*ℓ + ℓ ≤ k*ℓ by nlinarith)
  have hLA : ∀ j, ∀ x ∈ Λ, ∀ b ≤ k, ∀ p : Tag,
      p.1 ∈ Finset.Icc (x - 4*levelDepth ((ℓ:Time):ℝ) b) (x + 4*levelDepth ((ℓ:Time):ℝ) b) →
      Ioc (level s ℓ j - (ℓ:Time)) (level s ℓ j) ⊆ A' j p := by
    intro j x hx b hb p hp w hw
    rw [level_succ] at hw
    refine ⟨(sites_near hx hp).trans ?_,hw⟩
    have h₁ : (levelDepth ((ℓ:Time):ℝ) b : ℝ) ≤ 73*r + 1 := by
      have h₂ : (b:ℝ)*ℓ ≤ r := by
        have : (b:ℝ) ≤ k := by exact_mod_cast hb
        dsimp only [r]; gcongr
      have := (Nat.ceil_lt_add_one (show 0 ≤ 73*((b:ℝ)*((ℓ:Time):ℝ)) by positivity)).le
      rw [NNReal.coe_natCast] at this ⊢
      unfold levelDepth; linarith
    have : 600*r ≤ C*r := by gcongr; linarith
    linarith
  -- the two families of tests
  let E₁ : ℕ → ℤ → ℕ → Set ClockField := fun j x =>
    levelTest (level s ℓ j) ℓ x ζ v κ ε (A' j)
  let E₂ : ℕ → ℤ → ℕ → Set ClockField := fun j x => once (U j x)
  let m := (k+3)/4
  have hm1 : 1 ≤ m := by dsimp only [m]; omega
  have hmk : m ≤ k := by dsimp only [m]; omega
  have hkm : k ≤ 4*m := by dsimp only [m]; omega
  let F₁ := chosen (k := k) (fun j => E₁ j) Λ k
  let F₂ := chosen (k := k) (fun j => E₂ j) Λ m
  have loc₁ : ∀ j : Fin k, ∀ x ∈ Λ, ∀ b ≤ k, IsLocal (A' j) (E₁ j x b) := fun j x _ b _ =>
    levelTest_local b
  have loc₂ : ∀ j : Fin k, ∀ x ∈ Λ, ∀ b ≤ m, IsLocal (A' j) (E₂ j x b) := by
    intro j x hx b _
    match b with
    | 0 => exact ⟨univ,MeasurableSet.univ,rfl⟩
    | 1 =>
      refine (hU j j.2 x).1.mono fun p w hw => ?_
      refine ⟨?_,?_⟩
      · have h₁ := site_in hx
        have h₂ := abs_sub_le (p.1:ℝ) x i
        have h₃ : |(p.1:ℝ) - x| ≤ C₃*ℓ := hw.1
        have h₄ : C₃*ℓ ≤ C₃*r := by gcongr
        have : (600+C₃)*r ≤ C*r := by gcongr
        linarith
      · have := hw.2
        rwa [level_succ] at this
    | b+2 => exact isLocal_empty _
  let T₀ := straightTest s T i K ζ (v*T - ε*T) (T*(v+κ+ε)) A
  have hm₁ := fun x (hx : |x| ≤ 1/2) (y : Time) => (hdef Ω μ N M hm x hx 0 y).2
  have hζs : ∀ x ∈ ({ζ,-ζ} : Finset ℝ), velocity μ N (marks ∘ M) x ≤ v + κ := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    have habs : |x| = ζ := by rcases hx with rfl | rfl <;> simp only [abs_neg, hζabs]
    have := hgap Ω μ N M hm x (by rw [habs]; exact hζa)
    rwa [habs] at this
  have hθε : θ*d ≤ ε^2/(32*G^2) := by
    have : θ*q^2 = ε^2/(32*G^2) := by dsimp only [θ, ε]; ring
    rw [← this]; gcongr
  -- the probability of each part
  have hexp : ∀ y, c ≤ y/2 → Real.exp (-(y/2*(k*S))) ≤ Real.exp (-(c*(d*r))) := fun y hy => by
    rw [hdr]; exact Real.exp_le_exp.2 (neg_le_neg (by gcongr))
  have hcθ' : c ≤ θ/2 := hcθ.trans (by linarith)
  have hS4 : 30*W ≤ 1/4*S := by
    have := mul_le_mul_of_nonneg_right hθ1 hS0.le
    linarith
  have p₁ : μ {ω | fieldOf (N ω) (M ω) ∈ F₁} ≤ ENNReal.ofReal (Real.exp (-(c*(d*r)))) := by
    refine (list_prob hm (slabBox_disjoint s ℓ k i (C*r)) loc₁ (r := r) (S := S) (θ := θ)
      (S' := θ*S) hr hΛ le_rfl (by linarith) (by linarith) le_rfl ?_).trans
      (ENNReal.ofReal_le_ofReal (hexp θ hcθ'))
    intro j x hx b hb
    refine (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).2 ?_
    refine (level_prob hm hα (hlev j j.2) (by rw [NNReal.coe_natCast]; exact ℓ1)
      (by rw [hζabs]; exact hζ1) hε hε1 (hLA j x hx b hb) (fun y hy => (hm₁ y hy _).1)
      hζs).trans ?_
    refine pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
      (neg_le_neg ?_)) (by norm_num)) b
    rw [NNReal.coe_natCast]
    calc θ*S = θ*d*ℓ := by dsimp only [S]; ring
      _ ≤ ε^2/(32*G^2)*ℓ := by gcongr
      _ ≤ ε^2/(8*G^2)*ℓ := by gcongr; norm_num
      _ = _ := by ring
  have p₂ : μ {ω | fieldOf (N ω) (M ω) ∈ F₂} ≤ ENNReal.ofReal (Real.exp (-(c*(d*r)))) := by
    have hm' : (m:ℝ) ≤ k := by exact_mod_cast hmk
    have hk' : (k:ℝ) ≤ 4*m := by exact_mod_cast hkm
    refine (list_prob hm (slabBox_disjoint s ℓ k i (C*r)) loc₂ (r := r) (S := S) (θ := 1/4)
      (S' := S) hr hΛ hmk (by linarith) hS4 ?_ ?_).trans
      (ENNReal.ofReal_le_ofReal (hexp (1/4) (by linarith)))
    · have := mul_le_mul_of_nonneg_right hk' hS0.le
      linarith
    · intro j x _ b _
      match b with
      | 0 => rw [pow_zero, ENNReal.ofReal_one]; exact prob_le_one
      | 1 =>
        rw [pow_one]
        refine (hU j j.2 x).2.trans (ENNReal.ofReal_le_ofReal ?_)
        have h₁ : S ≤ δ^E*ℓ := by dsimp only [S]; gcongr
        have h₂ := Real.exp_le_exp.2 (neg_le_neg h₁)
        have h₃ := Real.exp_pos (-S)
        linarith
      | b+2 =>
        have : {ω | fieldOf (N ω) (M ω) ∈ E₂ j x (b+2)} = ∅ := rfl
        rw [this, measure_empty]; exact zero_le
  have p₀ : μ {ω | fieldOf (N ω) (M ω) ∈ T₀} ≤ ENNReal.ofReal (7*Real.exp (-(c*(d*r)))) := by
    have big : Kd * biasScale T ≤ ε*T/2 := by
      by_contra hno
      have h₁ := bias_small hKd hε (show 1 ≤ (T:ℝ) by rw [hT]; exact hr) hno
      rw [hT] at h₁
      have h₂ : 1024*Kd^4 ≤ C*e₀^4 := (div_le_iff₀ (by positivity)).1 hCd
      have h₃ : C ≤ d*r := by
        have : C*1 ≤ C*W := by gcongr
        have : S ≤ d*r := by dsimp only [S]; gcongr
        linarith
      have h₄ : C*e₀^4 ≤ ε^4*r := by
        calc C*e₀^4 ≤ d*r*e₀^4 := by gcongr
          _ ≤ q^4*r*e₀^4 := by gcongr
          _ = ε^4*r := by dsimp only [ε]; ring
      linarith
    have hT' : 1 ≤ (T:ℝ) := by rw [hT]; exact hr
    refine straight_small hm hα hks (by rw [hT]; exact hK) hT' (by rw [hζabs]; exact hζ1) hε hε1
      hA (fun x hx => ⟨(hm₁ x hx T).1,(hm₁ x hx T).2.trans big⟩) hζs ?_ ?_
    · rw [hT]
      calc c*(d*r) ≤ 1*(1*r) := by gcongr; linarith
        _ = r := by ring
    · rw [hT]
      calc c*(d*r) ≤ θ*(d*r) := by gcongr; linarith
        _ = θ*d*r := by ring
        _ ≤ ε^2/(32*G^2)*r := by gcongr
  -- the list of failures
  obtain ⟨Gp,hGl,hGp⟩ := hprof s T hT1 hks i ε hε hε1
  obtain ⟨hGc,hGe⟩ := hGp Ω μ N M hm
  rw [hT] at hGl
  let F₀ := T₀ ∪ (F₁ ∪ F₂)
  let F : ℕ → Set ClockField := fun e => Gp e ∪ (if e = 0 then F₀ else ∅)
  have R0 : ∀ e, R e = (2:ℝ)^e * r := fun _ => rfl
  refine ⟨F,fun e => ⟨?_,?_⟩,?_⟩
  · have hx : 0 ≤ (2:ℝ)^e * r := by positivity
    have hCC : C₁ ≤ C := by linarith
    refine ((hGl e).mono (box_mono (Real.toNNReal_le_toNNReal (by gcongr))
      (by rw [sub_self, abs_zero, zero_add]; gcongr))).union ?_
    by_cases he : e = 0
    · subst he
      rw [ite_eq_left rfl, R0, pow_zero, one_mul]
      exact (straightTest_local _ _ _ _ _ _ _ _).union
        ((chosen_local fun j x hx b hb => (loc₁ j x hx b hb).mono (hA' j j.2)).union
          (chosen_local fun j x hx b hb => (loc₂ j x hx b hb).mono (hA' j j.2)))
    · rw [ite_eq_right he]; exact isLocal_empty _
  · have hx1 : 1 ≤ (2:ℝ)^e * r := one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) hr
    have hxp : 0 ≤ ((2:ℝ)^e * r)^(1-om) := Real.rpow_nonneg (by linarith) _
    let Z := Real.exp (-(c*d*((2:ℝ)^e * r)^(1-om)))
    have hZ : 0 < Z := Real.exp_pos _
    have g₁ : μ {ω | fieldOf (N ω) (M ω) ∈ Gp e} ≤
        ENNReal.ofReal (C₁*(1+(2:ℝ)^e*r)^C*Z) := by
      refine (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).2
        ((hGe e).trans ?_)
      rw [hT]
      have h₁ : (1+(2:ℝ)^e*r)^C₁ ≤ (1+(2:ℝ)^e*r)^C :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have h₂ : c*d ≤ c₁*ε^(Dp+1) := by
        rw [show ε^(Dp+1) = e₀^(Dp+1)*q^(Dp+1) from Real.mul_rpow he₀.le hq.le, ← mul_assoc]
        gcongr
      have h₃ : c*d*((2:ℝ)^e*r)^(1-om) ≤ c₁*ε^(Dp+1)*(r+((2:ℝ)^e*r)^(1-om)) := by
        refine mul_le_mul h₂ (by linarith) hxp (by positivity)
      dsimp only [Z]
      gcongr
    have g₂ : μ {ω | fieldOf (N ω) (M ω) ∈ (if e = 0 then F₀ else ∅)} ≤ ENNReal.ofReal (9*Z) := by
      by_cases he : e = 0
      · subst he
        rw [ite_eq_left rfl]
        have h₁ : Real.exp (-(c*(d*r))) ≤ Z := by
          refine Real.exp_le_exp.2 (neg_le_neg ?_)
          have h₂ : ((2:ℝ)^0*r)^(1-om) ≤ r := by
            rw [pow_zero, one_mul]
            exact Real.rpow_le_self_of_one_le hr (by linarith)
          calc c*d*((2:ℝ)^0*r)^(1-om) ≤ c*d*r := mul_le_mul_of_nonneg_left h₂ (by positivity)
            _ = c*(d*r) := mul_assoc _ _ _
        refine (measure_union_le (μ := μ) {ω | fieldOf (N ω) (M ω) ∈ T₀}
          {ω | fieldOf (N ω) (M ω) ∈ F₁ ∪ F₂}).trans
          ((add_le_add p₀ ((measure_union_le (μ := μ) {ω | fieldOf (N ω) (M ω) ∈ F₁}
            {ω | fieldOf (N ω) (M ω) ∈ F₂}).trans (add_le_add p₁ p₂))).trans ?_)
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      · have : {ω | fieldOf (N ω) (M ω) ∈ (if e = 0 then F₀ else ∅)} = ∅ := by
          rw [ite_eq_right he]; rfl
        rw [this, measure_empty]; exact zero_le
    refine (measure_union_le (μ := μ) {ω | fieldOf (N ω) (M ω) ∈ Gp e}
      {ω | fieldOf (N ω) (M ω) ∈ (if e = 0 then F₀ else ∅)}).trans ((add_le_add g₁ g₂).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h₁ : 1 ≤ (1+(2:ℝ)^e*r)^C := Real.one_le_rpow (by linarith) (by linarith)
    calc C₁*(1+(2:ℝ)^e*r)^C*Z + 9*Z ≤ C₁*(1+(2:ℝ)^e*r)^C*Z + 9*(1+(2:ℝ)^e*r)^C*Z := by
          gcongr; linarith
      _ = (C₁+9)*(1+(2:ℝ)^e*r)^C*Z := by ring
      _ ≤ C*(1+(2:ℝ)^e*r)^C*Z := by gcongr
  -- the path
  · filter_upwards [(depth_and_good hm.1).2,hGc] with ω hn hcov hF x y hch
    have h0F : fieldOf (N ω) (M ω) ∉ F₀ := fun h => hF 0 (.inr (by rw [ite_eq_left rfl]; exact h))
    have hT₀ : fieldOf (N ω) (M ω) ∉ T₀ := fun h => h0F (.inl h)
    have hF₁ : fieldOf (N ω) (M ω) ∉ F₁ := fun h => h0F (.inr (.inl h))
    have hF₂ : fieldOf (N ω) (M ω) ∉ F₂ := fun h => h0F (.inr (.inr h))
    have hst := mt (straight_covers hn hA) hT₀
    simp only [not_or, not_lt] at hst
    obtain ⟨hdeep,hlow,-,-⟩ := hst
    rw [← hlevel] at hdeep hlow
    have hxΛ : ∀ j ≤ k, x j ∈ Λ := fun j hj => by
      have := abs_le.1 (chain_near hn hch hdeep hj)
      exact Finset.mem_Icc.2 ⟨by linarith,by linarith⟩
    obtain ⟨b,hb,hb'⟩ := levels_of hk (E := E₁) (fun _ _ => rfl) (fun j hj => hxΛ j hj.le) hF₁
    obtain ⟨c',hc',hc''⟩ := levels_of hm1 (E := E₂) (fun _ _ => rfl) (fun j hj => hxΛ j hj.le) hF₂
    have hbk : ∀ j < k, b j + 1 ≤ k := fun j hj => Nat.succ_le_of_lt (lt_of_le_of_lt
      (Finset.single_le_sum (f := b) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hj)) hb)
    have hgε : g ≤ ε*r := by
      have h₁ : 1/e₀*g ≤ q*r := (mul_le_mul_of_nonneg_right hCe hg).trans
        (hCg.trans (mul_le_mul_of_nonneg_right hdq (by positivity)))
      calc g = e₀*(1/e₀*g) := by field_simp
        _ ≤ e₀*(q*r) := by gcongr
        _ = ε*r := by dsimp only [ε]; ring
    have hearn := chain_earns (e := ε*r) hn hch hdeep hlow fun z hz => by
      by_contra hno
      obtain ⟨J,hJ⟩ := hcov ⟨z,by
        have : |(z:ℝ) - i| ≤ 4*K := by exact_mod_cast hz
        rw [hT]; linarith,by
        rw [hT, ← rest_eq hn, ← rest_eq hn]; exact not_le.1 hno⟩
      exact hF J (.inl hJ)
    obtain ⟨j,hj,h₁,h₂,h₃⟩ := good_slab (z := fun j => |(x (j+1):ℝ) - x j|)
      (r := fun j => (y j:ℝ)) (a := b) (c := c') (v := v) hk (show (0:ℝ) < ℓ by linarith) hδ hζ hζ1
      hκ0 hκ hεz (fun j => abs_nonneg _) (fun j hj => by
        have hp := hch.2.1 j hj
        rw [← level_succ] at hp
        have := level_bound hn hζ.le (hLA j (x j) (hxΛ j hj.le) (b j + 1) (hbk j hj)) (hb' j hj) hp
        rwa [NNReal.coe_natCast] at this) hb.le (by dsimp only [m] at hc'; omega) (by
        rw [hT] at hearn
        change (v - 4*ε)*r ≤ _
        linarith)
    refine ⟨j,hj,fun hin => hc'' j hj ?_,h₂,h₃⟩
    rw [h₁]; exact hin

end TetrominoDeposition.Cell
