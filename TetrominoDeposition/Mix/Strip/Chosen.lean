/-
Le Chen. L:mix-a71: the choice of all constants, common to all fractions.
Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Strip.System
public import TetrominoDeposition.Shells.Lines.Chosen

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Mix.Strip

open Cell (AxisZ Tag)
open Shells Shells.Lines
open Diameter (splice_before_lt_after)

variable {κ : Const}

/-- The conditions for fixed K and r, with the parameter u of the old estimates. -/
theorem sized (U : Units κ) {d D δ e H C R₀ D₁ : ℝ} (hd : 0 < d) (hd' : d ≤ 1)
    (hD : 0 ≤ D) (he : 0 < e) (hH : 0 ≤ H) (hC : 1 ≤ C)
    (hR₀ : 0 ≤ R₀) (hD₁ : R₀+1 ≤ D₁) (hD₁' : D+1 ≤ D₁) {u : ℝ} (hu : 1 ≤ u) {ν : ℕ}
    {g β κ₁ τ β₂ θ q D' R₁ R₂ r s₀ : ℝ} {K : ℕ} (hg : 0 < g) (hg₁ : g ≤ e/8) (hg₂ : g ≤ δ/4)
    (hτ : 0 < τ) (hτ₁ : τ ≤ e) (hτ₃ : D*(τ/d) ≤ e/8) (hτ₄ : D*τ ≤ e/8)
    (hβ : 0 < β) (hκ₁ : 0 < κ₁)
    (hρ : 2*κ.C*((H+D+3)*β+2*(κ₁*((H+D+3)+2*κ₁))) ≤ e/8) (hβ₂ : 0 < β₂)
    (hθ : 0 < θ) (hθ₁ : D*θ ≤ g/8) (hq₁ : q ≤ e/2) (hq₂ : q ≤ 1/2) (hL : 0 < stepCost κ D₁ C u ν)
    (hR₁ : 1 ≤ R₁) (hR₂ : 0 ≤ R₂) (hK₀ : 0 < K) (hr : 0 < r) (hs : κ.t₀ ≤ U.α*(d*r/K))
    (hlow : exitError κ D₁ C u ν+3 ≤ R₁) (hD' : exitError κ D' C u ν+3 ≤ R₁)
    (hD'' : D₁+2*κ.C*((H+D+3)*(K/d)+exitError κ D₁ C u ν+3) ≤ D')
    (k₁ : (2*R₁+(12*R₂+4*stepCost κ D₁ C u ν))*U.b (d*r/K) ≤ q*U.b r)
    (k₂ : 7*R₁*U.b (d*r/K) ≤ 1*U.b r) (k₃ : R₁*U.b (d*r/K) ≤ κ₁*U.b r)
    (k₄ : (D₁+stepRange κ D₁ C u ν+1)*U.S.W (d*r/K) ≤ g*U.S.W r)
    (k₅ : (D₁+1+1)*U.S.W (d*r/K) ≤ g*U.S.W r) (k₆ : (R₀+1)*U.S.W (d*r/K) ≤ g/8*U.S.W r)
    (k₇ : 1*U.S.W (d*r/K) ≤ g/8*U.S.W r) (hW : 1 ≤ U.S.W (d*r/K))
    (k₈ : ∀ j : ℝ, 0 ≤ j → 3*R₁*U.b (d*r/K)*j ≤ ((H+D+3)+1)*U.b r →
      (j+1)*(d*r/K) ≤ τ*r ∧ U.b ((j+1)*(d*r/K)) ≤ β*U.b r)
    (hsave : 4*R₁*U.b (d*r/K)*K = s₀*U.b r) (hs₀' : 10*H+4*D ≤ s₀)
    (hDt : D*(d/K) ≤ g/24)
    (b₁ : 2*(H+2*D+1)+2+1+s₀/K ≤ s₀*θ) (b₂ : 2*(H+2*D+1)+2+1+s₀/K ≤ g/4/(2*κ.C*β₂))
    (b₃ : ∀ j : ℝ, 0 ≤ j → j < θ*K → U.b ((j+1)*(d*r/K)) ≤ β₂*U.b r) :
    Sized U C u ν d D δ e H D₁ R₀ K r (d*r/K) (d/K) g s₀ (3*R₂*U.b (d*r/K)) R₁
      β κ₁ (H+D+3) τ β₂ 1 θ (g/4) (g/8) (H+2*D+1) := by
  have hFC : 0 < κ.C := κ.C_pos
  have hD₁₀ : 0 < D₁ := by linarith
  have hu₀ : 0 ≤ u := zero_le_one.trans hu
  have hK : (0:ℝ) < K := Nat.cast_pos.mpr hK₀
  have hs₀ : 0 < d*r/K := U.pos_of_ge hs
  set s := d*r/K with hsd
  have hb := U.b_pos r
  have hbs := U.b_pos s
  have hWr := U.W_pos r
  have hs₀₀ : 0 ≤ s₀ := by linarith
  have hsK : 0 ≤ s₀/K := by positivity
  have hDt₀ : 0 ≤ D*(d/K) := by positivity
  -- the small terms against `U.b r`
  let x := stepCost κ D₁ C u ν*U.b s
  have hx : 0 ≤ x := mul_nonneg hL.le hbs.le
  let y := R₁*U.b s
  have hy : 0 ≤ y := mul_nonneg (by linarith) hbs.le
  let z := R₂*U.b s
  have hz : 0 ≤ z := mul_nonneg (hR₂) hbs.le
  have hsum : 2*y+(12*z+4*x) ≤ q*U.b r := by
    change (2*R₁+(12*R₂+4*stepCost κ D₁ C u ν))*U.b s ≤ _ at k₁
    change 2*(R₁*U.b s)+(12*(R₂*U.b s)+4*(stepCost κ D₁ C u ν*U.b s)) ≤ _
    linarith
  have hqb₁ : q*U.b r ≤ e/2*U.b r := mul_le_mul_of_nonneg_right hq₁ hb.le
  have hqb₂ : q*U.b r ≤ 1/2*U.b r := mul_le_mul_of_nonneg_right hq₂ hb.le
  have hzz : 3*R₂*U.b s = 3*z := mul_assoc _ _ _
  exact {
    posr := hr
    posd := hd
    strip := hd'
    post := by positivity
    posK := hK₀
    step := by rw [hsd]; ring
    full := by field_simp
    posD := hD
    apart := by linarith
    box := hR₀
    size := hD₁
    room := k₄
    room' := k₅
    save := hsave
    one := hR₁
    posG := by linarith
    low := hlow
    wide := fun j => by
      have h₁ : s ≤ ((j:ℝ)+1)*s := le_mul_of_one_le_left hs₀.le (by linarith [j.cast_nonneg (α :=
          ℝ)])
      have h₂ := wider_le U (D := D₁) (C := C) (u := u) hd hd' hK₀ ν hs h₁
        (show 0 ≤ H+D+3 by linarith)
      have h₅ := exit_mono (κ := κ) (C := C) ν
        (hD₁₀.le.trans (wider_ge _ ν hD₁₀ (hu) hC)) (h₂.trans hD'') hu₀ le_rfl (by linarith)
      linarith
    small₁ := k₃
    small := by change y ≤ _; linarith
    outer := fun j hj => k₈ j j.cast_nonneg hj
    posβ := hβ₂
    posδ := by linarith
    small₂ := k₂
    near := k₆
    gap := by
      have h₁ : D*(θ*d) ≤ D*θ := by
        rw [← mul_assoc]; exact mul_le_of_le_one_right (by positivity) hd'
      have h₂ : (g/4+g/8)*U.S.W r ≤ (g-2*D*(d/K)-g/8-D*(θ*d+d/K))*U.S.W r :=
        mul_le_mul_of_nonneg_right (by linarith) hWr.le
      linarith
    short := fun j hj => b₃ j j.cast_nonneg hj
    long := by
      have h₁ : H+2*D+1+1 ≤ 3/4*(s₀*θ) := by linarith
      have h₂ := mul_le_mul_of_nonneg_right h₁ hb.le
      have h₃ : 3*R₁*(θ*K)*U.b s = 3/4*θ*(4*R₁*U.b s*K) := by ring
      rw [h₃,hsave]
      linarith
    away := by linarith
    posρ := by positivity
    posτ := hτ.le
    posA := by rw [hzz]; change 0 ≤ 2*(3*z)+2*x; linarith
    posH := hH
    cheap := by
      rw [hzz]
      change H*U.b r+y+(D*U.b r+(2*(3*z)+2*x)) ≤ (H+D+3)*U.b r
      linarith
    gains := by
      rw [hzz]
      change H*U.b r+2*y+2*(D*U.b r+(2*(3*z)+2*x)) < (H+2*D+1)*U.b r
      linarith
    ends := hτ₁
    close := by linarith
    cost := by
      rw [hzz]
      change D*U.b r*(2*τ/d)+(2*(3*z)+2*x)+2*y ≤ e*U.b r
      have h₁ := mul_le_mul_of_nonneg_right hτ₃ hb.le
      have h₂ : D*U.b r*(2*τ/d) = 2*(D*(τ/d)*U.b r) := by ring
      rw [h₂]
      have : 0 ≤ e*U.b r := by positivity
      linarith
    sites := hD₁'
    tube_near := by linarith
    offset := by linarith
    error := by rw [hzz]; have : 0 ≤ e*U.b r := by positivity
                linarith }

/-- u is the parameter of the old estimates and A₀ the constant for the cost of a change. -/
theorem chosen (κ : Const) {d D δ e H C A₀ R₀ D₁ : ℝ} {u : ℕ → ℝ} (hd : 0 < d) (hd' : d ≤ 1)
    (hD : 0 ≤ D) (hδ : 0 < δ) (he : 0 < e) (hH : 0 ≤ H) (hC : 1 ≤ C) (hA₀ : 0 ≤ A₀)
    (hR₀ : 0 ≤ R₀) (hD₁ : R₀+1 ≤ D₁) (hD₁' : D+1 ≤ D₁) (hu : ∀ K, 1 ≤ u K) (hu' : LogBound u) (ν :
        ℕ) :
    ∃ (g β κ₁ G τ β₂ κ₂ θ δ₁ ρ₁ M : ℝ) (A H₁ H₂ u₁ u₂ R₁ R₂ : ℕ → ℝ), 0 < g ∧
      (∀ K, 1 ≤ H₁ K ∧ 1 ≤ H₂ K ∧ u K+A₀*H₁ K^2 ≤ u₁ K ∧ u K+A₀*H₂ K^2 ≤ u₂ K) ∧
      ∀ᶠ K : ℕ in atTop, 0 < K ∧ ∀ (U : Units κ) (r : ℝ), 0 < r → κ.t₀ ≤ U.α*(d*r/K) → 1 ≤ U.S.W
          (d*r/K) →
        ∃ s₀ : ℝ, 10*H ≤ s₀ ∧ s₀ ≤ 4*R₁ K*K ∧
          Levels κ C (u K) ν D₁ (g/(d/K)+1) (A K) (u₁ K) (u₂ K) (H₁ K) (H₂ K) (R₁ K) (R₂ K) ∧
          Sized U C (u K) ν d D δ e H D₁ R₀ K r (d*r/K) (d/K) g s₀
            (3*R₂ K*U.b (d*r/K)) (R₁ K) β κ₁ G τ β₂ κ₂ θ δ₁ ρ₁ M := by
  have hFC : 0 < κ.C := κ.C_pos
  have hD₁₀ : 0 < D₁ := by linarith
  have hD1 : 0 < D+1 := by linarith
  -- the sizes before K
  let g := min (e/8) (δ/4)
  have hg : 0 < g := lt_min (by linarith) (by linarith)
  have hg₁ : g ≤ e/8 := min_le_left _ _
  have hg₂ : g ≤ δ/4 := min_le_right _ _
  let τ := min e (e*d/(8*(D+1)))
  have hτ : 0 < τ := lt_min he (by positivity)
  have hτ₁ : τ ≤ e := min_le_left _ _
  have hτ₂ : τ*(8*(D+1)) ≤ e*d := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hτ₃ : D*(τ/d) ≤ e/8 := by
    rw [mul_div_assoc',div_le_iff₀ hd]
    nlinarith
  have hτ₄ : D*τ ≤ e/8 := by
    have : D*τ ≤ D*(τ/d) := mul_le_mul_of_nonneg_left (le_div_self hτ.le hd hd') hD
    linarith
  let G := H+D+3
  have hG : 0 ≤ G := by change 0 ≤ H+D+3; linarith
  let M := H+2*D+1
  have hM : 0 ≤ M := by change 0 ≤ H+2*D+1; linarith
  obtain ⟨β,κ₁,hβ,hκ₁,-,hρ,hfit⟩ := fit κ hd hd' hG (show 0 < e/8 by linarith) hτ hFC one_pos
  obtain ⟨β₂,θ,hβ₂,hθ,hθ₀,hbelow⟩ := constants_below κ hd hd' (M := 2*M+2) (by linarith)
    (show 0 < g/4 by linarith) hFC (show 0 < g/(8*(D+1)) by positivity)
  have hθ₁ : D*θ ≤ g/8 := by
    have := (le_div_iff₀ (show 0 < 8*(D+1) by positivity)).mp hθ₀
    nlinarith
  -- the numbers for each K
  have hu₀ K : 0 ≤ u K := zero_le_one.trans (hu K)
  have hE K : 0 < exitError κ D₁ C (u K) ν := exit_error_pos _ hD₁₀ (hu K) hC
  have hEl : LogBound fun K => exitError κ D₁ C (u K) ν :=
    error_log κ ν (fun _ => hD₁₀.le) hu₀ hu' (.const _)
  obtain ⟨hL',hρ'⟩ := step_log κ (C := C) hD₁₀.le ν hu₀ hu'
  have hlink K : 0 < linkCost κ D₁ C (u K) ν := by
    unfold linkCost; have := hE K; have := κ.C_pos; positivity
  have hL K : 0 < stepCost κ D₁ C (u K) ν := by
    unfold stepCost; have := hlink K; have := κ.V_ge; positivity
  have hstep K : 0 < stepRange κ D₁ C (u K) ν := by
    unfold stepRange; have := hlink K; have := hE K; have := κ.C_pos; positivity
  let c₁ := g/d+2*κ.C*G/d
  have hc₁ : 0 ≤ c₁ := by positivity
  let c₂ := 1+D₁+6*κ.C
  have hc₂ : 0 < c₂ := by positivity
  let D' : ℕ → ℝ := fun K => c₁*(K:ℝ)^1+(c₂+2*κ.C*exitError κ D₁ C (u K) ν)
  have hin K : 0 < c₂+2*κ.C*exitError κ D₁ C (u K) ν := by have := hE K; positivity
  have hD'₀ K : 0 < D' K := add_pos_of_nonneg_of_pos (by positivity) (hin K)
  have hD'l : LogBound fun K => Real.log (2+D' K) :=
    (LogBound.log_pow hc₁ 1).log_add
      (((LogBound.const c₂).add ((LogBound.const (2*κ.C)).mul hEl fun K => (hE K).le)).log
        fun K => (hin K).le) (fun K => by positivity) fun K => (hin K).le
  obtain ⟨A,H₁,H₂,u₁,u₂,R₁,R₂,-,hR₁l,hR₂l,-,-,-,-,hn⟩ :=
    numbers κ (k := ν) hD₁₀ hC hL hL' hA₀ hD'₀ hu hu' hD'l
  have hR₁ K : 1 ≤ R₁ K := (hn K).2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hR₂ K : 0 ≤ R₂ K := by
    have := (hn K).2.2.2.2.2.2.2.2.1; linarith [hR₁ K]
  let f : ℕ → ℝ := fun K => 2*R₁ K+(12*R₂ K+4*stepCost κ D₁ C (u K) ν)
  have hf : LogBound f := ((LogBound.const 2).mul hR₁l fun K => by linarith [hR₁ K]).add
    (((LogBound.const 12).mul hR₂l hR₂).add ((LogBound.const 4).mul hL' fun K => (hL K).le))
  have hf₀ K : 0 ≤ f K := by
    change 0 ≤ 2*R₁ K+(12*R₂ K+4*stepCost κ D₁ C (u K) ν)
    linarith [hR₁ K,hR₂ K,hL K]
  let q := min (e/2) (1/2)
  have hq : 0 < q := lt_min (by linarith) (by norm_num)
  have hq₁ : q ≤ e/2 := min_le_left _ _
  have hq₂ : q ≤ 1/2 := min_le_right _ _
  obtain ⟨m,C₁,hC₁,hm⟩ := hR₁l
  have hR₁l : LogBound R₁ := ⟨m,C₁,hC₁,hm⟩
  refine ⟨g,β,κ₁,G,τ,β₂,1,θ,g/4,g/8,M,A,H₁,H₂,u₁,u₂,R₁,R₂,hg,fun K => ?_,?_⟩
  · obtain ⟨h₁,h₂,h₃,-,-,-,-,-,-,-,h₄,-⟩ := hn K
    exact ⟨h₁,h₁.trans h₄,h₂,h₃⟩
  have hroom : LogBound fun K => D₁+stepRange κ D₁ C (u K) ν+1 :=
    ((LogBound.const D₁).add hρ').add (.const 1)
  filter_upwards [bound_small (κ := κ) hf hd hd' hq,
    bound_small ((LogBound.const 7).mul hR₁l fun K => by linarith [hR₁ K]) hd hd' one_pos,
    bound_small hR₁l hd hd' hκ₁,bound_width hroom (fun K => by linarith [hstep K]) hd hd' hg,
    width_small hd hd' (D₁+1+1) hg,width_small hd hd' (R₀+1) (show 0 < g/8 by linarith),
    width_small hd hd' 1 (show 0 < g/8 by linarith),hfit,hbelow m C₁,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (24*D*d/g),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop ((10*H+4*D)^2/d)]
    with K k₁ k₂ k₃ k₄ k₅ k₆ k₇ k₈ k₉ k₁₀ k₁₁
  have hK : (0:ℝ) < K := Nat.cast_pos.mpr k₁.1
  refine ⟨k₁.1,fun U r hr hs hW => ?_⟩
  replace k₁ := k₁.2 U r hs
  replace k₂ := k₂.2 U r hs
  replace k₃ := k₃.2 U r hs
  replace k₄ := k₄.2 U r hs
  replace k₅ := k₅.2 U r hs
  replace k₆ := k₆.2 U r hs
  replace k₇ := k₇.2 U r hs
  have hs₀ : 0 < d*r/K := U.pos_of_ge hs
  set s := d*r/K with hsd
  have hb := U.b_pos r
  have hbs := U.b_pos s
  obtain ⟨n₁,-,-,n₄,n₅,n₆,n₇,n₈,n₉,n₁₀,n₁₁,n₁₂,n₁₃,n₁₄,n₁₅⟩ := hn K
  have hsr : s ≤ r := by
    rw [hsd,div_le_iff₀ hK]
    have : (1:ℝ) ≤ K := by exact_mod_cast k₈.1
    nlinarith
  have hbb : U.b s ≤ U.b r := U.b_mono hsr
  let s₀ := 4*R₁ K*U.b s*K/U.b r
  have hsave : 4*R₁ K*U.b s*K = s₀*U.b r := by
    change _ = 4*R₁ K*U.b s*K/U.b r*U.b r
    field_simp
  have hs₀' : 10*H+4*D ≤ s₀ := by
    have h₁ := saving_large U hd hd' k₈.1 hs
    have h₂ : 10*H+4*D ≤ Real.sqrt (d*K) := by
      refine Real.le_sqrt_of_sq_le ?_
      have := (div_le_iff₀ hd).mp k₁₁
      linarith
    refine le_of_mul_le_mul_right ?_ hb
    rw [← hsave]
    have h₃ := mul_le_mul_of_nonneg_right h₂ hb.le
    have h₄ : 0 ≤ K*U.b s := by positivity
    have h₅ : 1*(K*U.b s) ≤ 4*R₁ K*(K*U.b s) :=
      mul_le_mul_of_nonneg_right (by linarith) h₄
    change _ ≤ K*U.b s at h₁
    linarith
  have hDt : D*(d/K) ≤ g/24 := by
    have := (div_le_iff₀ hg).mp k₁₀
    rw [mul_div_assoc',div_le_iff₀ hK]
    linarith
  have hold : exitError κ (g/(d/K)+1) C (u K) ν ≤ exitError κ (D' K) C (u K) ν := by
    refine exit_mono ν (by positivity) ?_ (hu₀ K) le_rfl (by linarith)
    have h₁ : g/(d/K) = g/d*K := by field_simp
    have h₂ : D' K = g/d*K+1+(2*κ.C*G/d*K+(D₁+6*κ.C+2*κ.C*exitError κ D₁ C (u K) ν)) := by
      change (g/d+2*κ.C*G/d)*(K:ℝ)^1+(1+D₁+6*κ.C+2*κ.C*exitError κ D₁ C (u K) ν) = _
      ring
    have h₃ := hE K
    rw [h₁,h₂]
    exact le_add_of_nonneg_right (by positivity)
  have hlow : exitError κ D₁ C (u K) ν+3 ≤ R₁ K := by
    have h₁ : u K ≤ u₁ K :=
      (le_add_of_nonneg_right (mul_nonneg hA₀ (sq_nonneg (H₁ K)))).trans (hn K).2.1
    have := exit_mono (κ := κ) (C := C) ν hD₁₀.le (le_refl D₁) (hu₀ K) h₁ (by linarith)
    linarith
  have hbig : D₁+2*κ.C*(G*(K/d)+exitError κ D₁ C (u K) ν+3) ≤ D' K := by
    have h₄ : D' K = g/d*K+1+(D₁+2*κ.C*(G*(K/d)+exitError κ D₁ C (u K) ν+3)) := by
      change (g/d+2*κ.C*G/d)*(K:ℝ)^1+(1+D₁+6*κ.C+2*κ.C*exitError κ D₁ C (u K) ν) = _
      ring
    rw [h₄]
    exact le_add_of_nonneg_left (by positivity)
  obtain ⟨b₁,b₂,b₃⟩ := k₉.2 U r hs (R₁ K) n₁₅ (hm K k₈.1) s₀ hsave
  refine ⟨s₀,by linarith,?_,⟨n₄,n₅,by linarith,n₇,n₈,n₉,n₁₀,n₁₁,n₁₂,n₁₃,n₁₄⟩,?_⟩
  · refine le_of_mul_le_mul_right ?_ hb
    rw [← hsave]
    have := mul_le_mul_of_nonneg_left hbb (show 0 ≤ 4*R₁ K*K by positivity)
    linarith
  · exact sized U hd hd' hD he hH hC hR₀ hD₁ hD₁' (hu K) hg hg₁ hg₂ hτ hτ₁ hτ₃ hτ₄ hβ hκ₁
      hρ hβ₂ hθ hθ₁ hq₁ hq₂ (hL K) n₁₅ (hR₂ K) k₈.1 hr hs hlow (by linarith [hL K]) hbig k₁ k₂ k₃
          k₄ k₅
      k₆ k₇ hW (k₈.2 U r hs (R₁ K) n₁₅) hsave hs₀' hDt b₁ b₂ b₃

end TetrominoDeposition.Mix.Strip
