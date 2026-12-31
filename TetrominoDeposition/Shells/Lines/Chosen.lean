/-
Le Chen. The choice of the constants. The tube size g, the short parts and the errors
come first, then the number K of panels, then the scale r. The saving depends on r. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Lines.OneSystem
public import TetrominoDeposition.Shells.Lines.Below
public import TetrominoDeposition.Shells.Lines.StepLogs
public import TetrominoDeposition.Shells.Lines.Fit

@[expose] public section
noncomputable section

open Filter Set

namespace TetrominoDeposition.Shells.Lines

open Variables (Scales Shape)
open Interior (exitError exit_error_pos)

variable {S : Scales} {v : ℝ → ℝ} {F : Shape} {B₀ d D δ e H C A₀ R₀ D₁ : ℝ} {u : ℕ → ℝ}

/-- The conditions for fixed K and r, with the parameter u of the old estimates. -/
theorem sized (hS : S.Physical v) (hF : F.Valid S v B₀) (hd : 0 < d) (hd' : d ≤ 1)
    (hD : 0 ≤ D) (he : 0 < e) (hH : 0 ≤ H) (hC : 1 ≤ C)
    (hR₀ : 0 ≤ R₀) (hD₁ : R₀+1 ≤ D₁) (hD₁' : D+1 ≤ D₁) {u w : ℝ} (hu : 1 ≤ u) {κ : ℕ}
    {g β κ₁ τ β₂ θ q D' R₁ R₂ r s₀ : ℝ} {K : ℕ} (hg : 0 < g) (hg₁ : g ≤ e/8) (hg₂ : g ≤ δ/4)
    (hτ : 0 < τ) (hτ₁ : τ ≤ e) (hτ₃ : D*(τ/d) ≤ e/8) (hτ₄ : D*τ ≤ e/8)
    (hβ : 0 < β) (hκ₁ : 0 < κ₁)
    (hρ : 2*F.C*((H+D+3)*β+2*(κ₁*((H+D+3)+2*κ₁))) ≤ e/8) (hβ₂ : 0 < β₂)
    (hθ : 0 < θ) (hθ₁ : D*θ ≤ g/8) (hq₁ : q ≤ e/2) (hq₂ : q ≤ 1/2) (hL : 0 < stepCost S F D₁ C u w κ)
    (hR₁ : 1 ≤ R₁) (hR₂ : 0 ≤ R₂) (hK₀ : 0 < K) (hr : 0 < r) (hs : S.t₀ ≤ d*r/K)
    (hlow : exitError S D₁ C u κ+3 ≤ R₁) (hD' : exitError S D' C u κ+3 ≤ R₁)
    (hD'' : D₁+2*F.C*((H+D+3)*(K/d)+exitError S D₁ C u κ+3) ≤ D')
    (k₁ : (2*R₁+(12*R₂+4*stepCost S F D₁ C u w κ))*S.B (d*r/K) ≤ q*S.B r)
    (k₂ : 7*R₁*S.B (d*r/K) ≤ 1*S.B r) (k₃ : R₁*S.B (d*r/K) ≤ κ₁*S.B r)
    (k₄ : (D₁+stepRange S F D₁ C u κ+1)*S.W (d*r/K) ≤ g*S.W r)
    (k₅ : (D₁+1+1)*S.W (d*r/K) ≤ g*S.W r) (k₆ : (R₀+1)*S.W (d*r/K) ≤ g/8*S.W r)
    (k₇ : 1*S.W (d*r/K) ≤ g/8*S.W r) (hW : 1 ≤ S.W (d*r/K))
    (k₈ : ∀ j : ℝ, 0 ≤ j → 3*R₁*S.B (d*r/K)*j ≤ ((H+D+3)+1)*S.B r →
      (j+1)*(d*r/K) ≤ τ*r ∧ S.B ((j+1)*(d*r/K)) ≤ β*S.B r)
    (hsave : 4*R₁*S.B (d*r/K)*K = s₀*S.B r) (hs₀' : 10*H+4*D ≤ s₀)
    (hDt : D*(d/K) ≤ g/24)
    (b₁ : 2*(H+2*D+1)+2+1+s₀/K ≤ s₀*θ) (b₂ : 2*(H+2*D+1)+2+1+s₀/K ≤ g/4/(2*F.C*β₂))
    (b₃ : ∀ j : ℝ, 0 ≤ j → j < θ*K → S.B ((j+1)*(d*r/K)) ≤ β₂*S.B r) :
    Sized S F w C u κ d D δ e H D₁ R₀ K r (d*r/K) (d/K) g s₀ (3*R₂*S.B (d*r/K)) R₁
      β κ₁ (H+D+3) τ β₂ 1 θ (g/4) (g/8) (H+2*D+1) := by
  have hFC : 0 < F.C := zero_lt_one.trans_le hF.C_ge
  have hD₁₀ : 0 < D₁ := by linarith
  have hu₀ : 0 ≤ u := zero_le_one.trans hu
  have hK : (0:ℝ) < K := Nat.cast_pos.mpr hK₀
  have hs₀ : 0 < d*r/K := hS.t₀_pos.trans_le hs
  set s := d*r/K with hsd
  have hb := hS.pos r hr
  have hbs := hS.pos s hs₀
  have hWr := hS.W_pos hr
  have hs₀₀ : 0 ≤ s₀ := by linarith
  have hsK : 0 ≤ s₀/K := by positivity
  have hDt₀ : 0 ≤ D*(d/K) := by positivity
  -- the small terms against b(r)
  let x := stepCost S F D₁ C (u) w κ*S.B s
  have hx : 0 ≤ x := mul_nonneg hL.le hbs.le
  let y := R₁*S.B s
  have hy : 0 ≤ y := mul_nonneg (by linarith) hbs.le
  let z := R₂*S.B s
  have hz : 0 ≤ z := mul_nonneg (hR₂) hbs.le
  have hsum : 2*y+(12*z+4*x) ≤ q*S.B r := by
    change (2*R₁+(12*R₂+4*stepCost S F D₁ C (u) w κ))*S.B s ≤ _ at k₁
    change 2*(R₁*S.B s)+(12*(R₂*S.B s)+4*(stepCost S F D₁ C (u) w κ*S.B s)) ≤ _
    linarith
  have hqb₁ : q*S.B r ≤ e/2*S.B r := mul_le_mul_of_nonneg_right hq₁ hb.le
  have hqb₂ : q*S.B r ≤ 1/2*S.B r := mul_le_mul_of_nonneg_right hq₂ hb.le
  have hzz : 3*R₂*S.B s = 3*z := mul_assoc _ _ _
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
      have h₁ : s ≤ ((j:ℝ)+1)*s := le_mul_of_one_le_left hs₀.le (by linarith [j.cast_nonneg (α := ℝ)])
      have h₂ := wider_le hS hFC.le (D := D₁) (C := C) (u := u) hd hd' hK₀ κ hs h₁ (show 0 ≤ H+D+3 by linarith)
      have h₅ := exit_mono (S := S) (C := C) hS κ
        (hD₁₀.le.trans (wider_ge hS hF _ κ hD₁₀ (hu) hC)) (h₂.trans hD'') hu₀ le_rfl (by linarith)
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
      have h₂ : (g/4+g/8)*S.W r ≤ (g-2*D*(d/K)-g/8-D*(θ*d+d/K))*S.W r :=
        mul_le_mul_of_nonneg_right (by linarith) hWr.le
      linarith
    short := fun j hj => b₃ j j.cast_nonneg hj
    long := by
      have h₁ : H+2*D+1+1 ≤ 3/4*(s₀*θ) := by linarith
      have h₂ := mul_le_mul_of_nonneg_right h₁ hb.le
      have h₃ : 3*R₁*(θ*K)*S.B s = 3/4*θ*(4*R₁*S.B s*K) := by ring
      rw [h₃,hsave]
      linarith
    away := by linarith
    posρ := by positivity
    posτ := hτ.le
    posA := by rw [hzz]; change 0 ≤ 2*(3*z)+2*x; linarith
    posH := hH
    cheap := by
      rw [hzz]
      change H*S.B r+y+(D*S.B r+(2*(3*z)+2*x)) ≤ (H+D+3)*S.B r
      linarith
    gains := by
      rw [hzz]
      change H*S.B r+2*y+2*(D*S.B r+(2*(3*z)+2*x)) < (H+2*D+1)*S.B r
      linarith
    ends := hτ₁
    close := by linarith
    cost := by
      rw [hzz]
      change D*S.B r*(2*τ/d)+(2*(3*z)+2*x)+2*y ≤ e*S.B r
      have h₁ := mul_le_mul_of_nonneg_right hτ₃ hb.le
      have h₂ : D*S.B r*(2*τ/d) = 2*(D*(τ/d)*S.B r) := by ring
      rw [h₂]
      have : 0 ≤ e*S.B r := by positivity
      linarith
    sites := hD₁'
    tube_near := by linarith
    offset := by linarith
    error := by rw [hzz]; have : 0 ≤ e*S.B r := by positivity
                linarith }

/-- u is the parameter of the old estimates and A₀ the constant for the cost of a change. -/
theorem chosen (hS : S.Physical v) (hF : F.Valid S v B₀) (hd : 0 < d) (hd' : d ≤ 1)
    (hD : 0 ≤ D) (hδ : 0 < δ) (he : 0 < e) (hH : 0 ≤ H) (hC : 1 ≤ C) (hA₀ : 0 ≤ A₀)
    (hR₀ : 0 ≤ R₀) (hD₁ : R₀+1 ≤ D₁) (hD₁' : D+1 ≤ D₁) (hu : ∀ K, 1 ≤ u K) (hu' : LogBound u)
    (w : ℝ) (κ : ℕ) :
    ∃ (g β κ₁ G τ β₂ κ₂ θ δ₁ ρ₁ M : ℝ) (A H₁ H₂ u₁ u₂ R₁ R₂ : ℕ → ℝ), 0 < g ∧
      (∀ K, 1 ≤ H₁ K ∧ 1 ≤ H₂ K ∧ u K+A₀*H₁ K^2 ≤ u₁ K ∧ u K+A₀*H₂ K^2 ≤ u₂ K) ∧
      ∀ᶠ K : ℕ in atTop, 0 < K ∧ ∀ r : ℝ, 0 < r → S.t₀ ≤ d*r/K → 1 ≤ S.W (d*r/K) →
        ∃ s₀ : ℝ, 10*H ≤ s₀ ∧ s₀ ≤ 4*R₁ K*K ∧
          Levels S F w C (u K) κ D₁ (g/(d/K)+1) (A K) (u₁ K) (u₂ K) (H₁ K) (H₂ K) (R₁ K) (R₂ K) ∧
          Sized S F w C (u K) κ d D δ e H D₁ R₀ K r (d*r/K) (d/K) g s₀
            (3*R₂ K*S.B (d*r/K)) (R₁ K) β κ₁ G τ β₂ κ₂ θ δ₁ ρ₁ M := by
  have hFC : 0 < F.C := zero_lt_one.trans_le hF.C_ge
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
  obtain ⟨β,κ₁,hβ,hκ₁,-,hρ,hfit⟩ := fit hS hd hd' hG (show 0 < e/8 by linarith) hτ hFC one_pos
  obtain ⟨β₂,θ,hβ₂,hθ,hθ₀,hbelow⟩ := constants_below hS hd hd' (M := 2*M+2) (by linarith)
    (show 0 < g/4 by linarith) hFC (show 0 < g/(8*(D+1)) by positivity)
  have hθ₁ : D*θ ≤ g/8 := by
    have := (le_div_iff₀ (show 0 < 8*(D+1) by positivity)).mp hθ₀
    nlinarith
  -- the numbers for each K
  have hu₀ K : 0 ≤ u K := zero_le_one.trans (hu K)
  have hE K : 0 < exitError S D₁ C (u K) κ := exit_error_pos hS hD₁₀ (hu K) hC
  have hEl : LogBound fun K => exitError S D₁ C (u K) κ :=
    error_log hS κ (fun _ => hD₁₀.le) hu₀ hu' (.const _)
  obtain ⟨hL',hρ'⟩ := step_log (S := S) (F := F) (C := C) hS hFC.le hD₁₀.le κ w hu₀ hu'
  have hlink K : 0 < linkCost S F D₁ C (u K) κ := by
    unfold linkCost; have := hE K; positivity
  have hL K : 0 < stepCost S F D₁ C (u K) w κ := by
    unfold stepCost; have := hlink K; positivity
  have hstep K : 0 < stepRange S F D₁ C (u K) κ := by
    unfold stepRange; have := hlink K; have := hE K; positivity
  let c₁ := g/d+2*F.C*G/d
  have hc₁ : 0 ≤ c₁ := by positivity
  let c₂ := 1+D₁+6*F.C
  have hc₂ : 0 < c₂ := by positivity
  let D' : ℕ → ℝ := fun K => c₁*(K:ℝ)^1+(c₂+2*F.C*exitError S D₁ C (u K) κ)
  have hin K : 0 < c₂+2*F.C*exitError S D₁ C (u K) κ := by have := hE K; positivity
  have hD'₀ K : 0 < D' K := add_pos_of_nonneg_of_pos (by positivity) (hin K)
  have hD'l : LogBound fun K => Real.log (2+D' K) :=
    (LogBound.log_pow hc₁ 1).log_add
      (((LogBound.const c₂).add ((LogBound.const (2*F.C)).mul hEl fun K => (hE K).le)).log
        fun K => (hin K).le) (fun K => by positivity) fun K => (hin K).le
  obtain ⟨A,H₁,H₂,u₁,u₂,R₁,R₂,-,hR₁l,hR₂l,-,-,-,-,hn⟩ :=
    numbers (k := κ) hS hD₁₀ hC hL hL' hA₀ hD'₀ hu hu' hD'l
  have hR₁ K : 1 ≤ R₁ K := (hn K).2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hR₂ K : 0 ≤ R₂ K := by
    have := (hn K).2.2.2.2.2.2.2.2.1; linarith [hR₁ K]
  let f : ℕ → ℝ := fun K => 2*R₁ K+(12*R₂ K+4*stepCost S F D₁ C (u K) w κ)
  have hf : LogBound f := ((LogBound.const 2).mul hR₁l fun K => by linarith [hR₁ K]).add
    (((LogBound.const 12).mul hR₂l hR₂).add ((LogBound.const 4).mul hL' fun K => (hL K).le))
  have hf₀ K : 0 ≤ f K := by
    change 0 ≤ 2*R₁ K+(12*R₂ K+4*stepCost S F D₁ C (u K) w κ)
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
  have hroom : LogBound fun K => D₁+stepRange S F D₁ C (u K) κ+1 :=
    ((LogBound.const D₁).add hρ').add (.const 1)
  filter_upwards [hf.small hS hd hd' hq,
    ((LogBound.const 7).mul hR₁l fun K => by linarith [hR₁ K]).small hS hd hd' one_pos,
    hR₁l.small hS hd hd' hκ₁,hroom.width (fun K => by linarith [hstep K]) hS hd hd' hg,
    width_small hS hd hd' (D₁+1+1) hg,width_small hS hd hd' (R₀+1) (show 0 < g/8 by linarith),
    width_small hS hd hd' 1 (show 0 < g/8 by linarith),hfit,hbelow m C₁,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (24*D*d/g),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop ((10*H+4*D)^2/d)]
    with K k₁ k₂ k₃ k₄ k₅ k₆ k₇ k₈ k₉ k₁₀ k₁₁
  have hK : (0:ℝ) < K := Nat.cast_pos.mpr k₁.1
  refine ⟨k₁.1,fun r hr hs hW => ?_⟩
  replace k₁ := k₁.2 r hs
  replace k₂ := k₂.2 r hs
  replace k₃ := k₃.2 r hs
  replace k₄ := k₄.2 r hs
  replace k₅ := k₅.2 r hs
  replace k₆ := k₆.2 r hs
  replace k₇ := k₇.2 r hs
  have hs₀ : 0 < d*r/K := hS.t₀_pos.trans_le hs
  set s := d*r/K with hsd
  have hb := hS.pos r hr
  have hbs := hS.pos s hs₀
  obtain ⟨n₁,-,-,n₄,n₅,n₆,n₇,n₈,n₉,n₁₀,n₁₁,n₁₂,n₁₃,n₁₄,n₁₅⟩ := hn K
  have hsr : s ≤ r := by
    rw [hsd,div_le_iff₀ hK]
    have : (1:ℝ) ≤ K := by exact_mod_cast k₈.1
    nlinarith
  have hbb : S.B s ≤ S.B r := hS.mono hs₀ hr hsr
  let s₀ := 4*R₁ K*S.B s*K/S.B r
  have hsave : 4*R₁ K*S.B s*K = s₀*S.B r := by
    change _ = 4*R₁ K*S.B s*K/S.B r*S.B r
    field_simp
  have hs₀' : 10*H+4*D ≤ s₀ := by
    have h₁ := saving_large hS hd hd' k₈.1 hs
    have h₂ : 10*H+4*D ≤ Real.sqrt (d*K) := by
      refine Real.le_sqrt_of_sq_le ?_
      have := (div_le_iff₀ hd).mp k₁₁
      linarith
    refine le_of_mul_le_mul_right ?_ hb
    rw [← hsave]
    have h₃ := mul_le_mul_of_nonneg_right h₂ hb.le
    have h₄ : 0 ≤ K*S.B s := by positivity
    have h₅ : 1*(K*S.B s) ≤ 4*R₁ K*(K*S.B s) :=
      mul_le_mul_of_nonneg_right (by linarith) h₄
    change _ ≤ K*S.B s at h₁
    linarith
  have hDt : D*(d/K) ≤ g/24 := by
    have := (div_le_iff₀ hg).mp k₁₀
    rw [mul_div_assoc',div_le_iff₀ hK]
    linarith
  have hold : exitError S (g/(d/K)+1) C (u K) κ ≤ exitError S (D' K) C (u K) κ := by
    refine exit_mono hS κ (by positivity) ?_ (hu₀ K) le_rfl (by linarith)
    have h₁ : g/(d/K) = g/d*K := by field_simp
    have h₂ : D' K = g/d*K+1+(2*F.C*G/d*K+(D₁+6*F.C+2*F.C*exitError S D₁ C (u K) κ)) := by
      change (g/d+2*F.C*G/d)*(K:ℝ)^1+(1+D₁+6*F.C+2*F.C*exitError S D₁ C (u K) κ) = _
      ring
    have h₃ := hE K
    rw [h₁,h₂]
    exact le_add_of_nonneg_right (by positivity)
  have hlow : exitError S D₁ C (u K) κ+3 ≤ R₁ K := by
    have h₁ : u K ≤ u₁ K :=
      (le_add_of_nonneg_right (mul_nonneg hA₀ (sq_nonneg (H₁ K)))).trans (hn K).2.1
    have := exit_mono (S := S) (C := C) hS κ hD₁₀.le (le_refl D₁) (hu₀ K) h₁ (by linarith)
    linarith
  have hbig : D₁+2*F.C*(G*(K/d)+exitError S D₁ C (u K) κ+3) ≤ D' K := by
    have h₄ : D' K = g/d*K+1+(D₁+2*F.C*(G*(K/d)+exitError S D₁ C (u K) κ+3)) := by
      change (g/d+2*F.C*G/d)*(K:ℝ)^1+(1+D₁+6*F.C+2*F.C*exitError S D₁ C (u K) κ) = _
      ring
    rw [h₄]
    exact le_add_of_nonneg_left (by positivity)
  obtain ⟨b₁,b₂,b₃⟩ := k₉.2 r hs (R₁ K) n₁₅ (hm K k₈.1) s₀ hsave
  refine ⟨s₀,by linarith,?_,⟨n₄,n₅,by linarith,n₇,n₈,n₉,n₁₀,n₁₁,n₁₂,n₁₃,n₁₄⟩,?_⟩
  · refine le_of_mul_le_mul_right ?_ hb
    rw [← hsave]
    have := mul_le_mul_of_nonneg_left hbb (show 0 ≤ 4*R₁ K*K by positivity)
    linarith
  · exact sized hS hF hd hd' hD he hH hC hR₀ hD₁ hD₁' (hu K) hg hg₁ hg₂ hτ hτ₁ hτ₃ hτ₄ hβ hκ₁
      hρ hβ₂ hθ hθ₁ hq₁ hq₂ (hL K) n₁₅ (hR₂ K) k₈.1 hr hs hlow (by linarith [hL K]) hbig k₁ k₂ k₃ k₄ k₅
      k₆ k₇ hW (k₈.2 r hs (R₁ K) n₁₅) hsave hs₀' hDt b₁ b₂ b₃

end TetrominoDeposition.Shells.Lines
