/-
Le Chen. The constants of the outside parts fit with the others. The size of the tube
bounds also the enlarged box of a cheap outside part, and enters by its logarithm only. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Lines.Logs
public import TetrominoDeposition.Shells.Lines.Sizes
public import TetrominoDeposition.Shells.Lines.Range

@[expose] public section
noncomputable section

open Set Filter

namespace TetrominoDeposition.Shells.Lines

open Variables (Scales Shape)
open Interior (exitError)

variable {S : Scales} {v : ℝ → ℝ} {d : ℝ}

theorem LogBound.log {f : ℕ → ℝ} (h : LogBound f) (h₀ : ∀ K, 0 ≤ f K) :
    LogBound fun K => Real.log (2+f K) := by
  refine ((LogBound.const 1).add h).mono fun K _ => ?_
  have := Real.log_le_sub_one_of_pos (show 0 < 2+f K by linarith [h₀ K])
  linarith

theorem LogBound.log_add {f g : ℕ → ℝ} (hf : LogBound fun K => Real.log (2+f K))
    (hg : LogBound fun K => Real.log (2+g K)) (h₀ : ∀ K, 0 ≤ f K) (h₁ : ∀ K, 0 ≤ g K) :
    LogBound fun K => Real.log (2+(f K+g K)) := by
  refine (hf.add hg).mono fun K _ => ?_
  have a := h₀ K
  have b := h₁ K
  rw [← Real.log_mul (by linarith) (by linarith)]
  exact Real.log_le_log (by linarith) (by nlinarith [mul_nonneg a b])

/-- A power of log(2K) times b(s) is a small part of b(r). -/
theorem LogBound.small {f : ℕ → ℝ} (h : LogBound f) (hS : S.Physical v) (hd : 0 < d)
    (hd' : d ≤ 1) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ K : ℕ in atTop, 0 < K ∧ ∀ r : ℝ, S.t₀ ≤ d*r/K → f K*S.B (d*r/K) ≤ κ*S.B r := by
  obtain ⟨m,C,-,hf⟩ := h
  filter_upwards [panel_small hS hd hd' m C hκ] with K hK
  exact ⟨hK.1,fun r hr => (mul_le_mul_of_nonneg_right (hf K hK.1)
    (hS.pos _ (hS.t₀_pos.trans_le hr)).le).trans (hK.2 r hr)⟩

theorem exit_mono (hS : S.Physical v) {D D' C u u' : ℝ} (k : ℕ) (hD : 0 ≤ D) (hD' : D ≤ D')
    (hu : 0 ≤ u) (hu' : u ≤ u') (hC : 0 ≤ C) :
    exitError S D C u k ≤ exitError S D' C u' k := by
  have ha := hS.a_pos
  have h₀ := Real.log_nonneg (show 1 ≤ 2+S.t₀ by linarith [hS.t₀_ge])
  have h₁ := Real.log_nonneg (show 1 ≤ 2+D by linarith)
  have h₂ := Real.log_le_log (show 0 < 2+D by linarith) (show 2+D ≤ 2+D' by linarith)
  have h₃ : 0 ≤ (k:ℝ)/S.a := by positivity
  unfold exitError
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hC) hS.R_pos.le
  exact pow_le_pow_left₀ (by linarith) (by linarith) k

/-- The enlarged box of an outside part of cost at most G b(r), for all its lengths T. -/
theorem wider_le (hS : S.Physical v) {F : Shape} (hF : 0 ≤ F.C) (hd : 0 < d) (hd' : d ≤ 1)
    {K : ℕ} (hK : 0 < K) {r T D C u G : ℝ} (k : ℕ) (hr : S.t₀ ≤ d*r/K) (hT : d*r/K ≤ T)
    (hG : 0 ≤ G) :
    wider S F D C u (G*S.B r/S.B T) k ≤ D+2*F.C*(G*(K/d)+exitError S D C u k+3) := by
  have hk : (0:ℝ) < K := Nat.cast_pos.mpr hK
  have hk₁ : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hs := hS.t₀_pos.trans_le hr
  have hdr : 0 < d*r := by
    have := mul_pos hs hk
    rwa [div_mul_cancel₀ _ hk.ne'] at this
  have hr₀ : 0 < r := (mul_pos_iff_of_pos_left hd).1 hdr
  have hle : d*r/K ≤ r := (div_le_self hdr.le hk₁).trans (mul_le_of_le_one_left hr₀.le hd')
  have hB := hS.pos _ hs
  have hBT := hS.pos _ (hs.trans_le hT)
  have hBr := hS.pos r hr₀
  have hm : S.B (d*r/K) ≤ S.B T := by
    have h : S.B (d*r/K)^2 ≤ S.B T^2 := hS.W_mono hs hT
    exact (pow_le_pow_iff_left₀ hB.le hBT.le two_ne_zero).mp h
  have h := (hS.ratios _ _ hr hle).2.2
  rw [show r/(d*r/K) = K/d by field_simp] at h
  have h₁ : 1 ≤ (K:ℝ)/d := by rw [le_div_iff₀ hd]; linarith
  have h₂ : Real.sqrt (K/d) ≤ K/d := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have h₃ : S.B r/S.B T ≤ K/d :=
    ((div_le_div_of_nonneg_left hBr.le hB hm).trans h).trans h₂
  have h₄ : |G*S.B r/S.B T| ≤ G*(K/d) := by
    rw [abs_of_nonneg (by positivity),mul_div_assoc]
    exact mul_le_mul_of_nonneg_left h₃ hG
  unfold wider
  have := mul_le_mul_of_nonneg_left h₄ (show 0 ≤ 2*F.C by linarith)
  linarith

/-- The outside parts: for a cost of at most G b(r) the length is at most τ r and the range
at most ρ W_r. The constants β and κ come before K, and K before r. -/
theorem fit (hS : S.Physical v) (hd : 0 < d) (hd' : d ≤ 1) {G ρ τ F κ₀ : ℝ} (hG : 0 ≤ G)
    (hρ : 0 < ρ) (hτ : 0 < τ) (hF : 0 < F) (hκ₀ : 0 < κ₀) :
    ∃ β κ : ℝ, 0 < β ∧ 0 < κ ∧ κ ≤ κ₀ ∧ 2*F*(G*β+2*(κ*(G+2*κ))) ≤ ρ ∧
      ∀ᶠ K : ℕ in atTop, 0 < K ∧ ∀ r : ℝ, S.t₀ ≤ d*r/K → ∀ R₁ : ℝ, 1 ≤ R₁ → ∀ j : ℝ, 0 ≤ j →
        3*R₁*S.B (d*r/K)*j ≤ (G+1)*S.B r →
          (j+1)*(d*r/K) ≤ τ*r ∧ S.B ((j+1)*(d*r/K)) ≤ β*S.B r := by
  have hβ : 0 < ρ/(4*F*(G+1)) := by positivity
  obtain ⟨θ,hθ,-,hsc⟩ := short_scale hS hβ
  have hκ : 0 < min κ₀ (min 1 (ρ/(8*F*(G+2)))) := by positivity
  refine ⟨_,_,hβ,hκ,min_le_left _ _,?_,?_⟩
  · set κ := min κ₀ (min 1 (ρ/(8*F*(G+2))))
    have h₁ : κ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
    have h₂ : κ ≤ ρ/(8*F*(G+2)) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h₂
    have h₃ : 2*F*(G*(ρ/(4*F*(G+1)))) ≤ ρ/2 := by
      rw [show 2*F*(G*(ρ/(4*F*(G+1)))) = ρ/2*(G/(G+1)) by field_simp; ring]
      exact mul_le_of_le_one_right (by linarith) ((div_le_one (by linarith)).mpr (by linarith))
    have h₄ : κ*(G+2*κ) ≤ κ*(G+2) := mul_le_mul_of_nonneg_left (by linarith) hκ.le
    have h₅ := mul_le_mul_of_nonneg_left h₄ (show 0 ≤ 4*F by linarith)
    linarith
  · have hc : 0 < min (τ/d) (2*θ/d) := by positivity
    set c := min (τ/d) (2*θ/d)
    have hsq : ∀ᶠ K : ℕ in atTop, ((G+1)/c)^2/d ≤ (K:ℝ) :=
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
    have hin : ∀ᶠ K : ℕ in atTop, 2/c ≤ (K:ℝ) :=
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
    filter_upwards [hsq,hin,eventually_gt_atTop 0] with K hK₁ hK₂ hK
    refine ⟨hK,fun r hr R₁ hR₁ j hj h => ?_⟩
    have hk : (0:ℝ) < K := Nat.cast_pos.mpr hK
    have hs := hS.t₀_pos.trans_le hr
    have hB := hS.pos _ hs
    have hdr : 0 < d*r := by
      have := mul_pos hs hk
      rwa [div_mul_cancel₀ _ hk.ne'] at this
    have hr₀ : 0 < r := (mul_pos_iff_of_pos_left hd).1 hdr
    have hBr := hS.pos r hr₀
    have hq : (G+1)/c ≤ Real.sqrt (d*K) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [div_le_iff₀ hd] at hK₁
      linarith
    have hj' : 3*j ≤ c*K := by
      have h₁ := saving_large hS hd hd' hK hr
      have h₂ : 3*j*((G+1)/c*S.B r) ≤ K*((G+1)*S.B r) := by
        calc 3*j*((G+1)/c*S.B r) ≤ 3*j*(K*S.B (d*r/K)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by linarith)
              exact (mul_le_mul_of_nonneg_right hq hBr.le).trans h₁
          _ = K*(3*1*S.B (d*r/K)*j) := by ring
          _ ≤ K*(3*R₁*S.B (d*r/K)*j) := by gcongr
          _ ≤ _ := mul_le_mul_of_nonneg_left h hk.le
      have h₃ : 3*j*((G+1)/c*S.B r) = 3*j/c*((G+1)*S.B r) := by ring
      rw [h₃] at h₂
      have h₄ := le_of_mul_le_mul_right h₂ (by positivity)
      rw [div_le_iff₀ hc] at h₄
      linarith
    have h1 : 2 ≤ c*K := by
      rw [div_le_iff₀ hc] at hK₂
      linarith
    have hjc : j+1 ≤ c*K := by linarith
    have key {x : ℝ} (hx : c ≤ x/d) : (j+1)*(d*r/K) ≤ x*r := by
      have h₁ : j+1 ≤ x/d*K := hjc.trans (mul_le_mul_of_nonneg_right hx hk.le)
      calc (j+1)*(d*r/K) ≤ x/d*K*(d*r/K) := mul_le_mul_of_nonneg_right h₁ hs.le
        _ = x*r := by field_simp
    exact ⟨key (min_le_left _ _),hsc r _ (hr.trans (le_mul_of_one_le_left hs.le (by linarith)))
      (key (min_le_right _ _))⟩

end TetrominoDeposition.Shells.Lines
