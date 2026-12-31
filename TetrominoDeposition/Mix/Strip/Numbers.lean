/-
Le Chen. L:mix-a71: the constants of the strip. The number K of panels is
chosen before the fraction. The proofs follow `Shells.Lines` (Count, Sizes, Logs, Below and
Fit). Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Strip.Panel
public import TetrominoDeposition.Shells.Lines.Fit

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Mix.Strip

open Cell (AxisZ)
open Shells Shells.Lines

variable {κ : Const}

/-- All errors of size a power of log(2K) in one panel are a small part of `U.b r`, after K
and then r. The strip has length d r and K panels. -/
theorem panel_small (κ : Const) {d e : ℝ} (hd : 0 < d)
    (hd' : d ≤ 1) (m : ℕ) (C : ℝ) (he : 0 < e) :
    ∀ᶠ K : ℕ in atTop, 0 < K ∧ ∀ (U : Units κ) (r : ℝ), κ.t₀ ≤ U.α*(d*r/K) →
      C*(1+Real.log (2*K))^m*U.b (d*r/K) ≤ e*U.b r := by
  have hR := κ.R_pos
  filter_upwards [log_small κ.a_pos m C (div_pos he hR),eventually_gt_atTop 0] with K hK hK₀
  refine ⟨hK₀,fun U r hr => ?_⟩
  have hk : (0:ℝ) < K := by exact_mod_cast hK₀
  have hk₁ : (1:ℝ) ≤ K := by exact_mod_cast hK₀
  have hs := U.pos_of_ge hr
  have hdr : 0 < d*r := by
    have := mul_pos hs hk
    rwa [div_mul_cancel₀ _ hk.ne'] at this
  have hr₀ : 0 < r := (mul_pos_iff_of_pos_left hd).1 hdr
  have hle : d*r/K ≤ r := (div_le_self hdr.le hk₁).trans (mul_le_of_le_one_left hr₀.le hd')
  have h := U.b_lower hr hle
  have hq : (K:ℝ)^κ.a ≤ (r/(d*r/K))^κ.a := by
    refine Real.rpow_le_rpow hk.le ?_ κ.a_pos.le
    rw [show r/(d*r/K) = K/d by field_simp]
    exact le_div_self hk.le hd hd'
  have hB := U.b_pos (d*r/K)
  have h₁ := mul_le_mul_of_nonneg_right hK hB.le
  have h₂ := (mul_le_mul_of_nonneg_right hq hB.le).trans h
  have h₃ := mul_le_mul_of_nonneg_left h₂ (div_pos he hR).le
  have h₄ : e/κ.R*(κ.R*U.b r) = e*U.b r := by field_simp
  linarith only [h₁,h₃,h₄]

/-- K panels save at least √(d K) `U.b r` in units of the panel saving. -/
theorem saving_large (U : Units κ) {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1) {K : ℕ} (hK : 0 < K)
    {r : ℝ} (hr : κ.t₀ ≤ U.α*(d*r/K)) : Real.sqrt (d*K)*U.b r ≤ K*U.b (d*r/K) := by
  have hk : (0:ℝ) < K := Nat.cast_pos.mpr hK
  have hk₁ : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hs := U.pos_of_ge hr
  have hdr : 0 < d*r := by
    have := mul_pos hs hk
    rwa [div_mul_cancel₀ _ hk.ne'] at this
  have hr₀ : 0 < r := (mul_pos_iff_of_pos_left hd).1 hdr
  have hle : d*r/K ≤ r := (div_le_self hdr.le hk₁).trans (mul_le_of_le_one_left hr₀.le hd')
  have hB := U.b_pos (d*r/K)
  have h := (U.b_ratios hr hle).2
  rw [div_le_iff₀ hB,show r/(d*r/K) = K/d by field_simp] at h
  have hq : Real.sqrt (d*K)*Real.sqrt (K/d) = K := by
    rw [← Real.sqrt_mul (by positivity),show d*K*(K/d) = (K:ℝ)*K by field_simp,
      Real.sqrt_mul_self hk.le]
  calc Real.sqrt (d*K)*U.b r ≤ Real.sqrt (d*K)*(Real.sqrt (K/d)*U.b (d*r/K)) :=
        mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)
    _ = K*U.b (d*r/K) := by rw [← mul_assoc,hq]

/-- A short time has a small scale. -/
theorem short_scale (κ : Const) {β : ℝ} (hβ : 0 < β) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1/2 ∧ ∀ (U : Units κ) (r T : ℝ),
      κ.t₀ ≤ U.α*T → T ≤ 2*θ*r → U.b T ≤ β*U.b r := by
  have hR := κ.R_pos
  have hq : 0 < β/κ.R := div_pos hβ hR
  refine ⟨min (1/2) ((β/κ.R)^(1/κ.a)/2),lt_min (by norm_num) (by positivity),min_le_left _ _,
    fun U r T hT hTr => ?_⟩
  set θ := min (1/2) ((β/κ.R)^(1/κ.a)/2)
  have hθ₁ : 2*θ ≤ 1 := by linarith [min_le_left (1/2) ((β/κ.R)^(1/κ.a)/2)]
  have hθ₂ : 2*θ ≤ (β/κ.R)^(1/κ.a) := by linarith [min_le_right (1/2) ((β/κ.R)^(1/κ.a)/2)]
  have hT₀ := U.pos_of_ge hT
  have hθ₀ : 0 < θ := lt_min (by norm_num) (by positivity)
  have hr₀ : 0 < r := by
    by_contra! h
    exact (hT₀.trans_le hTr).not_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity) h)
  have hle : T ≤ r := hTr.trans (mul_le_of_le_one_left hr₀.le hθ₁)
  have h := U.b_lower hT hle
  have hB := U.b_pos T
  have hp : κ.R/β ≤ (r/T)^κ.a := by
    have h₁ : ((β/κ.R)^(1/κ.a))⁻¹ ≤ r/T := by
      rw [inv_le_comm₀ (by positivity) (by positivity),inv_div,div_le_iff₀ hr₀]
      exact hTr.trans (mul_le_mul_of_nonneg_right hθ₂ hr₀.le)
    have h₂ := Real.rpow_le_rpow (by positivity) h₁ κ.a_pos.le
    rwa [Real.inv_rpow (by positivity),← Real.rpow_mul hq.le,one_div_mul_cancel κ.a_pos.ne',
      Real.rpow_one,inv_div] at h₂
  have h₃ := (mul_le_mul_of_nonneg_right hp hB.le).trans h
  have h₄ := mul_le_mul_of_nonneg_left h₃ (div_pos hβ hR).le
  have e₁ : β/κ.R*(κ.R/β*U.b T) = U.b T := by field_simp
  have e₂ : β/κ.R*(κ.R*U.b r) = β*U.b r := by field_simp
  linarith

theorem error_log (κ : Const) {D u : ℕ → ℝ} {C : ℝ} (k : ℕ)
    (hD : ∀ K, 0 ≤ D K) (hu : ∀ K, 0 ≤ u K) (hu' : LogBound u)
    (hD' : LogBound fun K => Real.log (2+D K)) :
    LogBound fun K => exitError κ (D K) C (u K) k := by
  have ht := κ.t₀_ge
  have ha := κ.a_pos
  have h₀ := Real.log_nonneg (show 1 ≤ 2+κ.t₀ by linarith)
  have h := ((hu'.add (Lines.LogBound.const (Real.log (2+κ.t₀)))).add hD').add
    (Lines.LogBound.const ((k:ℝ)/κ.a))
  have hp := h.pow (fun K => by
    have := hu K
    have := Real.log_nonneg (show 1 ≤ 2+D K by linarith [hD K])
    positivity) k
  exact ((Lines.LogBound.const C).mul hp (fun K => by
    have := hu K
    have := Real.log_nonneg (show 1 ≤ 2+D K by linarith [hD K])
    positivity)).mul (Lines.LogBound.const κ.R) fun _ => κ.R_pos.le

/-- All numbers of the panel step. A₀ is the exponent in the probability of a return, D the
size of the boxes and D' that of the tube, u the parameter of the old estimates, and L the
cost of the pieces of a step, which depends on u. -/
theorem numbers (κ : Const) {D C A₀ : ℝ} {L D' u : ℕ → ℝ} {k : ℕ} (hD : 0 < D)
    (hC : 1 ≤ C) (hL : ∀ K, 0 < L K) (hL' : LogBound L)
    (hA₀ : 0 ≤ A₀) (hD₀ : ∀ K, 0 < D' K) (hu : ∀ K, 1 ≤ u K)
    (hu' : LogBound u) (hD' : LogBound fun K => Real.log (2+D' K)) :
    ∃ A H₁ H₂ u₁ u₂ R₁ R₂ : ℕ → ℝ, LogBound A ∧ LogBound R₁ ∧ LogBound R₂ ∧
      LogBound u₁ ∧ LogBound u₂ ∧ LogBound H₁ ∧ LogBound H₂ ∧ ∀ K,
        1 ≤ H₁ K ∧ u K+A₀*H₁ K^2 ≤ u₁ K ∧ u K+A₀*H₂ K^2 ≤ u₂ K ∧ 1 ≤ u₁ K ∧ 1 ≤ u₂ K ∧
        exitError κ (D' K) C (u K) k+3 ≤ A K ∧ exitError κ D C (u₁ K) k+3 ≤ R₁ K ∧
        exitError κ D C (u₂ K) k+3 ≤ R₂ K ∧ 20*R₁ K ≤ R₂ K ∧ 2*A K+L K ≤ H₁ K ∧
        H₁ K ≤ H₂ K ∧ 10*R₁ K+L K ≤ H₂ K ∧ L K+4*A K ≤ R₁ K ∧ 0 ≤ A K ∧ 1 ≤ R₁ K := by
  have hc := Lines.LogBound.const
  have pos {D u : ℝ} (h₁ : 0 < D) (h₂ : 1 ≤ u) : 0 < exitError κ D C u k :=
    exit_error_pos _ h₁ h₂ hC
  have hDl : LogBound fun _ => Real.log (2+D) := hc _
  -- the old error
  let A : ℕ → ℝ := fun K => exitError κ (D' K) C (u K) k+3
  have hA : LogBound A := (error_log κ k (fun K => (hD₀ K).le)
    (fun K => zero_le_one.trans (hu K)) hu' hD').add (hc 3)
  have A₁ K : 3 ≤ A K := by have := pos (hD₀ K) (hu K); change 3 ≤ _+3; linarith
  -- level one
  let H₁ : ℕ → ℝ := fun K => 2*A K+L K
  have hH₁ : LogBound H₁ := ((hc 2).mul hA (fun K => by linarith [A₁ K,hL K])).add hL'
  have H₁₀ K : 1 ≤ H₁ K := by change 1 ≤ 2*A K+L K; linarith [A₁ K,hL K]
  let u₁ : ℕ → ℝ := fun K => u K+A₀*H₁ K^2
  have hu₁ : LogBound u₁ := hu'.add ((hc A₀).mul
    (hH₁.pow (fun K => by linarith [H₁₀ K]) 2) (fun K => by positivity))
  have U₁ K : 1 ≤ u₁ K := le_add_of_le_of_nonneg (hu K) (by positivity)
  let R₁ : ℕ → ℝ := fun K => exitError κ D C (u₁ K) k+3+(L K+4*A K)
  have hR₁ : LogBound R₁ := ((error_log κ k (fun _ => hD.le)
    (fun K => zero_le_one.trans (U₁ K)) hu₁ hDl).add (hc 3)).add
      (hL'.add ((hc 4).mul hA (fun K => by linarith [A₁ K,hL K])))
  have E₁ K := pos hD (U₁ K)
  have R₁₀ K : 1 ≤ R₁ K := by
    change 1 ≤ exitError κ D C (u₁ K) k+3+(L K+4*A K); linarith [E₁ K,A₁ K,hL K]
  -- level two
  let H₂ : ℕ → ℝ := fun K => H₁ K+(10*R₁ K+L K)
  have hH₂ : LogBound H₂ := hH₁.add (((hc 10).mul hR₁ (fun K => by linarith [R₁₀ K])).add hL')
  have H₂₀ K : 0 ≤ H₂ K := by
    change 0 ≤ H₁ K+(10*R₁ K+L K); linarith [H₁₀ K,R₁₀ K,hL K]
  let u₂ : ℕ → ℝ := fun K => u K+A₀*H₂ K^2
  have hu₂ : LogBound u₂ := hu'.add ((hc A₀).mul (hH₂.pow H₂₀ 2) (fun K => by positivity))
  have U₂ K : 1 ≤ u₂ K := le_add_of_le_of_nonneg (hu K) (by positivity)
  let R₂ : ℕ → ℝ := fun K => exitError κ D C (u₂ K) k+3+20*R₁ K
  have hR₂ : LogBound R₂ := ((error_log κ k (fun _ => hD.le)
    (fun K => zero_le_one.trans (U₂ K)) hu₂ hDl).add (hc 3)).add
      ((hc 20).mul hR₁ (fun K => by linarith [R₁₀ K]))
  refine ⟨A,H₁,H₂,u₁,u₂,R₁,R₂,hA,hR₁,hR₂,hu₁,hu₂,hH₁,hH₂,fun K => ⟨H₁₀ K,le_rfl,le_rfl,U₁ K,
    U₂ K,le_rfl,?_,?_,?_,le_rfl,?_,?_,?_,by linarith [A₁ K,hL K],R₁₀ K⟩⟩
  · change _ ≤ exitError κ D C (u₁ K) k+3+(L K+4*A K); linarith [A₁ K,hL K]
  · change _ ≤ exitError κ D C (u₂ K) k+3+20*R₁ K; linarith [R₁₀ K]
  · change _ ≤ exitError κ D C (u₂ K) k+3+20*R₁ K; linarith [pos hD (U₂ K)]
  · change _ ≤ H₁ K+(10*R₁ K+L K); linarith [R₁₀ K,hL K]
  · change _ ≤ H₁ K+(10*R₁ K+L K); linarith [H₁₀ K]
  · change _ ≤ exitError κ D C (u₁ K) k+3+(L K+4*A K); linarith [E₁ K]

/-- The constants of the parts between used launches, with θ below a given bound: with s₀ the whole
saving in units `U.b r`, all three conditions of old_dear hold for large K and then for all large r. -/
theorem constants_below (κ : Const) {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1) {M δ F : ℝ} (hM : 0 ≤ M)
    (hδ : 0 < δ) (hF : 0 < F) {θ₀ : ℝ} (hθ₀ : 0 < θ₀) :
    ∃ β θ : ℝ, 0 < β ∧ 0 < θ ∧ θ ≤ θ₀ ∧ ∀ (m : ℕ) (C : ℝ),
      ∀ᶠ K : ℕ in atTop, 0 < K ∧ ∀ (U : Units κ) (r : ℝ), κ.t₀ ≤ U.α*(d*r/K) → ∀ R₁ : ℝ, 1 ≤ R₁ →
        R₁ ≤ C*(1+Real.log (2*K))^m → ∀ s₀ : ℝ, 4*R₁*U.b (d*r/K)*K = s₀*U.b r →
          M+1+s₀/K ≤ s₀*θ ∧ M+1+s₀/K ≤ δ/(2*F*β) ∧
          ∀ j : ℝ, 0 ≤ j → j < θ*K → U.b ((j+1)*(d*r/K)) ≤ β*U.b r := by
  have hβ : 0 < δ/(2*F*(M+2)) := by positivity
  obtain ⟨θ₁,hθ₁,-,hsc₁⟩ := short_scale κ hβ
  obtain ⟨θ,hθ,hle,hle₁⟩ : ∃ θ : ℝ, 0 < θ ∧ θ ≤ θ₀ ∧ θ ≤ θ₁ :=
    ⟨min θ₀ θ₁,lt_min hθ₀ hθ₁,min_le_left _ _,min_le_right _ _⟩
  refine ⟨_,θ,hβ,hθ,hle,fun m C => ?_⟩
  have hsq : ∀ᶠ K : ℕ in atTop, ((M+2)/θ)^2/d ≤ (K:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  have hin : ∀ᶠ K : ℕ in atTop, 1/θ ≤ (K:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [panel_small κ hd hd' m C (show (0:ℝ) < 1/4 by norm_num),hsq,hin]
    with K hK hK₁ hK₂
  refine ⟨hK.1,fun U r hr R₁ hR₁ hRC s₀ hs₀ => ?_⟩
  have hk : (0:ℝ) < K := Nat.cast_pos.mpr hK.1
  have hs := U.pos_of_ge hr
  have hBs := U.b_pos (d*r/K)
  have hdr : 0 < d*r := by
    have := mul_pos hs hk
    rwa [div_mul_cancel₀ _ hk.ne'] at this
  have hr₀ : 0 < r := (mul_pos_iff_of_pos_left hd).1 hdr
  have hBr := U.b_pos r
  have h₁ : s₀/K ≤ 1 := by
    have h₂ := (mul_le_mul_of_nonneg_right hRC hBs.le).trans (hK.2 U r hr)
    rw [div_le_one hk]
    refine le_of_mul_le_mul_right ?_ hBr
    rw [← hs₀]
    have h₃ := mul_le_mul_of_nonneg_right h₂ hk.le
    linarith
  have h₂ : M+2 ≤ s₀*θ := by
    have h₃ := saving_large U hd hd' hK.1 hr
    have h₄ : (M+2)/θ ≤ Real.sqrt (d*K) := by
      refine Real.le_sqrt_of_sq_le ?_
      rwa [div_le_iff₀ hd,mul_comm] at hK₁
    have h₅ : (M+2)/θ*U.b r ≤ s₀*U.b r := by
      rw [← hs₀]
      have h₆ := mul_le_mul_of_nonneg_right h₄ hBr.le
      have h₇ : 1*(K*U.b (d*r/K)) ≤ 4*R₁*(K*U.b (d*r/K)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    exact (div_le_iff₀ hθ).mp (le_of_mul_le_mul_right h₅ hBr)
  refine ⟨by linarith,?_,fun j hj hjK => ?_⟩
  · have : δ/(2*F*(δ/(2*F*(M+2)))) = M+2 := by field_simp
    rw [this]
    linarith
  · refine hsc₁ U r _ ?_ (le_trans (b := 2*θ*r) ?_ (by gcongr))
    · exact hr.trans (mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_left hs.le (by linarith)) U.α_pos.le)
    · have h₃ : 1 ≤ θ*K := by rwa [div_le_iff₀ hθ,mul_comm] at hK₂
      calc (j+1)*(d*r/K) ≤ 2*(θ*K)*(d*r/K) := by gcongr; linarith
        _ = 2*θ*(d*r) := by field_simp
        _ ≤ 2*θ*r := by gcongr; exact mul_le_of_le_one_left hr₀.le hd'

/-- A power of log(2K) times `U.b s` is a small part of `U.b r`. -/
theorem bound_small {f : ℕ → ℝ} (h : LogBound f) {d : ℝ} (hd : 0 < d)
    (hd' : d ≤ 1) {e : ℝ} (he : 0 < e) :
    ∀ᶠ K : ℕ in atTop, 0 < K ∧ ∀ (U : Units κ) (r : ℝ), κ.t₀ ≤ U.α*(d*r/K) →
      f K*U.b (d*r/K) ≤ e*U.b r := by
  obtain ⟨m,C,-,hf⟩ := h
  filter_upwards [panel_small κ hd hd' m C he] with K hK
  exact ⟨hK.1,fun U r hr => (mul_le_mul_of_nonneg_right (hf K hK.1)
    (U.b_pos _).le).trans (hK.2 U r hr)⟩

theorem exit_mono {D D' C u u' : ℝ} (k : ℕ) (hD : 0 ≤ D) (hD' : D ≤ D')
    (hu : 0 ≤ u) (hu' : u ≤ u') (hC : 0 ≤ C) :
    exitError κ D C u k ≤ exitError κ D' C u' k := by
  have ha := κ.a_pos
  have h₀ := Real.log_nonneg (show 1 ≤ 2+κ.t₀ by linarith [κ.t₀_ge])
  have h₁ := Real.log_nonneg (show 1 ≤ 2+D by linarith)
  have h₂ := Real.log_le_log (show 0 < 2+D by linarith) (show 2+D ≤ 2+D' by linarith)
  have h₃ : 0 ≤ (k:ℝ)/κ.a := by positivity
  unfold exitError
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hC) κ.R_pos.le
  exact pow_le_pow_left₀ (by linarith) (by linarith) k

/-- The enlarged box of an outside part of cost at most G `U.b r`, for all its lengths T. -/
theorem wider_le (U : Units κ) {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1)
    {K : ℕ} (hK : 0 < K) {r T D C u G : ℝ} (k : ℕ) (hr : κ.t₀ ≤ U.α*(d*r/K)) (hT : d*r/K ≤ T)
    (hG : 0 ≤ G) :
    wider κ D C u (G*U.b r/U.b T) k ≤ D+2*κ.C*(G*(K/d)+exitError κ D C u k+3) := by
  have hk : (0:ℝ) < K := Nat.cast_pos.mpr hK
  have hk₁ : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hs := U.pos_of_ge hr
  have hdr : 0 < d*r := by
    have := mul_pos hs hk
    rwa [div_mul_cancel₀ _ hk.ne'] at this
  have hr₀ : 0 < r := (mul_pos_iff_of_pos_left hd).1 hdr
  have hle : d*r/K ≤ r := (div_le_self hdr.le hk₁).trans (mul_le_of_le_one_left hr₀.le hd')
  have hB := U.b_pos (d*r/K)
  have hF := κ.C_pos.le
  have hBT := U.b_pos T
  have hBr := U.b_pos r
  have hm : U.b (d*r/K) ≤ U.b T := U.b_mono hT
  have h := (U.b_ratios hr hle).2
  rw [show r/(d*r/K) = K/d by field_simp] at h
  have h₁ : 1 ≤ (K:ℝ)/d := by rw [le_div_iff₀ hd]; linarith
  have h₂ : Real.sqrt (K/d) ≤ K/d := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have h₃ : U.b r/U.b T ≤ K/d :=
    ((div_le_div_of_nonneg_left hBr.le hB hm).trans h).trans h₂
  have h₄ : |G*U.b r/U.b T| ≤ G*(K/d) := by
    rw [abs_of_nonneg (by positivity),mul_div_assoc]
    exact mul_le_mul_of_nonneg_left h₃ hG
  unfold wider
  have := mul_le_mul_of_nonneg_left h₄ (show 0 ≤ 2*κ.C by linarith)
  linarith

/-- The outside parts: for a cost of at most G `U.b r` the length is at most τ r and the range
at most ρ W_r. The constants β and λ come before K, and K before r. -/
theorem fit (κ : Const) {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1) {G ρ τ F κ₀ : ℝ} (hG : 0 ≤ G)
    (hρ : 0 < ρ) (hτ : 0 < τ) (hF : 0 < F) (hκ₀ : 0 < κ₀) :
    ∃ β lam : ℝ, 0 < β ∧ 0 < lam ∧ lam ≤ κ₀ ∧ 2*F*(G*β+2*(lam*(G+2*lam))) ≤ ρ ∧
      ∀ᶠ K : ℕ in atTop, 0 < K ∧ ∀ (U : Units κ) (r : ℝ), κ.t₀ ≤ U.α*(d*r/K) →
        ∀ R₁ : ℝ, 1 ≤ R₁ → ∀ j : ℝ, 0 ≤ j →
        3*R₁*U.b (d*r/K)*j ≤ (G+1)*U.b r →
          (j+1)*(d*r/K) ≤ τ*r ∧ U.b ((j+1)*(d*r/K)) ≤ β*U.b r := by
  have hβ : 0 < ρ/(4*F*(G+1)) := by positivity
  obtain ⟨θ,hθ,-,hsc⟩ := short_scale κ hβ
  have hκ : 0 < min κ₀ (min 1 (ρ/(8*F*(G+2)))) := by positivity
  refine ⟨_,_,hβ,hκ,min_le_left _ _,?_,?_⟩
  · set lam := min κ₀ (min 1 (ρ/(8*F*(G+2))))
    have h₁ : lam ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
    have h₂ : lam ≤ ρ/(8*F*(G+2)) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h₂
    have h₃ : 2*F*(G*(ρ/(4*F*(G+1)))) ≤ ρ/2 := by
      rw [show 2*F*(G*(ρ/(4*F*(G+1)))) = ρ/2*(G/(G+1)) by field_simp; ring]
      exact mul_le_of_le_one_right (by linarith) ((div_le_one (by linarith)).mpr (by linarith))
    have h₄ : lam*(G+2*lam) ≤ lam*(G+2) := mul_le_mul_of_nonneg_left (by linarith) hκ.le
    have h₅ := mul_le_mul_of_nonneg_left h₄ (show 0 ≤ 4*F by linarith)
    linarith
  · have hc : 0 < min (τ/d) (2*θ/d) := by positivity
    set c := min (τ/d) (2*θ/d)
    have hsq : ∀ᶠ K : ℕ in atTop, ((G+1)/c)^2/d ≤ (K:ℝ) :=
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
    have hin : ∀ᶠ K : ℕ in atTop, 2/c ≤ (K:ℝ) :=
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
    filter_upwards [hsq,hin,eventually_gt_atTop 0] with K hK₁ hK₂ hK
    refine ⟨hK,fun U r hr R₁ hR₁ j hj h => ?_⟩
    have hk : (0:ℝ) < K := Nat.cast_pos.mpr hK
    have hs := U.pos_of_ge hr
    have hB := U.b_pos (d*r/K)
    have hdr : 0 < d*r := by
      have := mul_pos hs hk
      rwa [div_mul_cancel₀ _ hk.ne'] at this
    have hr₀ : 0 < r := (mul_pos_iff_of_pos_left hd).1 hdr
    have hBr := U.b_pos r
    have hq : (G+1)/c ≤ Real.sqrt (d*K) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [div_le_iff₀ hd] at hK₁
      linarith
    have hj' : 3*j ≤ c*K := by
      have h₁ := saving_large U hd hd' hK hr
      have h₂ : 3*j*((G+1)/c*U.b r) ≤ K*((G+1)*U.b r) := by
        calc 3*j*((G+1)/c*U.b r) ≤ 3*j*(K*U.b (d*r/K)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by linarith)
              exact (mul_le_mul_of_nonneg_right hq hBr.le).trans h₁
          _ = K*(3*1*U.b (d*r/K)*j) := by ring
          _ ≤ K*(3*R₁*U.b (d*r/K)*j) := by gcongr
          _ ≤ _ := mul_le_mul_of_nonneg_left h hk.le
      have h₃ : 3*j*((G+1)/c*U.b r) = 3*j/c*((G+1)*U.b r) := by ring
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
    exact ⟨key (min_le_left _ _),hsc U r _ (hr.trans (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left hs.le (by linarith)) U.α_pos.le))
      (key (min_le_right _ _))⟩

end TetrominoDeposition.Mix.Strip
