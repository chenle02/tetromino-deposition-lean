/-
Le Chen. The connection to a prescribed site after the cut, uniformly in the fraction. Book,
Chapter 14, proof of L:power-prescribed, Steps 1 to 3. The schedule is the one of
`Cell.LinkComplete`; all constants come before the diagram.
-/
module

public import TetrominoDeposition.Mix.RunLink
public import TetrominoDeposition.Mix.SpeedSize
public import TetrominoDeposition.Mix.ScoreUniform
public import TetrominoDeposition.Cell.LinkComplete

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Mix

open Ages Cell Cell.Chord Graphical

universe v

variable {S : Type v} [MeasurableSpace S] {X : Diagram S}
  {V B D M b γ θ ξ h c q C T : ℝ} {t : Time}

lemma run_iteration (hf : RunTail X V (θ*h) B D) (hD : 0 ≤ D) (hV : 1 < V) (hg : 0 < γ)
    (hv : X.speed 0 ≤ γ*(V-1)) (hθ : 0 < θ) (hθ' : θ ≤ 1/13) (hh : 0 < h) (hξ : 0 ≤ ξ)
    (hθb : 4*θ ≤ b) (ht : (t:ℝ) ≤ B) (j : ℕ) (hF : RunFloor X (linkTime θ t j) M D)
    (hb : b+j*ξ+γ ≤ 1) (h₀ : 1 ≤ (linkTime θ t j:ℝ)) (he : 2*(θ*h) ≤ γ*linkTime θ t j)
    (hterm : (linkTime θ t j:ℝ)*X.speed 0 + M ≤ C)
    (hs : ∀ i < j, let l : ℝ := linkTime θ t i
                   2*h ≤ l ∧ 1 ≤ θ*l ∧
                   ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ 12*θ*l*r ≤ h ∧
                     12*θ*h/r ≤ ξ*((1-θ)*l))
    (x y : ℤ) (hx : |(x:ℝ)-y| ≤ b*t) :
    X.law.real (runFailure X V t x y (j*h+C)) ≤ (4*j+4)*D := by
  let L : ℕ → ℝ := fun i => linkTime θ t i
  have run : ∀ i ≤ j, ∀ z : ℤ, |(x:ℝ)-z| ≤ (b+i*ξ)*(L i) →
      X.law.real (runFailure X V (L i) x z (((j:ℝ)-i)*h+C)) ≤ (4*((j:ℝ)-i)+4)*D := by
    intro i hi
    induction hi using Nat.decreasingInduction with
    | self =>
      intro z hz
      rw [sub_self,mul_zero,zero_mul,zero_add,zero_add]
      refine run_terminal hf hF hD (by linarith) hv h₀
        ((link_time_bound hθ hθ' t j).trans ht) he
        (hz.trans (mul_le_mul_of_nonneg_right (by linarith) (linkTime θ t j).2)) ?_
      have := best_zero (sticky_speed X).1 (by linarith : 0 < V) (linkTime θ t j) ((x:ℝ)-z)
      linarith only [this,hterm]
    | of_succ i hi ih =>
      intro z hz
      obtain ⟨hh',h₁,r,hr,hr',hk,h₃⟩ := hs i hi
      have hi' : (i:ℝ)+1 ≤ j := by exact_mod_cast hi
      have h₄ := mul_le_mul_of_nonneg_right (by linarith : (i:ℝ) ≤ j) hξ
      have h₅ : 0 ≤ (i:ℝ)*ξ := by positivity
      have hu : L (i+1) = (1-θ)*L i := link_time_step hθ' t i
      have hv' : 0 ≤ (4*((j:ℝ)-↑(i+1 : ℕ))+4)*D := by
        push_cast
        exact mul_nonneg (by linarith) hD
      rw [show ((j:ℝ)-i)*h+C = h+(((j:ℝ)-↑(i+1 : ℕ))*h+C) by push_cast; ring,
        show (4*((j:ℝ)-i)+4)*D = 4*D+(4*((j:ℝ)-↑(i+1 : ℕ))+4)*D by push_cast; ring]
      refine run_extend hf hD hV hg hv (by linarith) (by linarith) hh hh' hθ hθ'
        hr hr' hk h₁ ((link_time_bound hθ hθ' t i).trans ht) h₃ hv' x z hz ?_
      rw [show b+(i:ℝ)*ξ+ξ = b+↑(i+1 : ℕ)*ξ by push_cast; ring,← hu]
      exact ih
  simpa [L] using run 0 (Nat.zero_le j) y (by simpa [L] using hx)

lemma run_total {j : ℕ} (ht : 1 ≤ T) (hj : (j:ℝ) ≤ 2*tp T 5)
    (hq : 8 ≤ q) (he : 12*tp T 5 ≤ tp T 1000) :
    (4*(j:ℝ)+4)*T^(-20*q) ≤ T^(-10*q) := by
  have hm : 4*(j:ℝ)+4 ≤ T^(10*q) :=
    calc
      _ ≤ 12*tp T 5 := by linarith only [hj,one_le_tp ht (by norm_num : (0:ℝ) ≤ 5)]
      _ ≤ tp T 1000 := he
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le ht (by linarith)
  refine (mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ T^(-20*q))).trans_eq ?_
  rw [← Real.rpow_add (zero_lt_one.trans_le ht)]
  congr 1
  ring

/-- The score tests, with the first time chosen before the diagram. -/
lemma run_tail (hV : 1 < V) (hq : 8 ≤ q) :
    ∀ᶠ T : ℝ in atTop, ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S),
      RunTail X V (tp T (-4)*tp T 411) (tp T 801) (T^(-20*q)) := by
  have hq' : 0 < 10000*q := by linarith
  obtain ⟨C,hC,hf⟩ := power_tail.{v} (V+1) (by linarith) (1/1000) (10000*q) (by norm_num) hq'
  filter_upwards [eventually_ge_atTop (1:ℝ),tp_grows (by norm_num : (0:ℝ) < 2) C] with T ht hu
  intro S _ X s hs hs' w hw y
  have hx := mul_pos (tp_pos ht (-4)) (tp_pos ht 411)
  have hs0 := zero_le_one.trans hs
  have hb := test_scale (d:=⟨s,hs0⟩) ht hu hs'
  refine (hf S X s w y hs hw _ hx).trans ((Real.rpow_le_rpow (div_nonneg
    (mul_nonneg (zero_le_one.trans hC) (Real.rpow_nonneg hs0 _)) hx.le) hb hq'.le).trans_eq ?_)
  unfold tp
  rw [← Real.rpow_mul (zero_le_one.trans ht)]
  congr 1
  ring

/-- All rewards over a short duration are small, by the last clause of `UniformScoreBounds`. -/
lemma run_floor (hq : 8 ≤ q) :
    ∀ᶠ T : ℝ in atTop, ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (l : ℝ),
      0 ≤ l → l ≤ tp T 420 → RunFloor X l (tp T 425) (T^(-20*q)) := by
  obtain ⟨c,C,hc,hC,hf⟩ := uniformScoreBounds.{v} 1 one_pos
  filter_upwards [eventually_ge_atTop (1:ℝ),log_below_tp,
    tp_absorb (by norm_num : (420:ℝ) < 425) (2*C),
    tp_shrink (by norm_num : (1:ℝ) < 425) (40*q) hc,
    tp_shrink (by norm_num : (0:ℝ) < 425) (2*C) hc] with T ht hlog h₁ h₂ h₃
  intro S _ X l hl hl' x y
  have hT : 0 < T := by linarith
  have h1 := one_le_tp ht (by norm_num : (0:ℝ) ≤ 420)
  have hz : C*(1+l) ≤ tp T 425 :=
    (mul_le_mul_of_nonneg_left (by linarith : 1+l ≤ 2*tp T 420) hC.le).trans
      (by linarith only [h₁])
  have hk : X.KernelInput := kernelSupply.{v} X.α Speed.lineInput.{v} S X rfl
  have hs := Diagram.slab_test_law hk le_rfl hl 0 (x-y) y (fun q => tp T 425 < |q|)
  rw [sub_add_cancel] at hs
  rw [hs]
  have hsub : {ω | ∃ b, X.HasScore 0 l 0 (x-y) 0 ω b ∧ tp T 425 < |b|} ⊆
      {ω | ∃ (x : ℤ) (q : ℝ), X.HasScore 0 l 0 x 0 ω q ∧
        (tp T 425 < |(x:ℝ)| ∨ tp T 425 < |q|)} :=
    fun ω ⟨b,hb,hb'⟩ => ⟨_,b,hb,.inr hb'⟩
  refine (measureReal_mono hsub).trans (((hf S X).2 l hl _ hz).trans ?_)
  rw [Real.rpow_def_of_pos hT]
  have hC' : C ≤ Real.exp C := by linarith [Real.add_one_le_exp C]
  refine (mul_le_mul_of_nonneg_right hC' (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  rw [tp_zero] at h₃
  have h₄ := mul_le_mul_of_nonneg_left hlog (by linarith : 0 ≤ 20*q)
  linarith only [h₂,h₃,h₄]

/-- **UniformRun.** -/
theorem uniformRun : UniformRun.{v} := by
  intro r V q hr hr' hV hq
  let γ := (1-r)/2
  let K := γ*(V-1)
  have hg : 0 < γ := by unfold γ; linarith
  have hu := tp_small (by norm_num : (-4:ℝ) < 0) 1 (by norm_num : (0:ℝ) < 1/13)
  have hev : ∀ᶠ T : ℝ in atTop, 1 ≤ T ∧ ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S),
      X.speed 0 ≤ K → ∀ s : ℝ, tp T 420 ≤ s → s ≤ tp T 801 →
        ∀ x y : ℤ, |(x:ℝ)-y| ≤ r*s →
          X.law.real (runFailure X V s x y (tp T 430)) ≤ T^(-10*q) := by
    filter_upwards [eventually_ge_atTop (1:ℝ),log_below_tp,hu,
      tp_small (by norm_num : (-4:ℝ) < 0) 4 hr,
      tp_small (by norm_num : (-1:ℝ) < 0) 48 hg,
      tp_absorb (by norm_num : (411:ℝ) < 420) 2,
      tp_absorb (by norm_num : (409:ℝ) < 411) 12,
      tp_grows (by norm_num : (0:ℝ) < 420) 2,
      tp_shrink (by norm_num : (407:ℝ) < 420) 4 hg,
      tp_absorb (by norm_num : (416:ℝ) < 430) 4,
      tp_absorb (by norm_num : (420:ℝ) < 430) (4*K),
      tp_absorb (by norm_num : (425:ℝ) < 430) 4,
      tp_absorb (by norm_num : (5:ℝ) < 1000) 12,
      run_tail.{v} hV hq,run_floor.{v} hq] with T ht hlog hθ hθb hg' hh hk h₁ h₂ h₃ h₄ h₄' h₅ hf hF
    refine ⟨ht,fun S _ X hv s hl hs x y hx => ?_⟩
    rw [one_mul] at hθ
    have hs0 : 0 ≤ s := (tp_pos ht 420).le.trans hl
    let t : Time := ⟨s,hs0⟩
    obtain ⟨j,hj,hlow,hup,hpre⟩ := link_stop (t:=t) ht hlog hθ hl hs
    have h45 : tp T 420*tp T 5 = tp T 425 := by rw [tp_mul ht]; norm_num
    have hcost := link_loss (C:=K+tp T 5) ht hj h₃ (by linarith only [h45,h₄,h₄'])
    have h₀ : 0 ≤ X.speed 0 := (abs_nonneg _).trans ((sticky_speed X).2.2.1 0).2
    have hξ : 0 ≤ 24*tp T (-6) := mul_nonneg (by norm_num) (tp_pos ht _).le
    have hD : 0 ≤ T^(-20*q) := Real.rpow_nonneg (by linarith) _
    refine le_trans (measureReal_mono (missed_mono X.N X.B (X.physical s) x y
      (raw_mono X s (sub_le_sub_left hcost (bestValue X.speed V s ((x:ℝ)-y)))))) ?_
    refine le_trans ?_ (run_total ht hj hq h₅)
    refine run_iteration (t:=t) (M:=tp T 425) (b:=r) (hf S X) hD hV hg hv (tp_pos ht _) hθ
      (tp_pos ht _) hξ hθb hs j (hF S X _ (linkTime _ t j).2 hup)
      (by linarith only [link_slack ht hj hg',show r+2*γ = 1 by unfold γ; ring])
      (by linarith only [h₁,hlow]) ?_ ?_ ?_ x y hx
    · rw [tp_mul ht]
      norm_num
      linarith only [h₂,mul_le_mul_of_nonneg_left hlow hg.le]
    · have h₆ := mul_le_mul hup hv h₀ (tp_pos ht 420).le
      linarith only [h₆,h45]
    intro i hi
    exact link_radius ht (hpre i hi) hθ hk hh
  obtain ⟨T₁,hT⟩ := eventually_atTop.mp hev
  refine ⟨max 1 T₁,le_max_left _ _,fun S _ X hv T hT' s hl hs x y hx => ?_⟩
  obtain ⟨-,h⟩ := hT T ((le_max_right _ _).trans hT')
  have e₁ : T^(42/100:ℝ) = tp T 420 := by unfold tp; norm_num
  have e₂ : T^(801/1000:ℝ) = tp T 801 := rfl
  have e₃ : T^(43/100:ℝ) = tp T 430 := by unfold tp; norm_num
  rw [e₁] at hl
  rw [e₂] at hs
  have he := unjoined_missed X s x y (bestValue X.speed V s ((x:ℝ)-y) - T^(43/100:ℝ))
  refine ⟨(missed_meas X.clocks _ _ _ _).congr he.symm,?_⟩
  rw [measureReal_congr he,e₃]
  exact h S X hv s hl hs x y hx

end TetrominoDeposition.Mix
