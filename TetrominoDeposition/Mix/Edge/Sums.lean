/-
Le Chen. The edge, module 20: the 80th moments of X_r and Y_r are o(M_r^80)
with a first sticky age before the fraction, and K(T) falls to an absolute constant by halving.
-/
module

public import TetrominoDeposition.Mix.Edge.Tails

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

namespace TetrominoDeposition.Mix.Edge

open Graphical Cell Chord Cell.Edge

section Prob

variable {α : unitInterval} {P : Measure Film} [IsProbabilityMeasure P] {ε K T : ℝ} {t : Time}

/-- The tail of a piece from the tail of X_t: P{l ≤ W_i / M} ≤ (8m + 1) P{l M_t ≤ X_t}. -/
theorem piece_tail (E : Triple α P ε K T) (ht1 : 1 ≤ (α:ℝ) * t) {m n : ℕ}
    (hn4 : (n:ℝ) ≤ 4 * m * (α * t)) {M l e : ℝ} (hM : 0 < M) (hl : 0 < l) (hMt : Mu α K t ≤ M)
    (hx : P.real {f | l * Mu α K t ≤ Xs P α t f} ≤ e / (8 * m + 1)) (i : ℕ) :
    P.real {f | l ≤ Wp t (v0 P) n i f / M} ≤ e := by
  have hc := E.clocks
  have e1 : {f | l ≤ Wp t (v0 P) n i f / M} = Wp t (v0 P) n i ⁻¹' Set.Ici (l * M) := by
    ext f; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ici, le_div_iff₀ hM]
  have e2 : P.real (Wp t (v0 P) n i ⁻¹' Set.Ici (l * M)) =
      P.real {f | l * M ≤ boxMax t (v0 P) n 0 f} := by
    rw [measureReal_def, measureReal_def,
      ← Measure.map_apply (Wp_meas t (v0 P) n i) measurableSet_Ici, Wp_map hc,
      Measure.map_apply (boxMax_meas t (v0 P) n 0) measurableSet_Ici]
    rfl
  have h3 := cover_le hc t (v0 P) n (rad α t) (l * M)
  have h4 : P.real {f | l * M ≤ boxMax t (v0 P) (rad α t) 0 f} ≤
      P.real {f | l * Mu α K t ≤ Xs P α t f} := by
    refine real_mono_ae ?_
    filter_upwards [film_ready hc] with f hf hfx
    have hfx' : l * M ≤ boxMax t (v0 P) (rad α t) 0 f := hfx
    show l * Mu α K t ≤ Xs P α t f
    rw [Xs_box hf]
    exact le_trans (mul_le_mul_of_nonneg_left hMt hl.le) hfx'
  have hnb : (nbox n (rad α t) : ℝ) ≤ 8 * m + 1 := by
    have h := nbox_le' (L := n) (a := rad α t) (R := 4 * m * (α * t)) ht1 (rad_gt α t) hn4
    have e : 2 * (4 * (m:ℝ) * ((α:ℝ) * t)) / (α * t) + 1 = 8 * m + 1 := by
      have : (α:ℝ) * t ≠ 0 := by linarith
      rw [show 2 * (4 * (m:ℝ) * ((α:ℝ) * t)) = 8 * m * (α * t) by ring,
        mul_div_cancel_right₀ _ this]
    rw [e] at h; exact h
  rw [e1, e2]
  calc P.real {f | l * M ≤ boxMax t (v0 P) n 0 f}
      ≤ nbox n (rad α t) * P.real {f | l * M ≤ boxMax t (v0 P) (rad α t) 0 f} := h3
    _ ≤ (8 * m + 1) * (e / (8 * m + 1)) := by
        gcongr
        exact h4.trans hx
    _ = e := by field_simp

/-- The X moment through the pieces. -/
theorem sum_split (E : Triple α P ε K T) (ht1 : 1 ≤ (α:ℝ) * t) (htT : (α:ℝ) * t ≤ T) {m n : ℕ}
    (hm1 : 1 ≤ m) {D : ℝ} (hD0 : 0 ≤ D) (hn : (rad α (cut t m) : ℝ) + m * D ≤ n)
    (hn4 : (n:ℝ) ≤ 4 * m * (α * t)) :
    ∫ f, Xs P α (cut t m) f ^ pe ∂P ≤ Mu α K (cut t m) ^ pe *
        ∫ f, (∑ i ∈ range m, Wp t (v0 P) n i f / Mu α K (cut t m)) ^ pe ∂P +
        ∫ f, (toMeasurable P (reachEvent t m n D)).indicator
          (fun f => Xs P α (cut t m) f ^ pe) f ∂P := by
  have hc := E.clocks
  have hpe : 1 ≤ pe := by norm_num [pe]
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm1
  obtain ⟨M, hMd⟩ : ∃ M, M = Mu α K (cut t m) := ⟨_, rfl⟩
  have hM : 0 < M := by
    rw [hMd]; exact E.scale_pos (by rw [age_cut]; exact mul_pos hm0 (by linarith))
  rw [← hMd]
  have hWs := fun i => (piece_size E ht1 htT hm1 hn4 i).1
  simp only [← hMd] at hWs
  have hWi : ∀ i, Integrable (fun f => Wp t (v0 P) n i f ^ pe) P := fun i => by
    refine ((hWs i).const_mul (M ^ pe)).congr (ae_of_all _ fun f => ?_)
    simp only
    rw [div_pow]; field_simp
  have hS := sum_pow_int (w := Wp t (v0 P) n) (fun i f => Wp_nonneg t (v0 P) n i f)
    (fun i => Wp_meas t (v0 P) n i) hWi hpe m
  have hXi := Xs_int E (cut t m)
  have hsum : ∫ f, (∑ i ∈ range m, Wp t (v0 P) n i f) ^ pe ∂P =
      M ^ pe * ∫ f, (∑ i ∈ range m, Wp t (v0 P) n i f / M) ^ pe ∂P := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun f => ?_)
    simp only
    rw [← Finset.sum_div, div_pow]; field_simp
  obtain ⟨B, hBd⟩ : ∃ B, B = toMeasurable P (reachEvent t m n D) := ⟨_, rfl⟩
  have hB : MeasurableSet B := by rw [hBd]; exact measurableSet_toMeasurable _ _
  have hBs : reachEvent t m n D ⊆ B := by rw [hBd]; exact subset_toMeasurable _ _
  rw [← hsum, ← hBd]
  have hI2 := hXi.indicator hB
  rw [← integral_add hS hI2]
  refine integral_mono_ae hXi (hS.add hI2) ?_
  filter_upwards [film_ready hc] with f hf
  show _ ≤ (∑ i ∈ range m, Wp t (v0 P) n i f) ^ pe +
    B.indicator (fun f => Xs P α (cut t m) f ^ pe) f
  have hs0 : 0 ≤ (∑ i ∈ range m, Wp t (v0 P) n i f) ^ pe :=
    pow_nonneg (sum_nonneg fun i _ => Wp_nonneg _ _ _ _ _) _
  by_cases hfB : f ∈ B
  · rw [Set.indicator_of_mem hfB]; linarith
  · rw [Set.indicator_of_notMem hfB, add_zero]
    refine pow_le_pow_left₀ (Xs_nonneg _ _ _ _) ?_ pe
    rw [Xs_box hf]
    exact box_pieces hf t (v0 P) hm1 hD0 hn fun h => hfB (hBs h)

end Prob

/-- ‖X_r‖ + ‖Y_r‖ = o(M_r), uniformly over the triples. -/
theorem sizes_small {η : ℝ} (hη : 0 < η) : ∃ r₀ : ℝ, 1 ≤ r₀ ∧
    ∀ (α : unitInterval) (P : Measure Film) [IsProbabilityMeasure P] (ε K T : ℝ),
      Triple α P ε K T → ∀ r : Time, r₀ ≤ (α:ℝ) * r → (α:ℝ) * r ≤ T →
      ∫ f, |Xs P α r f| ^ pe ∂P ≤ (η * Mu α K r) ^ pe ∧
        ∫ f, |Ys P r f| ^ pe ∂P ≤ (η * Mu α K r) ^ pe := by
  have hpe : 1 ≤ pe := by norm_num [pe]
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = η ^ pe := ⟨_, rfl⟩
  have hA0 : 0 < A := by rw [hA]; positivity
  -- the number of pieces
  obtain ⟨m, hmd⟩ : ∃ m : ℕ, m = ⌈18 / A⌉₊ + 1 := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := by omega
  have hm1r : (1:ℝ) ≤ m := by exact_mod_cast hm1
  have hm0 : (0:ℝ) < m := by linarith
  have hmA : 18 / A ≤ m := by
    rw [hmd]; push_cast; linarith [Nat.le_ceil (18 / A)]
  have hinv : 1 / (m:ℝ) ≤ A / 18 := by
    rw [div_le_iff₀ hm0]; rw [div_le_iff₀ hA0] at hmA; linarith
  have hm1' : 1 / (m:ℝ) ≤ 1 := by rw [div_le_one hm0]; exact hm1r
  have hX9 : (m:ℝ) * (9 * m / (m:ℝ) ^ 5) ≤ A / 2 := by
    have e : (m:ℝ) * (9 * m / (m:ℝ) ^ 5) = 9 * (1 / m) * (1 / m) ^ 2 := by field_simp
    have h2 : (1 / (m:ℝ)) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) hm1'
    rw [e]
    calc 9 * (1 / (m:ℝ)) * (1 / m) ^ 2 ≤ 9 * (A / 18) * 1 := by gcongr
      _ = A / 2 := by ring
  have hY1 : (m:ℝ) * (1 / (m:ℝ) ^ 5) ≤ A / 2 := by
    have e : (m:ℝ) * (1 / (m:ℝ) ^ 5) = (1 / m) * (1 / m) ^ 3 := by field_simp
    have h2 : (1 / (m:ℝ)) ^ 3 ≤ 1 := pow_le_one₀ (by positivity) hm1'
    rw [e]
    calc (1 / (m:ℝ)) * (1 / m) ^ 3 ≤ (A / 18) * 1 := by gcongr
      _ ≤ A / 2 := by linarith
  -- the inputs
  obtain ⟨lX, eX, hlX, heX, hpX⟩ := pieces_small.{0} m pe hpe (B := 9 * m / (m:ℝ) ^ 5)
    (by positivity) (ε := A / 4) (by positivity)
  obtain ⟨lY, eY, hlY, heY, hpY⟩ := pieces_small.{0} m pe hpe (B := 1 / (m:ℝ) ^ 5)
    (by positivity) (ε := A / 4) (by positivity)
  obtain ⟨tX, htX1, htX⟩ := x_tail hlX (δ := eX / (8 * m + 1)) (by positivity)
  obtain ⟨tY, htY1, htY⟩ := y_tail hlY heY
  obtain ⟨tB, htB1, htB⟩ := pieces_out hm1 (E₀ := A / 4) (by positivity)
  refine ⟨m * max (max tX tY) tB, one_le_mul_of_one_le_of_one_le hm1r
    (htB1.trans (le_max_right _ _)), fun α P _ ε K T E r hr hT => ?_⟩
  have hc := E.clocks
  -- the piece length t = r / m
  obtain ⟨t, htd⟩ : ∃ t : Time, t = r / (m : ℝ≥0) := ⟨_, rfl⟩
  have htc : (t:ℝ) = r / m := by rw [htd]; push_cast; rfl
  have hmt : cut t m = r := by
    apply NNReal.coe_injective
    rw [cut_coe, htc]; field_simp
  subst hmt
  rw [age_cut] at hr hT
  have ht0 : max (max tX tY) tB ≤ (α:ℝ) * t := le_of_mul_le_mul_left hr hm0
  have htXl : tX ≤ (α:ℝ) * t := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ht0
  have htYl : tY ≤ (α:ℝ) * t := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ht0
  have htBl : tB ≤ (α:ℝ) * t := le_trans (le_max_right _ _) ht0
  have ht1 : 1 ≤ (α:ℝ) * t := htX1.trans htXl
  have htm : (α:ℝ) * t ≤ m * (α * t) := le_mul_of_one_le_left (by linarith) hm1r
  have htT : (α:ℝ) * t ≤ T := htm.trans hT
  -- the scale
  obtain ⟨M, hMd⟩ : ∃ M, M = Mu α K (cut t m) := ⟨_, rfl⟩
  have hrS : 1 ≤ (α:ℝ) * ((cut t m : Time) : ℝ) := by rw [age_cut]; linarith
  have hM1 : 1 ≤ M := by rw [hMd]; exact E.scale_ge hrS
  have hM : 0 < M := by linarith
  have hMt : Mu α K t ≤ M := by rw [hMd]; exact Mu_mono E (by rw [age_cut]; exact htm)
  have hMp : (η * M) ^ pe = A * M ^ pe := by rw [mul_pow, hA]
  have hd := E.root_pos
  rw [← hMd]
  constructor
  · -- X
    obtain ⟨n, hnd⟩ : ∃ n : ℕ, n = ⌈(m:ℝ) * (α * t) + m * ((α:ℝ) * t + α * t)⌉₊ := ⟨_, rfl⟩
    have hD0 : 0 ≤ (α:ℝ) * t + α * t := by linarith
    have hn : (rad α (cut t m) : ℝ) + m * ((α:ℝ) * t + α * t) ≤ n := by
      rw [hnd]
      have h1 := rad_le α (cut t m)
      rw [age_cut] at h1
      have := Nat.le_ceil ((m:ℝ) * (α * t) + m * ((α:ℝ) * t + α * t))
      linarith
    have hn4 : (n:ℝ) ≤ 4 * m * (α * t) := by
      have h := Nat.ceil_lt_add_one
        (show 0 ≤ (m:ℝ) * (α * t) + m * ((α:ℝ) * t + α * t) by positivity)
      rw [← hnd] at h
      nlinarith
    have hsplit := sum_split E ht1 htT hm1 hD0 hn hn4
    have hbad := htB α P ε K T E t htBl n hn4
    rw [← hMd] at hsplit
    have hWs := fun i => piece_size E ht1 htT hm1 hn4 i
    simp only [← hMd] at hWs
    have htail : ∀ i < m, P.real {f | lX ≤ Wp t (v0 P) n i f / M} ≤ eX := fun i _ =>
      piece_tail E ht1 hn4 hM hlX hMt (htX α P ε K T E t htXl htT) i
    have hpieces := hpX P (fun i f => Wp t (v0 P) n i f / M)
      (fun i _ f => div_nonneg (Wp_nonneg t (v0 P) n i f) hM.le)
      (fun i _ => (Wp_meas t (v0 P) n i).div_const M) (fun i _ => (hWs i).1)
      (fun i _ => (hWs i).2) htail (fun j _ k _ => Wp_fac hc t (v0 P) n M pe j k)
    have eabs : ∫ f, |Xs P α (cut t m) f| ^ pe ∂P = ∫ f, Xs P α (cut t m) f ^ pe ∂P :=
      integral_congr_ae (ae_of_all _ fun f => by simp only [abs_of_nonneg (Xs_nonneg P α _ f)])
    rw [eabs, hMp]
    -- the event off the boxes, in physical units
    have hout : ∫ f, (toMeasurable P (reachEvent t m n ((α:ℝ) * t + α * t))).indicator
        (fun f => Xs P α (cut t m) f ^ pe) f ∂P ≤ A / 4 * M ^ pe := by
      have e : (fun f => (toMeasurable P (reachEvent t m n ((α:ℝ) * t + α * t))).indicator
          (fun f => (√(α:ℝ) * Xs P α (cut t m) f) ^ pe) f) = fun f => √(α:ℝ) ^ pe *
            (toMeasurable P (reachEvent t m n ((α:ℝ) * t + α * t))).indicator
              (fun f => Xs P α (cut t m) f ^ pe) f := by
        funext f
        by_cases hf : f ∈ toMeasurable P (reachEvent t m n ((α:ℝ) * t + α * t))
        · simp only [Set.indicator_of_mem hf, mul_pow]
        · simp only [Set.indicator_of_notMem hf, mul_zero]
      rw [e, integral_const_mul] at hbad
      have hone : 1 ≤ √(α:ℝ) ^ pe * M ^ pe := by
        rw [← mul_pow]
        refine one_le_pow₀ ?_
        have h := root_scale E hrS
        rw [← hMd, div_le_iff₀ hd] at h
        linarith
      have hdp : 0 < √(α:ℝ) ^ pe := by positivity
      refine le_of_mul_le_mul_left ?_ hdp
      calc _ ≤ A / 4 := hbad
        _ ≤ A / 4 * (√(α:ℝ) ^ pe * M ^ pe) := le_mul_of_one_le_right (by positivity) hone
        _ = _ := by ring
    have h1 : M ^ pe * ∫ f, (∑ i ∈ range m, Wp t (v0 P) n i f / M) ^ pe ∂P ≤
        M ^ pe * (A / 2 + A / 4) :=
      mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hM.le _)
    have e : M ^ pe * (A / 2 + A / 4) + A / 4 * M ^ pe = A * M ^ pe := by ring
    linarith
  · -- Y
    have htail : ∀ j < m, P.real {f | lY ≤ Vw t (v0 P) true m j f / M} ≤ eY := by
      intro j hj
      have e1 : {f | lY ≤ Vw t (v0 P) true m j f / M} =
          {f | lY * M ≤ Vw t (v0 P) true m j f} := by
        ext f; simp only [Set.mem_ofPred_eq, le_div_iff₀ hM]
      rw [e1]
      refine (Vw_tail hc t (v0 P) true hj (lY * M)).trans ?_
      refine le_trans (measureReal_mono (s₂ := {f | lY * Mu α K t ≤ Ys P t f})
        (fun f hf => show lY * Mu α K t ≤ Ys P t f from
          le_trans (mul_le_mul_of_nonneg_left hMt hlY.le) hf) (measure_ne_top _ _)) ?_
      exact htY α P ε K T E t htYl htT
    have hVi : ∀ j < m, Integrable (fun f => Vw t (v0 P) true m j f ^ pe) P := fun j hj =>
      Vw_int hc E.pos t true hj
    have hpieces := hpY P (fun j f => Vw t (v0 P) true m j f / M)
      (fun j _ f => div_nonneg (Vw_nonneg t (v0 P) true m j f) hM.le)
      (fun j _ => (Vw_meas t (v0 P) true m j).div_const M)
      (fun j hj => ((hVi j hj).div_const (M ^ pe)).congr
        (ae_of_all _ fun f => by simp only; rw [div_pow]))
      (fun j hj => by
        have h := winner_size E ht1 htT true hm1 hj
        rw [← hMd] at h; exact h)
      htail
      (fun j hj k hk => Vw_fac hc E.pos t true hj hM.le hk)
    have hle : ∫ f, Ys P (cut t m) f ^ pe ∂P ≤
        M ^ pe * ∫ f, (∑ j ∈ range m, Vw t (v0 P) true m j f / M) ^ pe ∂P :=
      Yr_winners_le hc E.pos t hm1 hM
    have eabs : ∫ f, |Ys P (cut t m) f| ^ pe ∂P = ∫ f, Ys P (cut t m) f ^ pe ∂P :=
      integral_congr_ae (ae_of_all _ fun f => by simp only [abs_of_nonneg (Ys_nonneg P _ f)])
    rw [eabs, hMp]
    have h1 : M ^ pe * ∫ f, (∑ j ∈ range m, Vw t (v0 P) true m j f / M) ^ pe ∂P ≤
        M ^ pe * (A / 2 + A / 4) :=
      mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hM.le _)
    have hAM : 0 ≤ A * M ^ pe := mul_nonneg hA0.le (pow_nonneg hM.le _)
    calc ∫ f, Ys P (cut t m) f ^ pe ∂P
        ≤ M ^ pe * ∫ f, (∑ j ∈ range m, Vw t (v0 P) true m j f / M) ^ pe ∂P := hle
      _ ≤ M ^ pe * (A / 2 + A / 4) := h1
      _ = 3 / 4 * (A * M ^ pe) := by ring
      _ ≤ A * M ^ pe := by linarith

/-! ### The descent on the size bound -/

section Descent

variable {α : unitInterval} {P : Measure Film} {ε K K' T : ℝ}

lemma Mu_le (hK : K ≤ K') (α : unitInterval) (t : Time) : Mu α K t ≤ Mu α K' t :=
  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hK
    (Real.rpow_nonneg (mul_nonneg α.2.1 t.2) _)) (Real.sqrt_nonneg _)

lemma Mu_nonneg (hK : 0 ≤ K) (α : unitInterval) (t : Time) : 0 ≤ Mu α K t :=
  div_nonneg (mul_nonneg hK (Real.rpow_nonneg (mul_nonneg α.2.1 t.2) _)) (Real.sqrt_nonneg _)

lemma prior_le (hK : 0 ≤ K) {t : Time} (h1 : 1 ≤ (α:ℝ) * t) : K / √(α:ℝ) ≤ Mu α K t :=
  div_le_div_of_nonneg_right (le_mul_of_one_le_right hK
    (Real.one_le_rpow h1 (by norm_num [Cell.Edge.ae]))) (Real.sqrt_nonneg _)

lemma Triple.mono (E : Triple α P ε K T) (hK : K ≤ K') : Triple α P ε K' T where
  clocks := E.clocks
  pos := E.pos
  defect := E.defect
  near := E.near
  horizon := E.horizon
  one_le := E.one_le.trans hK
  sizes := fun t h1 hT => by
    have h := pow_le_pow_left₀ (Mu_nonneg (zero_le_one.trans E.one_le) α t) (Mu_le hK α t) pe
    exact ⟨(E.sizes t h1 hT).1.trans h, (E.sizes t h1 hT).2.trans h⟩

end Descent

/-- Steps 1 and 2 for T:power-upper on the film: one constant bounds K(T) for every positive
fraction, every defect ε and every horizon T with ε T ≤ 1. -/
theorem sizes_film : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (α : unitInterval) (P : Measure Film) [IsProbabilityMeasure P] (ε T : ℝ),
      MarkedClocks α P frames flags → 0 < (α:ℝ) → 0 ≤ ε →
      (∀ u : ℝ, 0 ≤ u → v0 P + α * u - ε * √(α : ℝ) * max 1 (√(α : ℝ) * u) ≤
        velocity P frames (marks ∘ flags) u) → ε * T ≤ 1 → Triple α P ε C T := by
  obtain ⟨G, hG, hprior⟩ := size_prior
  obtain ⟨r₀, hr₀, hsmall⟩ := sizes_small (η := 1 / 2) (by norm_num)
  obtain ⟨C, hC⟩ : ∃ C, C = G r₀ := ⟨_, rfl⟩
  have hC1 : 1 ≤ C := by rw [hC]; exact hG r₀
  have hC0 : 0 ≤ C := by linarith
  refine ⟨C, hC1, fun α P _ ε T hc hα hε hnear hT => ?_⟩
  -- one halving
  have step : ∀ K, Triple α P ε K T → Triple α P ε (max C (K / 2)) T := fun K E => by
    have hm0 : 0 ≤ max C (K / 2) := hC0.trans (le_max_left _ _)
    refine ⟨hc, hα, hε, hnear, hT, hC1.trans (le_max_left _ _), fun t h1 htT => ?_⟩
    rcases le_total ((α:ℝ) * t) r₀ with h | h
    · have hp := hprior r₀ α P hc hα t h1 h
      rw [← hC] at hp
      have hle : (C / √(α:ℝ)) ^ pe ≤ Mu α (max C (K / 2)) t ^ pe :=
        pow_le_pow_left₀ (div_nonneg hC0 (Real.sqrt_nonneg _))
          ((prior_le hC0 h1).trans (Mu_le (le_max_left _ _) α t)) pe
      exact ⟨hp.1.trans hle, hp.2.trans hle⟩
    · have hs := hsmall α P ε K T E t h htT
      have e : 1 / 2 * Mu α K t = Mu α (K / 2) t := by unfold Mu; ring
      have hK0 : 0 ≤ K / 2 := by linarith [E.one_le]
      have hle : (1 / 2 * Mu α K t) ^ pe ≤ Mu α (max C (K / 2)) t ^ pe := by
        rw [e]
        exact pow_le_pow_left₀ (Mu_nonneg hK0 α t) (Mu_le (le_max_right _ _) α t) pe
      exact ⟨hs.1.trans hle, hs.2.trans hle⟩
  -- many halvings
  have down : ∀ n : ℕ, ∀ K, K ≤ 2 ^ n * C → Triple α P ε K T → Triple α P ε C T := by
    intro n
    induction n with
    | zero => intro K hK E; exact E.mono (by simpa using hK)
    | succ n ih =>
      intro K hK E
      refine ih _ (max_le ?_ ?_) (step K E)
      · exact le_mul_of_one_le_left hC0 (one_le_pow₀ (by norm_num))
      · rw [pow_succ] at hK; linarith
  -- a first bound, which may depend on T
  have start : Triple α P ε (G T) T := by
    have hG0 : 0 ≤ G T := zero_le_one.trans (hG T)
    refine ⟨hc, hα, hε, hnear, hT, hG T, fun t h1 htT => ?_⟩
    have hp := hprior T α P hc hα t h1 htT
    have hle := pow_le_pow_left₀ (div_nonneg hG0 (Real.sqrt_nonneg _)) (prior_le hG0 h1) pe
    exact ⟨hp.1.trans hle, hp.2.trans hle⟩
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (G T) (one_lt_two (α := ℝ))
  exact down n (G T) (hn.le.trans (le_mul_of_one_le_right (by positivity) hC1)) start

end TetrominoDeposition.Mix.Edge
