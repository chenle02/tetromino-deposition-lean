/-
Le Chen. The edge, module 19: X_r/M_r and Y_r/M_r tend to zero in
probability, and the paths that leave the boxes cost nothing, each with a first sticky age
before the fraction.
-/
module

public import TetrominoDeposition.Mix.Edge.Boxes
public import TetrominoDeposition.Mix.Edge.Pair
public import TetrominoDeposition.Mix.Edge.Mean
public import TetrominoDeposition.Mix.Edge.Small
public import TetrominoDeposition.Cell.Edge.Moments

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

namespace TetrominoDeposition.Mix.Edge

open Graphical Cell Chord Cell.Edge

/-- X_r/M_r → 0 in probability. -/
theorem x_tail {b δ : ℝ} (hb : 0 < b) (hδ : 0 < δ) : ∃ r₀ : ℝ, 1 ≤ r₀ ∧
    ∀ (α : unitInterval) (P : Measure Film) [IsProbabilityMeasure P] (ε K T : ℝ),
      Triple α P ε K T → ∀ r : Time, r₀ ≤ (α:ℝ) * r → (α:ℝ) * r ≤ T →
      P.real {f | b * Mu α K r ≤ Xs P α r f} ≤ δ := by
  obtain ⟨C, rp, hC, hrp1, hpair⟩ := edge_pair (η := 1 / 4) (by norm_num)
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = (2 / b) ^ pe := ⟨_, rfl⟩
  have hQ0 : 0 < Q := by rw [hQ]; positivity
  -- the length of the last interval, as a part of r
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = min 1 (min ((b / (4 * C)) ^ 16) (δ / (9 * Q))) := ⟨_, rfl⟩
  have he0 : 0 < e := by
    rw [he]; exact lt_min one_pos (lt_min (by positivity) (by positivity))
  have he1 : e ≤ 1 := he ▸ min_le_left _ _
  have heC : e ≤ (b / (4 * C)) ^ 16 := he ▸ le_trans (min_le_right _ _) (min_le_left _ _)
  have heQ : e ≤ δ / (9 * Q) := he ▸ le_trans (min_le_right _ _) (min_le_right _ _)
  have hCe : C * e ^ Cell.Edge.ae ≤ b / 4 := by
    have h1 : e ^ Cell.Edge.ae ≤ ((b / (4 * C)) ^ 16 : ℝ) ^ Cell.Edge.ae :=
      Real.rpow_le_rpow he0.le heC (by norm_num [Cell.Edge.ae])
    have h2 : ((b / (4 * C)) ^ 16 : ℝ) ^ Cell.Edge.ae = b / (4 * C) := by
      rw [Cell.Edge.ae, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    rw [h2] at h1
    calc C * e ^ Cell.Edge.ae ≤ C * (b / (4 * C)) := by gcongr
      _ = b / 4 := by field_simp
  obtain ⟨J, hJ⟩ : ∃ J : ℝ, J = 960 / e + 1 := ⟨_, rfl⟩
  have hJ0 : 0 < J := by rw [hJ]; positivity
  obtain ⟨rs, hrs1, hrs⟩ := small_film (κ₀ := δ * b ^ 2 / (64 * J)) (by positivity)
  obtain ⟨Re, hRe⟩ := poly_exp_small 1 he0 (δ := δ / (12 * Real.exp 1)) (by positivity)
  refine ⟨max (max (120 / e) (rp / e)) (max rs Re),
    hrs1.trans ((le_max_left _ _).trans (le_max_right _ _)), fun α P _ ε K T E r hr hT => ?_⟩
  have hc := E.clocks
  obtain ⟨l, hld⟩ : ∃ l : ℝ, l = (α:ℝ) * r := ⟨_, rfl⟩
  rw [← hld] at hr hT
  have hrA : 120 / e ≤ l := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hr
  have hrP : rp / e ≤ l := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hr
  have hrS : rs ≤ l := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hr
  have hrE : Re ≤ l := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hr
  have hl1 : 1 ≤ l := hrs1.trans hrS
  have hl0 : 0 < l := by linarith
  have h120 : 120 ≤ e * l := by have := (div_le_iff₀ he0).mp hrA; linarith
  -- the window: r' = e r, s = r − r'
  obtain ⟨r', hr'd⟩ : ∃ r' : Time, r' = e.toNNReal * r := ⟨_, rfl⟩
  have hr'c : (r':ℝ) = e * r := by rw [hr'd, NNReal.coe_mul, Real.coe_toNNReal _ he0.le]
  have hr'r : (r':ℝ) ≤ r := by rw [hr'c]; exact mul_le_of_le_one_left r.2 he1
  have hr'le : r' ≤ r := NNReal.coe_le_coe.mp hr'r
  have hl' : (α:ℝ) * r' = e * l := by rw [hr'c, hld]; ring
  obtain ⟨s, hsd⟩ : ∃ s : Time, s = r - r' := ⟨_, rfl⟩
  have hsr : s + r' = r := by rw [hsd]; exact tsub_add_cancel_of_le hr'le
  have hel : e * l ≤ l := mul_le_of_le_one_left hl0.le he1
  have hn1 : (1:ℝ) ≤ e * l / 120 := by rw [le_div_iff₀ (by norm_num)]; linarith
  have hrp : rp ≤ e * l := by have := (div_le_iff₀ he0).mp hrP; linarith
  -- the scale
  obtain ⟨M, hMd⟩ : ∃ M, M = Mu α K r := ⟨_, rfl⟩
  have hM : 0 < M := by rw [hMd]; exact E.scale_pos (by rw [← hld]; exact hl0)
  have hM' : Mu α K r' = e ^ Cell.Edge.ae * M := by
    rw [hMd]; unfold Mu; rw [hl', ← hld, Real.mul_rpow he0.le hl0.le]; ring
  have hCM : C * Mu α K r' ≤ b * M / 2 / 2 := by
    rw [hM']
    calc C * (e ^ Cell.Edge.ae * M) = (C * e ^ Cell.Edge.ae) * M := by ring
      _ ≤ b / 4 * M := by gcongr
      _ = b * M / 2 / 2 := by ring
  -- the sizes of the boxes
  obtain ⟨L, hLd⟩ : ∃ L : ℕ, L = rad α r := ⟨_, rfl⟩
  have hL : (L:ℝ) ≤ l := by rw [hLd, hld]; exact rad_le α r
  obtain ⟨n, hnd⟩ : ∃ n : ℕ, n = ⌊e * l / 120⌋₊ := ⟨_, rfl⟩
  obtain ⟨N, hNd⟩ : ∃ N : ℕ, N = ⌈l + (e * l + e * l)⌉₊ := ⟨_, rfl⟩
  have hN : (L:ℝ) + (e * l + e * l) ≤ N := by
    rw [hNd]
    have := Nat.le_ceil (l + (e * l + e * l))
    linarith
  have hN4 : (N:ℝ) ≤ 4 * l := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ l + (e * l + e * l) by positivity)
    rw [← hNd] at h
    linarith
  -- (1) the reaches
  have hT1 : P.real (reachBad s r' (Icc (-(L:ℤ)) L) (e * l + e * l)) ≤ δ / 3 := by
    have h0 := reachBad_le hc s r' (Icc (-(L:ℤ)) L) (by rw [hl']; linarith) (e * l)
    rw [hl'] at h0
    refine h0.trans ?_
    have hcard : ((Icc (-(L:ℤ)) L).card : ℝ) ≤ 2 * (1 + l) := by
      rw [card_box]; push_cast; linarith
    have hex : Real.exp (-(e * l) / Real.sqrt (e * l)) = Real.exp (-Real.sqrt (e * l)) := by
      rw [neg_div, Real.div_sqrt]
    have hR := hRe l hrE
    rw [pow_one] at hR
    have hx : 0 < Real.exp 1 := Real.exp_pos 1
    rw [hex]
    calc 2 * ((Icc (-(L:ℤ)) L).card : ℝ) * (Real.exp 1 * Real.exp (-Real.sqrt (e * l)))
        ≤ 2 * (2 * (1 + l)) * (Real.exp 1 * Real.exp (-Real.sqrt (e * l))) := by gcongr
      _ = 4 * Real.exp 1 * ((1 + l) * Real.exp (-Real.sqrt (e * l))) := by ring
      _ ≤ 4 * Real.exp 1 * (δ / (12 * Real.exp 1)) := by gcongr
      _ = δ / 3 := by field_simp; ring
  -- (2) the box at time s
  have hT2 : P.real {f | b * M / 2 ≤ boxMax s (v0 P) N 0 f} ≤ δ / 3 := by
    have hk : ∀ k : ℤ, |(k:ℝ)| ≤ n →
        P (joinSet (v0 P) C (Mu α K r') r' k)ᶜ ≤ ENNReal.ofReal (1 / 4) := by
      intro k hk
      have hk' : |(k:ℝ)| ≤ (α:ℝ) * r' / 120 :=
        le_trans hk (by rw [hnd, hl']; exact Nat.floor_le (by positivity))
      exact join_compl hc (hpair α P ε K T E r' (by rw [hl']; exact hrp)
        (by rw [hl']; linarith) k hk')
    have h1 := cover_le hc s (v0 P) N n (b * M / 2)
    have h2 := first0_le hc hk (s := s) (a := b * M / 2) (by positivity) hCM
    rw [hsr] at h2
    have hsf := hrs α P ε K T E r (by rw [← hld]; exact hrS) (by rw [← hld]; exact hT)
    rw [← hMd] at hsf
    have h3 : P.real {f | b * M / 2 / 2 ≤ Cell.Edge.flat frames flags r 0 f - (r:ℝ) * v0 P} ≤
        (∫ f, (Cell.Edge.flat frames flags r 0 f - (r:ℝ) * v0 P) ^ 2 ∂P) / (b * M / 2 / 2) ^ 2 :=
      cheb_sq (flat_sq_int hc E.pos r) (by positivity)
    have h4 : P.real {f | b * M / 2 / 2 ≤ Cell.Edge.flat frames flags r 0 f - (r:ℝ) * v0 P} ≤
        δ / (4 * J) := by
      refine h3.trans ?_
      calc (∫ f, (Cell.Edge.flat frames flags r 0 f - (r:ℝ) * v0 P) ^ 2 ∂P) / (b * M / 2 / 2) ^ 2
          ≤ δ * b ^ 2 / (64 * J) * M ^ 2 / (b * M / 2 / 2) ^ 2 := by gcongr
        _ = δ / (4 * J) := by field_simp; ring
    have hnb : (nbox N n : ℝ) ≤ J := by
      have h := nbox_le' (L := N) (a := n) (R := 4 * l) hn1
        (by rw [hnd]; exact Nat.sub_one_lt_floor _) hN4
      have e1 : 2 * (4 * l) / (e * l / 120) = 960 / e := by field_simp; ring
      rw [e1, ← hJ] at h; exact h
    have hp0 : 0 ≤ P.real {f | b * M / 2 ≤ boxMax s (v0 P) n 0 f} := measureReal_nonneg
    calc P.real {f | b * M / 2 ≤ boxMax s (v0 P) N 0 f}
        ≤ nbox N n * P.real {f | b * M / 2 ≤ boxMax s (v0 P) n 0 f} := h1
      _ ≤ J * (4 / 3 * (δ / (4 * J))) := by
          gcongr
          exact h2.trans (mul_le_mul_of_nonneg_left h4 (by norm_num))
      _ = δ / 3 := by field_simp
  -- (3) the last interval
  have hT3 : P.real {f | b * M / 2 ≤ boxMax r' (v0 P) L 0 (late s f)} ≤ δ / 3 := by
    have h := last_piece E s (r := r) (r' := r') (by rw [hl']; linarith) (by rw [hl']; linarith)
      (by rw [← hld]; exact hl0) L hb
    rw [← hMd, hl', ← hld, ← hQ] at h
    refine h.trans ?_
    have hnb := nbox_le' (L := L) (a := rad α r') (R := l) (r' := e * l) (by linarith)
      (by rw [← hl']; exact rad_gt α r') hL
    have e1 : 2 * l / (e * l) + 1 ≤ 3 / e := by
      have e2 : 2 * l / (e * l) = 2 / e := by field_simp
      rw [e2]
      have : 1 ≤ 1 / e := by rw [le_div_iff₀ he0]; linarith
      have e3 : 3 / e = 2 / e + 1 / e := by ring
      linarith
    have e2 : (e * l / l) ^ 5 = e ^ 5 := by field_simp
    rw [e2]
    have he4 : e ^ 4 ≤ e := by
      calc e ^ 4 = e * e ^ 3 := by ring
        _ ≤ e * 1 := by gcongr; exact pow_le_one₀ he0.le he1
        _ = e := by ring
    calc (nbox L (rad α r') : ℝ) * Q * e ^ 5 ≤ 3 / e * Q * e ^ 5 := by gcongr; linarith
      _ = 3 * Q * e ^ 4 := by field_simp
      _ ≤ 3 * Q * e := by gcongr
      _ ≤ 3 * Q * (δ / (9 * Q)) := by gcongr
      _ = δ / 3 := by field_simp; ring
  -- the union
  have hsub : ∀ᵐ f ∂P, f ∈ {f | b * M ≤ Xs P α r f} →
      f ∈ reachBad s r' (Icc (-(L:ℤ)) L) (e * l + e * l) ∪
        ({f | b * M / 2 ≤ boxMax s (v0 P) N 0 f} ∪
          {f | b * M / 2 ≤ boxMax r' (v0 P) L 0 (late s f)}) := by
    filter_upwards [film_ready hc] with f hf hX
    have hX' : b * M ≤ Xs P α r f := hX
    by_cases hg : f ∈ reachBad s r' (Icc (-(L:ℤ)) L) (e * l + e * l)
    · exact Or.inl hg
    · right
      have h2 := box_two hf (v0 P) s r' hN hg
      rw [hsr, hLd, ← Xs_box hf, ← hLd] at h2
      by_contra hcn
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hcn
      linarith [hcn.1, hcn.2]
  rw [← hMd]
  calc P.real {f | b * M ≤ Xs P α r f}
      ≤ P.real (reachBad s r' (Icc (-(L:ℤ)) L) (e * l + e * l) ∪
        ({f | b * M / 2 ≤ boxMax s (v0 P) N 0 f} ∪
          {f | b * M / 2 ≤ boxMax r' (v0 P) L 0 (late s f)})) := real_mono_ae hsub
    _ ≤ P.real (reachBad s r' (Icc (-(L:ℤ)) L) (e * l + e * l)) +
        (P.real {f | b * M / 2 ≤ boxMax s (v0 P) N 0 f} +
          P.real {f | b * M / 2 ≤ boxMax r' (v0 P) L 0 (late s f)}) :=
        (measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_union_le _ _))
    _ ≤ δ / 3 + (δ / 3 + δ / 3) := add_le_add hT1 (add_le_add hT2 hT3)
    _ = δ := by ring

/-- Y_r/M_r → 0 in probability. -/
theorem y_tail {b δ : ℝ} (hb : 0 < b) (hδ : 0 < δ) : ∃ r₀ : ℝ, 1 ≤ r₀ ∧
    ∀ (α : unitInterval) (P : Measure Film) [IsProbabilityMeasure P] (ε K T : ℝ),
      Triple α P ε K T → ∀ r : Time, r₀ ≤ (α:ℝ) * r → (α:ℝ) * r ≤ T →
      P.real {f | b * Mu α K r ≤ Ys P r f} ≤ δ := by
  obtain ⟨r₀, h₀, hr₀⟩ := small_film (κ₀ := δ * b ^ 2) (by positivity)
  refine ⟨r₀, h₀, fun α P _ ε K T E r hr hT => ?_⟩
  have hM : 0 < Mu α K r := E.scale_pos (by linarith)
  have hsf := hr₀ α P ε K T E r hr hT
  have hint : Integrable (fun f => (Cell.Edge.flat frames flags r 0 f - (r:ℝ) * v0 P) ^ 2) P :=
    flat_sq_int E.clocks E.pos r
  have hint' : Integrable (fun f => |Cell.Edge.flat frames flags r 0 f - r * v0 P| ^ 2) P := by
    simpa only [sq_abs] using hint
  have e : ∫ f, |Cell.Edge.flat frames flags r 0 f - r * v0 P| ^ 2 ∂P =
      ∫ f, (Cell.Edge.flat frames flags r 0 f - r * v0 P) ^ 2 ∂P := by simp only [sq_abs]
  calc P.real {f | b * Mu α K r ≤ Ys P r f}
      ≤ P.real {f | b * Mu α K r ≤ |Cell.Edge.flat frames flags r 0 f - r * v0 P|} :=
        measureReal_mono (fun f hf => le_trans hf (show
          max ((r:ℝ) * v0 P - Cell.Edge.flat frames flags r 0 f) 0
            ≤ |Cell.Edge.flat frames flags r 0 f - r * v0 P| from max_le
          (by rw [abs_sub_comm]; exact le_abs_self _) (abs_nonneg _))) (measure_ne_top _ _)
    _ ≤ (∫ f, |Cell.Edge.flat frames flags r 0 f - r * v0 P| ^ 2 ∂P) / (b * Mu α K r) ^ 2 :=
        cheb_sq hint' (by positivity)
    _ ≤ δ * b ^ 2 * Mu α K r ^ 2 / (b * Mu α K r) ^ 2 := by rw [e]; gcongr
    _ = δ := by field_simp

/-- The exceptional event of the pieces: E[1_B (√α X_{mt})^80] ≤ E₀ from a first age on. -/
theorem pieces_out {m : ℕ} (hm1 : 1 ≤ m) {E₀ : ℝ} (hE0 : 0 < E₀) : ∃ t₀ : ℝ, 1 ≤ t₀ ∧
    ∀ (α : unitInterval) (P : Measure Film) [IsProbabilityMeasure P] (ε K T : ℝ),
      Triple α P ε K T → ∀ t : Time, t₀ ≤ (α:ℝ) * t → ∀ n : ℕ, (n:ℝ) ≤ 4 * m * (α * t) →
      ∫ f, (toMeasurable P (reachEvent t m n ((α:ℝ) * t + α * t))).indicator
        (fun f => (√(α:ℝ) * Xs P α (cut t m) f) ^ pe) f ∂P ≤ E₀ := by
  have hm1r : (1:ℝ) ≤ m := by exact_mod_cast hm1
  have hm0 : (0:ℝ) < m := by linarith
  obtain ⟨Cb, hCb0, hCb⟩ := size_high
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 144 * Real.exp 1 * Cb * (m:ℝ) ^ 163 + 1 := ⟨_, rfl⟩
  have hA0 : 0 < A := by rw [hA]; positivity
  obtain ⟨Rb, hRb⟩ := poly_exp_small 162 one_pos (δ := E₀ ^ 2 / A) (by positivity)
  refine ⟨max 1 Rb, le_max_left _ _, fun α P _ ε K T E t ht0 n hn4 => ?_⟩
  have hc := E.clocks
  have hl1 : 1 ≤ (α:ℝ) * t := le_trans (le_max_left _ _) ht0
  have hlR : Rb ≤ (α:ℝ) * t := le_trans (le_max_right _ _) ht0
  have hrc : (α:ℝ) * ((cut t m : Time) : ℝ) = m * (α * t) := age_cut α t m
  have hmt1 : (1:ℝ) ≤ m * (α * t) := one_le_mul_of_one_le_of_one_le hm1r hl1
  have hhigh := (hCb α P hc E.pos (cut t m) (by rw [hrc]; exact hmt1)).1
  rw [hrc] at hhigh
  obtain ⟨Bs, hBs⟩ : ∃ Bs : Set Film,
      Bs = toMeasurable P (reachEvent t m n ((α:ℝ) * t + α * t)) := ⟨_, rfl⟩
  have hBm : MeasurableSet Bs := by rw [hBs]; exact measurableSet_toMeasurable _ _
  rw [← hBs]
  obtain ⟨l, hld⟩ : ∃ l : ℝ, l = (α:ℝ) * t := ⟨_, rfl⟩
  rw [← hld] at hl1 hlR hn4 hhigh hmt1 hBs
  have hPB : P.real Bs ≤ 18 * Real.exp 1 * (m:ℝ) ^ 2 * (1 + l) *
      Real.exp (-Real.sqrt (1 * l)) := by
    rw [hBs, measureReal_def, measure_toMeasurable, ← measureReal_def]
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    have hcard : ((Icc (-(n:ℤ)) n).card : ℝ) ≤ 9 * m * (1 + l) := by
      rw [card_box]; push_cast; nlinarith
    have hi : ∀ i ∈ range m, P.real (reachBad (cut t i) t (Icc (-(n:ℤ)) n) (l + l)) ≤
        18 * Real.exp 1 * m * (1 + l) * Real.exp (-Real.sqrt (1 * l)) := fun i _ => by
      have h0 := reachBad_le hc (cut t i) t (Icc (-(n:ℤ)) n) (by rw [← hld]; exact hl1) l
      rw [← hld, neg_div, Real.div_sqrt] at h0
      refine h0.trans ?_
      rw [one_mul]
      have he : 0 < Real.exp 1 := Real.exp_pos 1
      calc 2 * ((Icc (-(n:ℤ)) n).card : ℝ) * (Real.exp 1 * Real.exp (-Real.sqrt l))
          ≤ 2 * (9 * m * (1 + l)) * (Real.exp 1 * Real.exp (-Real.sqrt l)) := by gcongr
        _ = 18 * Real.exp 1 * m * (1 + l) * Real.exp (-Real.sqrt l) := by ring
    refine (Finset.sum_le_sum hi).trans (le_of_eq ?_)
    rw [sum_const, card_range, nsmul_eq_mul]; ring
  have hsq : (fun f => ((√(α:ℝ) * Xs P α (cut t m) f) ^ pe) ^ 2) =
      fun f => (√(α:ℝ) * Xs P α (cut t m) f) ^ (2 * pe) := by
    funext f; rw [← pow_mul, mul_comm pe 2]
  have hin : Integrable (fun f => (√(α:ℝ) * Xs P α (cut t m) f) ^ pe) P := by
    simp only [mul_pow]; exact (Xs_int E (cut t m)).const_mul _
  have hbad := ind_le_sqrt (f := fun f => (√(α:ℝ) * Xs P α (cut t m) f) ^ pe)
    (fun f => pow_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Xs_nonneg P α _ f)) _) hBm hin
    (by rw [hsq]; exact hhigh.1)
  rw [hsq] at hbad
  have hpoly : 4 * ∫ f, (√(α:ℝ) * Xs P α (cut t m) f) ^ (2 * pe) ∂P ≤
      8 * Cb * (m:ℝ) ^ 161 * (1 + l) ^ 161 := by
    refine (mul_le_mul_of_nonneg_left hhigh.2 (by norm_num)).trans ?_
    rw [show 2 * pe = 160 by norm_num [pe]]
    have h1 : 2 * ((m:ℝ) * l) + 1 ≤ 2 * m * (1 + l) := by linarith
    have h2 : (1 + (m:ℝ) * l) ^ 160 ≤ ((m:ℝ) * (1 + l)) ^ 160 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 160
    calc 4 * (Cb * (2 * ((m:ℝ) * l) + 1) * (1 + (m:ℝ) * l) ^ 160)
        ≤ 4 * (Cb * (2 * m * (1 + l)) * ((m:ℝ) * (1 + l)) ^ 160) := by gcongr
      _ = 8 * Cb * (m:ℝ) ^ 161 * (1 + l) ^ 161 := by ring
  have hRt := hRb l hlR
  have hinner : 4 * (∫ f, (√(α:ℝ) * Xs P α (cut t m) f) ^ (2 * pe) ∂P) * P.real Bs ≤ E₀ ^ 2 := by
    calc 4 * (∫ f, (√(α:ℝ) * Xs P α (cut t m) f) ^ (2 * pe) ∂P) * P.real Bs
        ≤ (8 * Cb * (m:ℝ) ^ 161 * (1 + l) ^ 161) *
            (18 * Real.exp 1 * (m:ℝ) ^ 2 * (1 + l) * Real.exp (-Real.sqrt (1 * l))) :=
          mul_le_mul hpoly hPB measureReal_nonneg (by positivity)
      _ = (144 * Real.exp 1 * Cb * (m:ℝ) ^ 163) *
            ((1 + l) ^ 162 * Real.exp (-Real.sqrt (1 * l))) := by ring
      _ ≤ A * ((1 + l) ^ 162 * Real.exp (-Real.sqrt (1 * l))) := by
          gcongr; rw [hA]; linarith
      _ ≤ A * (E₀ ^ 2 / A) := by gcongr
      _ = E₀ ^ 2 := by field_simp
  exact hbad.trans ((Real.sqrt_le_sqrt hinner).trans (Real.sqrt_sq hE0.le).le)

end TetrominoDeposition.Mix.Edge
