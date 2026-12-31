/-
Le Chen. The edge, module 18: the pieces of module 12 of the library with
boxes of radius α t in place of t. The number of boxes in one covering is then a ratio of
sticky ages, and it does not see the fraction.
-/
module

public import TetrominoDeposition.Mix.Edge.High
public import TetrominoDeposition.Cell.Edge.MomentProb

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

namespace TetrominoDeposition.Mix.Edge

open Graphical Cell Chord Cell.Edge

variable {α : unitInterval} {P : Measure Film} {ε K T : ℝ} {t : Time}

/-- The radius of the box read at the duration t. -/
def rad (α : unitInterval) (t : Time) : ℕ := ⌊((age α t : Time) : ℝ)⌋₊

lemma rad_le (α : unitInterval) (t : Time) : (rad α t : ℝ) ≤ α * t := by
  rw [← age_coe]; exact Nat.floor_le (age α t).2

lemma rad_gt (α : unitInterval) (t : Time) : (α : ℝ) * t - 1 < rad α t := by
  rw [← age_coe]; exact Nat.sub_one_lt_floor _

/-- On a ready film X_t is the box maximum of radius α t. -/
lemma Xs_box {f : Film} (hf : readyFilm f) (P : Measure Film) (α : unitInterval) (t : Time) :
    Xs P α t f = boxMax t (v0 P) (rad α t) 0 f := by
  unfold Xs boxMax boxF sites rad
  refine Finset.sup'_congr _ rfl fun y _ => ?_
  show max (Cell.Edge.flat frames flags t y f - t * v0 P) 0 = max (prof t (y + 0) f - t * v0 P) 0
  rw [add_zero, prof_flat hf]

/-! ### The scale -/

lemma Mu_pow (α : unitInterval) (K : ℝ) (t : Time) :
    Mu α K t ^ pe = K ^ pe * ((α:ℝ) * t) ^ 5 / √(α:ℝ) ^ pe := by
  have hx : 0 ≤ (α:ℝ) * t := mul_nonneg α.2.1 t.2
  have e : (((α:ℝ) * t) ^ Cell.Edge.ae) ^ pe = ((α:ℝ) * t) ^ 5 := by
    rw [← Real.rpow_mul_natCast hx]
    have : Cell.Edge.ae * (pe : ℝ) = (5 : ℕ) := by norm_num [Cell.Edge.ae, pe]
    rw [this, Real.rpow_natCast]
  rw [Mu, div_pow, mul_pow, e]

lemma age_cut (α : unitInterval) (t : Time) (m : ℕ) :
    (α:ℝ) * ((cut t m : Time) : ℝ) = m * (α * t) := by
  rw [cut_coe]; ring

lemma Mu_cut (α : unitInterval) (K : ℝ) (t : Time) (m : ℕ) :
    Mu α K (cut t m) ^ pe = (m:ℝ) ^ 5 * Mu α K t ^ pe := by
  rw [Mu_pow, Mu_pow, age_cut, mul_pow]; ring

lemma Mu_mono (E : Triple α P ε K T) {s t : Time} (h : (α:ℝ) * s ≤ α * t) :
    Mu α K s ≤ Mu α K t := by
  have h1 : ((α:ℝ) * s) ^ Cell.Edge.ae ≤ ((α:ℝ) * t) ^ Cell.Edge.ae :=
    Real.rpow_le_rpow (mul_nonneg α.2.1 s.2) h (by norm_num [Cell.Edge.ae])
  have hK : 0 ≤ K := zero_le_one.trans E.one_le
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hK) (Real.sqrt_nonneg _)

/-- The scale dominates one unit of sticky score. -/
lemma root_scale (E : Triple α P ε K T) (h1 : 1 ≤ (α:ℝ) * t) : 1 / √(α:ℝ) ≤ Mu α K t :=
  div_le_div_of_nonneg_right (one_le_mul_of_one_le_of_one_le E.one_le
    (Real.one_le_rpow h1 (by norm_num [Cell.Edge.ae]))) (Real.sqrt_nonneg _)

section Prob

variable [IsProbabilityMeasure P]

lemma Xs_int (E : Triple α P ε K T) (t : Time) : Integrable (fun f => Xs P α t f ^ pe) P :=
  (E.Xs_pow t).congr (ae_of_all _ fun f => by
    simp only [abs_of_nonneg (Xs_nonneg P α t f)])

lemma box_int (E : Triple α P ε K T) (t : Time) :
    Integrable (fun f => boxMax t (v0 P) (rad α t) 0 f ^ pe) P := by
  refine (Xs_int E t).congr ?_
  filter_upwards [film_ready E.clocks] with f hf
  rw [Xs_box hf]

lemma box_moment (E : Triple α P ε K T) (h1 : 1 ≤ (α:ℝ) * t) (hT : (α:ℝ) * t ≤ T) :
    ∫ f, boxMax t (v0 P) (rad α t) 0 f ^ pe ∂P ≤ Mu α K t ^ pe := by
  refine le_trans (le_of_eq ?_) (E.sizes t h1 hT).1
  refine integral_congr_ae ?_
  filter_upwards [film_ready E.clocks] with f hf
  rw [← Xs_box hf, abs_of_nonneg (Xs_nonneg P α t f)]

/-! ### Cuts of a box maximum -/

/-- On a ready film outside the reach event, a box maximum at m t is at most the sum of the
m pieces. -/
theorem box_pieces {f : Film} (hf : readyFilm f) (t : Time) (v : ℝ) {m n L : ℕ} (hm : 1 ≤ m)
    {D : ℝ} (hD : 0 ≤ D) (hn : (L : ℝ) + m * D ≤ n) (hgood : f ∉ reachEvent t m n D) :
    boxMax (cut t m) v L 0 f ≤ ∑ i ∈ range m, Wp t v n i f := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [boxMax_eq]
  refine Finset.sup'_le _ _ fun y hy => max_le ?_ (sum_nonneg fun i _ => Wp_nonneg _ _ _ _ _)
  have hy' := abs_le_of_mem_box hy
  have hkD : (k : ℝ) * D ≤ ((k + 1 : ℕ) : ℝ) * D := by
    gcongr; linarith
  exact piece_chain hf t v hD hgood k (by omega) y (by linarith)

/-- Outside the reach event of the last window, a box maximum at s + r' is at most the sum of a
wider one at s and one over the last window. -/
theorem box_two {f : Film} (hf : readyFilm f) (v : ℝ) (s r' : Time) {N L : ℕ} {D : ℝ}
    (hN : (L : ℝ) + D ≤ N) (hgood : f ∉ reachBad s r' (Icc (-(L : ℤ)) L) D) :
    boxMax (s + r') v L 0 f ≤ boxMax s v N 0 f + boxMax r' v L 0 (late s f) := by
  rw [boxMax_eq]
  refine Finset.sup'_le _ _ fun y hy => max_le ?_
    (add_nonneg (boxMax_nonneg _ _ _ _ _) (boxMax_nonneg _ _ _ _ _))
  have hy' := abs_le_of_mem_box hy
  obtain ⟨z, hz, hsplit⟩ := flat_split_le hf s r' y
  obtain ⟨h1, h2⟩ := not_reachBad hgood hy
  have hzy := reach_abs hf hz h2.le h1.le
  have hz' : |(z:ℝ)| ≤ N := by
    have := abs_sub_abs_le_abs_sub (z:ℝ) y; linarith
  have hA : prof s z f - s * v ≤ boxMax s v N 0 f := by
    rw [boxMax_eq]; exact le_boxF (g := fun y => prof s y f) hz'
  have hB : pathTop r' (excerpt s r' f) y - r' * v ≤ boxMax r' v L 0 (late s f) := by
    rw [boxMax_eq]; exact le_boxF (g := fun y => prof r' y (late s f)) hy'
  have e1 : prof (s + r') y f = pathTop (s + r') (early (s + r') f) y := rfl
  have e2 : prof s z f = pathTop s (early s f) z := rfl
  rw [e2] at hA
  show prof (s + r') y f - ((s + r' : Time) : ℝ) * v ≤ _
  rw [e1]
  have key : ((s + r' : Time) : ℝ) * v = s * v + r' * v := by push_cast; ring
  linarith

/-! ### The sizes -/

/-- E(W_i / M_r)^80 ≤ 9 m · m^{−5} for r = m t and n ≤ 4 m α t. -/
theorem piece_size (E : Triple α P ε K T) (h1 : 1 ≤ (α:ℝ) * t) (hT : (α:ℝ) * t ≤ T) {m n : ℕ}
    (hm : 1 ≤ m) (hn : (n:ℝ) ≤ 4 * m * (α * t)) (i : ℕ) :
    Integrable (fun f => (Wp t (v0 P) n i f / Mu α K (cut t m)) ^ pe) P ∧
      ∫ f, (Wp t (v0 P) n i f / Mu α K (cut t m)) ^ pe ∂P ≤ 9 * m / (m:ℝ) ^ 5 := by
  have hc := E.clocks
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hb := boxMax_moment hc t (v0 P) n (rad α t) (p := pe) (box_int E t)
  have hX := box_moment E h1 hT
  have hcount : (nbox n (rad α t) : ℝ) ≤ 9 * m := nbox_le h1 hm1 (rad_gt α t) hn
  have hlaw : ∫ f, Wp t (v0 P) n i f ^ pe ∂P = ∫ f, boxMax t (v0 P) n 0 f ^ pe ∂P :=
    Wp_integral hc t (v0 P) n i (Φ := fun x => x ^ pe) (measurable_id.pow_const pe)
  have hWi : Integrable (fun f => Wp t (v0 P) n i f ^ pe) P := Wp_int hc t (v0 P) n i hb.1
  have hMt : 0 < Mu α K t := E.scale_pos (by linarith)
  have hMr := Mu_cut α K t m
  have hMtp : 0 < Mu α K t ^ pe := pow_pos hMt _
  have hm5 : (0:ℝ) < (m:ℝ) ^ 5 := by positivity
  have e : (fun f => (Wp t (v0 P) n i f / Mu α K (cut t m)) ^ pe) =
      fun f => Wp t (v0 P) n i f ^ pe / Mu α K (cut t m) ^ pe := by
    funext f; rw [div_pow]
  rw [e]
  refine ⟨hWi.div_const _, ?_⟩
  rw [integral_div, hlaw, hMr, div_le_div_iff₀ (by positivity) hm5]
  have hm0 : (0:ℝ) ≤ 9 * m := by positivity
  calc (∫ f, boxMax t (v0 P) n 0 f ^ pe ∂P) * (m:ℝ) ^ 5
      ≤ (nbox n (rad α t) * ∫ f, boxMax t (v0 P) (rad α t) 0 f ^ pe ∂P) * (m:ℝ) ^ 5 := by
        gcongr; exact hb.2
    _ ≤ (9 * m * Mu α K t ^ pe) * (m:ℝ) ^ 5 := by
        gcongr
        exact integral_nonneg fun f => pow_nonneg (boxMax_nonneg _ _ _ _ _) _
    _ = 9 * m * ((m:ℝ) ^ 5 * Mu α K t ^ pe) := by ring

/-- The last interval at the threshold b M_r / 2: nbox · (2/b)^80 (r'/r)^5. -/
theorem last_piece (E : Triple α P ε K T) (s : Time) {r r' : Time} (h1 : 1 ≤ (α:ℝ) * r')
    (hT : (α:ℝ) * r' ≤ T) (hr : 0 < (α:ℝ) * r) (L : ℕ) {b : ℝ} (hb : 0 < b) :
    P.real {f | b * Mu α K r / 2 ≤ boxMax r' (v0 P) L 0 (late s f)} ≤
      nbox L (rad α r') * (2 / b) ^ pe * ((α:ℝ) * r' / (α * r)) ^ 5 := by
  have hc := E.clocks
  have hM := E.scale_pos hr
  obtain ⟨a, had⟩ : ∃ a, a = b * Mu α K r / 2 := ⟨_, rfl⟩
  have ha : 0 < a := by rw [had]; positivity
  rw [← had]
  have hSm : MeasurableSet {g | a ≤ boxMax r' (v0 P) L 0 g} :=
    measurableSet_le measurable_const (boxMax_meas r' (v0 P) L 0)
  have hpre : P.real {f | a ≤ boxMax r' (v0 P) L 0 (late s f)} =
      P.real {g | a ≤ boxMax r' (v0 P) L 0 g} := by
    have e : {f | a ≤ boxMax r' (v0 P) L 0 (late s f)} =
        late s ⁻¹' {g | a ≤ boxMax r' (v0 P) L 0 g} := rfl
    rw [e, measureReal_def, measureReal_def,
      (late_mp hc s).measure_preimage hSm.nullMeasurableSet]
  rw [hpre]
  have hbm := boxMax_moment hc r' (v0 P) L (rad α r') (p := pe) (box_int E r')
  have hX := box_moment E h1 hT
  have hmk := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun f => pow_nonneg (boxMax_nonneg r' (v0 P) L 0 f) pe) hbm.1 (a ^ pe)
  have hmono : P.real {g | a ≤ boxMax r' (v0 P) L 0 g} ≤
      P.real {g | a ^ pe ≤ boxMax r' (v0 P) L 0 g ^ pe} :=
    measureReal_mono fun g hg => pow_le_pow_left₀ ha.le hg pe
  have hap : 0 < a ^ pe := pow_pos ha pe
  have hn0 : (0:ℝ) ≤ nbox L (rad α r') := Nat.cast_nonneg _
  have h : P.real {g | a ≤ boxMax r' (v0 P) L 0 g} ≤
      nbox L (rad α r') * Mu α K r' ^ pe / a ^ pe := by
    rw [le_div_iff₀ hap]
    calc P.real {g | a ≤ boxMax r' (v0 P) L 0 g} * a ^ pe
        ≤ a ^ pe * P.real {g | a ^ pe ≤ boxMax r' (v0 P) L 0 g ^ pe} := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left hmono hap.le
      _ ≤ ∫ g, boxMax r' (v0 P) L 0 g ^ pe ∂P := hmk
      _ ≤ nbox L (rad α r') * ∫ f, boxMax r' (v0 P) (rad α r') 0 f ^ pe ∂P := hbm.2
      _ ≤ nbox L (rad α r') * Mu α K r' ^ pe := mul_le_mul_of_nonneg_left hX hn0
  refine h.trans (le_of_eq ?_)
  have hK : 0 < K := zero_lt_one.trans_le E.one_le
  have hd := E.root_pos
  rw [had, div_pow, mul_pow, Mu_pow, Mu_pow, div_pow, div_pow]
  generalize √(α:ℝ) = d at *
  generalize (α:ℝ) * r = x at *
  generalize (α:ℝ) * r' = y at *
  field_simp

/-- E(V_j / M_r)^80 ≤ m^{−5} for r = m t. -/
theorem winner_size (E : Triple α P ε K T) (h1 : 1 ≤ (α:ℝ) * t) (hT : (α:ℝ) * t ≤ T) (c : Bool)
    {m j : ℕ} (hm : 1 ≤ m) (hj : j < m) :
    ∫ f, (Vw t (v0 P) c m j f / Mu α K (cut t m)) ^ pe ∂P ≤ 1 / (m:ℝ) ^ 5 := by
  have hmean : ∫ f, Vw t (v0 P) c m j f ^ pe ∂P = ∫ f, Ys P t f ^ pe ∂P :=
    Vw_mean E.clocks E.pos t c hj
  have hY : ∫ f, Ys P t f ^ pe ∂P ≤ Mu α K t ^ pe := by
    refine le_trans (le_of_eq ?_) (E.sizes t h1 hT).2
    exact integral_congr_ae (ae_of_all _ fun f => by
      simp only [abs_of_nonneg (Ys_nonneg P t f)])
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hMt : 0 < Mu α K t := E.scale_pos (by linarith)
  have hMtp : 0 < Mu α K t ^ pe := pow_pos hMt _
  have hm5 : (0:ℝ) < (m:ℝ) ^ 5 := by positivity
  have e : (fun f => (Vw t (v0 P) c m j f / Mu α K (cut t m)) ^ pe) =
      fun f => Vw t (v0 P) c m j f ^ pe / Mu α K (cut t m) ^ pe := by
    funext f; rw [div_pow]
  rw [e, integral_div, hmean, Mu_cut, div_le_div_iff₀ (by positivity) hm5]
  calc (∫ f, Ys P t f ^ pe ∂P) * (m:ℝ) ^ 5 ≤ Mu α K t ^ pe * (m:ℝ) ^ 5 := by gcongr
    _ = 1 * ((m:ℝ) ^ 5 * Mu α K t ^ pe) := by ring

end Prob

end TetrominoDeposition.Mix.Edge
