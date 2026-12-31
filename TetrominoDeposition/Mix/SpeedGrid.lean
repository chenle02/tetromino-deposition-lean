/-
Le Chen. `UniformGrid` from `UniformJoin` (part A). Book, Step 2 of L:power-join-deficit. The
sites are the library's (Cell/ExtensionGrid*), read at v = X.speed.
-/
module

public import TetrominoDeposition.Mix.JoinTarget
public import TetrominoDeposition.Mix.SpeedTarget
public import TetrominoDeposition.Mix.ScoreSticky
public import TetrominoDeposition.Cell.ExtensionGridClosure

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Mix

open Ages Cell Cell.Chord Graphical

universe v

/-- The cutoff of the geometry holds from one time for all speeds with the same bounds. -/
lemma uniform_cutoff (G b R : ℝ) : ∀ᶠ T : ℝ in atTop, ∀ (v : ℝ → ℝ) (a : ℝ),
    v 0 ≤ G → a ≤ b → |leftRate v a| ≤ 1 → RangeCutoff v a R T := by
  filter_upwards [eventually_ge_atTop (1:ℝ),tp_absorb (by norm_num : (1000:ℝ) < 1002) 2,
    eventually_ge_atTop (R^((12020:ℝ))),
    tp_grows (by norm_num : (0:ℝ) < 1/2) R,
    tp_grows (by norm_num : (0:ℝ) < 480) b,
    tp_grows (by norm_num : (0:ℝ) < 248) (G+b),
    eventually_ge_atTop (R^8*6+2)] with T ht h₁ h₂ h₃ h₄ h₅ h₆
  intro v a hv ha hr
  rw [show tp T 1000 = T by norm_num [tp]] at h₁
  rw [tp,show ((1:ℝ)/2)/1000 = 1/2000 by norm_num] at h₃
  refine ⟨ht,h₁,h₂,h₃,ha.trans h₄,by linarith,?_⟩
  have hR : 0 ≤ R^8 := by positivity
  have hT := zero_le_one.trans ht
  have h7 : R^8*((4*|leftRate v a|+2)*T) ≤ R^8*(6*T) := by gcongr; linarith
  nlinarith [mul_le_mul_of_nonneg_right h₆ hT]

lemma margin_rate {S : Type*} [MeasurableSpace S] {X : Diagram S} {b a : ℝ} (hb : 0 < b)
    (ha : Margin X b a) : 0 < a ∧ |leftRate X.speed a| ≤ 1 := by
  obtain ⟨hv,-,hs,-⟩ := sticky_speed X
  have h0 : 0 < a := (inv_pos.mpr hb).trans_le ha.1
  have h1 := left_support hv a (-a)
  rw [(hs a).1] at h1
  refine ⟨h0,abs_le.mpr ⟨?_,ha.2.2.1.le⟩⟩
  have : 0 ≤ leftRate X.speed a := by
    by_contra! hn
    nlinarith [mul_neg_of_neg_of_pos hn h0]
  linarith

theorem grid_of_join (hj : UniformJoin.{v}) : UniformGrid.{v} := by
  intro b hb
  have hb0 := zero_lt_one.trans_le hb
  obtain ⟨C,hC,hj⟩ := hj b hb
  have hC0 := zero_lt_one.trans_le hC
  refine ⟨8*C,by linarith,fun η hη h₁ => ?_⟩
  obtain ⟨H₀,hH₀⟩ := eventually_atTop.mp (ExtensionGrid.period η)
  refine ⟨H₀,fun H hHH => ?_⟩
  have hH := hH₀ H hHH
  have h₀ : 204000 ≤ (H:ℝ) := by linarith only [hH.1]
  have hq : 8 ≤ momentOrder H := (moment_large (K:=1) (ζ:=1) h₀).1
  obtain ⟨T₁,hT₁,hj⟩ := hj (momentOrder H) hq
  let G := 1 + 8 * (Real.exp 1 + 1)
  obtain ⟨T₂,hT₂⟩ := eventually_atTop.mp ((uniform_cutoff G b (periodRatio H)).and
    ((tp_grows (by norm_num : (0:ℝ) < 110) (1/η)).and
      ((tp_grows (by norm_num : (0:ℝ) < 499) (8*b)).and
        (tp_absorb (by norm_num : (505:ℝ) < 510) 8))))
  refine ⟨max T₁ T₂,hT₁.trans (le_max_left _ _),?_⟩
  intro S _ X a ha T hT K ζ hz hz' h q hK u ν hu hn s Z W
  obtain ⟨ht,hg1,hg2,hg3⟩ := hT₂ T ((le_max_right _ _).trans hT)
  obtain ⟨hv,-,hsym,h0⟩ := sticky_speed X
  have he := fun y => (hsym y).1
  have ht := ht X.speed a h0 ha.2.1 (margin_rate hb0 ha).2
  have ho := range_order hH.1 hK.1 hz hz'
  have hd : tp T 890 ≤ η*T := by
    have hr : tp T 890 * tp T 110 = T := by rw [tp_mul ht.time]; norm_num [tp]
    have hv := mul_le_mul_of_nonneg_left ((div_le_iff₀ hη).mp hg1) (tp_pos ht.time 890).le
    linarith only [hv,congrArg (fun x : ℝ => x*η) hr]
  obtain ⟨hρ,hl,hh,z,hy⟩ := ExtensionGrid.geometry (ν:=ν) (L:=s) hv he hH.1 hH.2 hη h₁
    rfl ht (le_trans (by linarith [ha.2.1]) hg2) hK.1 hz hz' hu
  obtain ⟨h₄,h₅,h₆⟩ := ExtensionGrid.short_time ht.time hd h₁ (rfl : s = η*T)
  refine ⟨z,?_⟩
  intro y x
  obtain ⟨i,hi,hi'⟩ := hy x
  have hdiv : 8/η ≤ 8*C/η := div_le_div_of_nonneg_right (by linarith) hη.le
  refine ⟨i,hi.trans (mul_le_mul_of_nonneg_right hdiv ?_),hi',?_⟩
  · have hD : 0 < W T := scale_width_pos ho.valid hv he hu.1 ht.time (le_refl 1)
    positivity
  intro k hk hk'
  have hk0 := zero_lt_one.trans_le hk
  have hZ : 0 < Z := (tp_pos ht.time 499).trans_le hl
  obtain ⟨h₉,_,h₁₁,h₁₂,h₁₃⟩ := ExtensionGrid.prescribed_range ht.time hl hh hk hk'
  have hkZ : 0 < k*Z := by positivity
  let e := 8*k*Z
  have hle : k*Z ≤ e := by simp only [e]; nlinarith
  have hup : e ≤ T^((51:ℝ)/100) := by
    have h1 := mul_le_mul hk' hh hZ.le (tp_pos ht.time 3).le
    have h2 : tp T 3 * tp T 502 = tp T 505 := by rw [tp_mul ht.time]; norm_num
    have h3 : tp T 510 = T^((51:ℝ)/100) := by unfold tp; norm_num
    have h4 : k*Z ≤ tp T 505 := h1.trans_eq h2
    rw [← h3]
    simp only [e]
    linarith
  obtain ⟨hm,hP⟩ := hj S X a ha T ((le_max_left _ _).trans hT) h ho.valid ho.tau ho.piece hK
    0 s u e Z le_rfl hu.1 (by simpa using hρ) h₄ h₅ (h₉.trans hle) hup h₁₁ h₁₂
    (h₁₃.trans (mul_le_mul_of_nonneg_left hle (by have := ht.time; positivity))) x (y i) hi'
  have hlev : bestValue X.speed a s ((x:ℝ)-y i) - 8*C*(k*Z) =
      bestValue X.speed a s ((x:ℝ)-y i) - C*e := by simp only [e]; ring
  rw [hlev]
  refine ⟨hm,hP.trans ?_⟩
  obtain ⟨hn0,hn1⟩ := ExtensionGrid.expense ho hv he hu.1 h₆ (show 1 ≤ 8*k by linarith)
  have hpow : (8*k)^(-1+h.ε) ≤ k^(-1+h.ε) :=
    Real.rpow_le_rpow_of_nonpos hk0 (by linarith)
      (by linarith only [ho.valid.room,ho.valid.hδ])
  have hcore : envelope h X.speed a u s e / e * (1+Z/e)^(h.τ+h.ε) ≤ 2*k^(-1+h.ε) := by
    have hx : 513000 * (envelope h X.speed a u s e / e * (1+Z/e)^(h.τ+h.ε)) ≤
        1026000*(8*k)^(-1+h.ε) := by
      refine le_trans (le_of_eq ?_) hn1
      unfold pieceBound
      ring
    linarith
  have hcore0 : 0 ≤ envelope h X.speed a u s e / e * (1+Z/e)^(h.τ+h.ε) := by
    refine nonneg_of_mul_nonneg_right (a := (513000:ℝ)) (le_trans hn0 (le_of_eq ?_)) (by norm_num)
    unfold pieceBound
    ring
  have hkp : 0 < k^(-1+h.ε) := Real.rpow_pos_of_pos hk0 _
  refine add_le_add_left ?_ _
  refine mul_le_mul (by linarith) (Real.rpow_le_rpow ?_ ?_ (by linarith : 0 ≤ q)) ?_ (by linarith)
  · rw [mul_assoc]; positivity
  · rw [mul_assoc]
    nlinarith [mul_le_mul_of_nonneg_left hcore hC0.le,mul_pos hC0 hkp]
  · refine Real.rpow_nonneg ?_ _
    rw [mul_assoc]; positivity

end TetrominoDeposition.Mix
