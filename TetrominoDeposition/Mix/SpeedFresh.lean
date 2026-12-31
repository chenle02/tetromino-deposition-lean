/-
Le Chen. Fresh clocks after age d, in sticky units, and the cost of a lossy connection. Book,
E:power-extension. The scores are centred, so on the failure event the first piece is compared
with the mean m instead of zero. That costs a factor two and no term in x.
-/
module

public import TetrominoDeposition.Mix.SpeedMean
public import TetrominoDeposition.Mix.SpeedGrid
public import TetrominoDeposition.Cell.FreshExtensionClosure
public import TetrominoDeposition.Ages.SlabCut

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Mix

open Ages Cell Cell.Chord Cell.FreshExtension Graphical

/-- If F is at least U up to a loss with the tail of `LossTail`, then U is close to any m that
is close to F in mean. -/
lemma fresh_cost {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Ω → ℝ} {U L R : ℝ} (m : ℝ) (h : LossTail P F U L R) (hL : 0 < L) (hr : start ≤ R)
    (hi : Integrable F P) :
    U ≤ m + 220*start*L + 4*∫ ω, |F ω-m| ∂P := by
  have hp : 0 < start := by linarith only [start_large]
  have hr' := hp.trans_le hr
  let Y := fun ω => capped U L R (F ω)
  have hy : AEMeasurable Y P :=
    aemeasurable_const.inf (aemeasurable_const.sup (aemeasurable_const.sub hi.aemeasurable))
  have hn : ∀ ω, 0 ≤ Y ω := fun _ => le_min (by positivity) (le_max_left _ _)
  obtain ⟨hi',hc⟩ := layer_moment hy hn measureReal_le_one
    (by positivity : 0 < 55*start*L) (fun _ ht => layers h hL ht)
  obtain ⟨E,he,hb,hE⟩ := h R hr le_rfl
  have hhalf : P.real E ≤ 1/2 := by
    refine hb.trans ?_
    have h2 : (2:ℝ) ≤ R := by linarith only [hr,start_large]
    refine (Real.rpow_le_rpow_of_exponent_le (by linarith)
      (by norm_num : (-1000:ℝ) ≤ -1)).trans ?_
    rw [Real.rpow_neg_one,one_div]
    exact inv_anti₀ two_pos h2
  let v := max 0 (U-m)
  have hv : 0 ≤ v := le_max_left _ _
  have ha : Integrable (fun ω => |F ω-m|) P := (hi.sub (integrable_const m)).abs
  have hj : Integrable (E.indicator fun _ => v) P := (integrable_const _).indicator₀ he
  have hd : ∀ᵐ ω ∂P, U-m ≤ 2*|F ω-m| + Y ω + E.indicator (fun _ => v) ω := by
    filter_upwards [hE] with ω hm
    have h1 := le_abs_self (F ω-m)
    have h2 := abs_nonneg (F ω-m)
    by_cases ho : ω ∈ E
    · rw [indicator_of_mem ho]
      linarith [hn ω,le_max_right 0 (U-m)]
    rw [indicator_of_notMem ho,add_zero]
    have h3 : U-F ω ≤ Y ω := le_min (hm ho) (le_max_right _ _)
    linarith
  have hh := integral_mono_ae (integrable_const (U-m)) (((ha.const_mul 2).add hi').add hj) hd
  rw [integral_const,probReal_univ,one_smul,integral_add' ((ha.const_mul 2).add hi') hj,
    integral_add' (ha.const_mul 2) hi',integral_const_mul,integral_indicator₀ he,
    setIntegral_const,smul_eq_mul] at hh
  have h4 : P.real E*v ≤ 1/2*v := mul_le_mul_of_nonneg_right hhalf hv
  have h5 : 0 ≤ ∫ ω, |F ω-m| ∂P := integral_nonneg fun _ => abs_nonneg _
  have h6 : 0 < start*L := by positivity
  rcases le_total U m with hU|hU
  · linarith
  · have h7 : v = U-m := max_eq_right (by linarith)
    rw [h7] at h4 hh
    linarith only [hh,hc,h4]

/-- `Cell.FreshExtension.decay` with a constant C from the grid. -/
lemma fresh_decay {C q ε k X : ℝ} (hC : 1 ≤ C) (hx : 1 ≤ X) (he : ε ≤ 1/2) (hq : 8000 ≤ q)
    (hk : (2*C)^4 ≤ k) (hx' : k ≤ X^((3:ℝ)/1000)) :
    C*(C*k^(-1+ε))^q + X^(-10*q) ≤ k^(-1000:ℝ) := by
  have h2 : 1 ≤ 2*C := by linarith
  have hk' : 2*C ≤ k := (le_self_pow₀ h2 (by decide)).trans hk
  have h₁ : 1 ≤ k := by linarith
  have hp := zero_lt_one.trans_le h₁
  have hh : C ≤ k^((1:ℝ)/4) := by
    refine le_trans (b:=((2*C)^4)^((1:ℝ)/4)) ?_
      (Real.rpow_le_rpow (by positivity) hk (by norm_num))
    rw [← Real.rpow_natCast_mul (by positivity)]
    norm_num
    linarith
  have hb : (C*k^(-1+ε))^q ≤ k^(-2000:ℝ) := by
    have hs : C*k^(-1+ε) ≤ k^(-(1:ℝ)/4) := by
      refine (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ k^(-1+ε))).trans ?_
      rw [← Real.rpow_add hp]
      exact Real.rpow_le_rpow_of_exponent_le h₁ (by linarith)
    refine (Real.rpow_le_rpow (by positivity) hs (by linarith : 0 ≤ q)).trans ?_
    rw [← Real.rpow_mul hp.le]
    exact Real.rpow_le_rpow_of_exponent_le h₁ (by linarith)
  have hl : X^(-10*q) ≤ k^(-2000:ℝ) := by
    refine le_trans ?_ (Real.rpow_le_rpow_of_nonpos hp hx' (by norm_num : (-2000:ℝ) ≤ 0))
    rw [← Real.rpow_mul (zero_le_one.trans hx)]
    exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  calc
    _ ≤ (C+1)*k^(-2000:ℝ) := by
      linarith only [mul_le_mul_of_nonneg_left hb (zero_le_one.trans hC),hl]
    _ ≤ k^((1:ℝ))*k^(-2000:ℝ) := by rw [Real.rpow_one]; gcongr; linarith
    _ ≤ _ := by rw [← Real.rpow_add hp]; exact Real.rpow_le_rpow_of_exponent_le h₁ (by norm_num)

/-- `Cell.FreshExtension.append` for a path instead of a member of the weights. -/
lemma append_leg {f z : Film} {x y : ℤ} {d s : Time} {w p : ℝ} (hf : readyFilm f)
    (hz : readyFilm z) (ha : readyFilm (attachFilm d f z))
    (hl : leg (frames z) z.val.2 0 s x y w p) :
    FreshExtension.gain w x d f + p ≤ FreshExtension.gain w y (d+s) (attachFilm d f z) := by
  rw [FreshExtension.gain_eq,FreshExtension.gain_eq]
  have hw := winning_leg hf.1 hf.2 f.val.2 (initialWindow d) x .output w
  have h₁ := (cross_early (t:=d) hf).mpr hw
  have h₂ := (cross_early hz).mpr hl
  rw [← early_attach d f z] at h₁
  have h₃ := cross_join (s:=s) ha h₁ (by rw [excerpt,late_attach]; exact h₂)
  exact ((cross_early ha).mp h₃).to_output (v:=initialWindow (d+s)) ha.1 ha.2

lemma score_gain {X : Diagram Film} (hN : X.N = frames) (hB : X.B = flags) (s u : ℝ) (y : ℤ)
    (f : Film) : X.score 0 s u y f =
      X.d*FreshExtension.gain (u/X.d) y (X.physical s) f - X.drift*s := by
  rw [score_zero,hN,hB]
  rfl

/-- A path over fresh clocks extends the first piece. -/
lemma fresh_append {X : Diagram Film} (hN : X.N = frames) (hB : X.B = flags) {f z : Film}
    {x y : ℤ} {d s u q : ℝ} (hd : 0 ≤ d) (hs : 0 ≤ s) (hf : readyFilm f) (hz : readyFilm z)
    (ha : readyFilm (attachFilm (X.physical d) f z)) (hq : X.HasScore 0 s 0 x y z q) :
    X.score 0 d u x f + q + u*((x:ℝ)-y) ≤
      X.score 0 (d+s) u y (attachFilm (X.physical d) f z) := by
  obtain ⟨k,hk,rfl⟩ := hq
  have h0 : X.physical 0 = 0 := by simp [Diagram.physical]
  have h1 : (X.slab 0 s).val.1 = 0 := by rw [Diagram.slab_start,h0]
  have h2 : (X.slab 0 s).val.2 = X.physical s := by
    rw [Diagram.slab_finish X le_rfl hs,zero_add]
  rw [h1,h2,hN,hB,show marks (flags z) = z.val.2 from (funext z.property.2).symm] at hk
  have hl : leg (frames z) z.val.2 0 (X.physical s) x y (u/X.d) (k+(u/X.d)*((x:ℝ)-y)) :=
    ⟨k,hk.ge,rfl⟩
  have h := mul_le_mul_of_nonneg_left (append_leg hf hz ha hl) X.d_pos.le
  rw [score_gain hN hB,score_gain hN hB,Diagram.physical_add X hd hs]
  have e : X.d*((u/X.d)*((x:ℝ)-y)) = u*((x:ℝ)-y) := by
    rw [← mul_assoc,mul_div_cancel₀ _ X.d_pos.ne']
  rw [mul_add,mul_add,e] at h
  linarith

/-- The converse of `fourth_norm`. -/
lemma fourth_back {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {F : Ω → ℝ} {B : ℝ}
    (hF : MemLp F 4 P) (hb : (eLpNorm F 4 P).toReal ≤ B) :
    Integrable (fun ω => F ω^4) P ∧ (∫ ω, F ω^4 ∂P) ≤ B^4 := by
  have e : (fun ω => ‖F ω‖^((4:ENNReal).toReal)) = fun ω => F ω^4 := by
    funext ω
    rw [show (4:ENNReal).toReal = ((4:ℕ):ℝ) by norm_num,Real.rpow_natCast,Real.norm_eq_abs]
    exact Even.pow_abs (by decide) _
  have hi : Integrable (fun ω => F ω^4) P := by
    rw [← e]
    exact hF.integrable_norm_rpow (by norm_num) (by norm_num)
  refine ⟨hi,?_⟩
  have hn : 0 ≤ ∫ ω, F ω^4 ∂P := integral_nonneg fun ω => by positivity
  rw [hF.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),e,
    ENNReal.toReal_ofReal (by positivity),
    show (4:ENNReal).toReal⁻¹ = (((4:ℕ):ℝ))⁻¹ by norm_num] at hb
  calc
    _ = ((∫ ω, F ω^4 ∂P)^((((4:ℕ):ℝ))⁻¹))^4 := (Real.rpow_inv_natCast_pow hn (by decide)).symm
    _ ≤ B^4 := pow_le_pow_left₀ (by positivity) hb 4

end TetrominoDeposition.Mix
