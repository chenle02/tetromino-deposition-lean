/-
Le Chen. The scale choices for splitting two arcs, conditional on the ratio hypotheses. Book,
Chapter 17.
-/
module

public import TetrominoDeposition.Ring.Balance.Rounding
public import TetrominoDeposition.Ring.Balance.Levels
public import TetrominoDeposition.Ring.Balance.Geometry
public import TetrominoDeposition.Ring.Balance.ReturnScale
public import TetrominoDeposition.Ring.Balance.Scale

@[expose] public section
noncomputable section

open Filter
open scoped Topology

namespace TetrominoDeposition.Ring

open Balance

/-- E:rc-balance, including the rounded arc and level requirements.
This uses only the two ratio conditions of ConditionalArray. -/
theorem balance : Balance := by
  intro B t₀ a b R hf _ _ hb H D δ M K₀ C U K hδ _ _ hC hU hK
  -- All requirements on x = √ρ are independent of the width.
  obtain ⟨X, hX⟩ := eventually_atTop.mp
    ((eventually_ge_atTop (64 : ℝ)).and ((eventually_ge_atTop (2*D)).and
      ((eventually_ge_atTop (64*U)).and ((eventually_gt_atTop (2*U/δ)).and
      ((eventually_ge_atTop (24*(4*K+4*K₀+M))).and (level_fit hδ hK hC))))))
  obtain ⟨d₀, hd₀, hD⟩ := subdivisions hf.2.1 hf.2.2.1 X
  refine ⟨d₀, hd₀, ?_⟩
  intro d hd
  have hd1 := hd₀.trans hd
  obtain ⟨L₀, hL₀, hwidth⟩ := width_cutoff hf H hd1
  -- m and ρ² are both bounded above by d.
  refine ⟨L₀, Real.exp (-(C*d*d)), by omega, Real.exp_pos _, ?_⟩
  intro L hL T ht he
  let A := Real.sqrt (L : ℝ)
  let h := T / d
  let w := B h
  let ρ := A / w
  let m := ⌈ρ ^ (3/2 : ℝ)⌉₊
  obtain ⟨hh, hH⟩ := hwidth L hL T ht he
  obtain ⟨hA, hρ, hlow, hhigh, hsq, hwρ⟩ := match_scale hf hb hd1 ht he hh
  have ha : 0 < A := (hf.2.2.2.1 T ht).trans_eq hA
  have hw : 0 < w := hf.2.2.2.1 h hh
  have hp : 0 < h := zero_lt_one.trans_le (hf.1.trans hh)
  have hρ0 : 0 ≤ ρ := zero_le_one.trans hρ
  obtain ⟨hm1, hmd, hrm, hml, hmu⟩ := rounds hρ hsq
  have hm : 1 ≤ (m : ℝ) := by exact_mod_cast hm1
  have hm0 := zero_lt_one.trans_le hm
  have hmd' : (m : ℝ) ≤ d := Nat.cast_le.mpr hmd
  have hr := le_mul_of_one_le_left hp.le hm
  have hrt : (m : ℝ)*h ≤ T := by
    have hd0 : 0 < (d : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hd1)
    exact (mul_le_mul_of_nonneg_right hmd' hp.le).trans_eq (by unfold h; field_simp)
  obtain ⟨hl, hu⟩ := paid hw ha hm0 (show ρ = A/w from rfl) hwρ hml hmu
  obtain ⟨hx, hxD, hxU, hxδ, hxK, hsteps⟩ :=
    hX (Real.sqrt ρ) (Real.le_sqrt_of_sq_le ((hD d hd).trans hlow))
  obtain ⟨hy₁, hy₂, hy₃, hy₄⟩ := return_scale hf hb hh hm hwρ
  obtain ⟨hf₁, hf₂, hf₃⟩ := radii (hL₀.trans hL) hm hw hxD hx hxU hu hy₃
  have hc := crossing hK ha hm0 hw (by linarith only [hx]) hxK hl hu
  have hu' := return_cost hw hm0 hU hδ hrm hxδ hy₄
  obtain ⟨hj, hj', hj''⟩ := hsteps A w m ρ ha hw hm0 (Real.sq_sqrt hρ0) hl hmu
  refine ⟨hA, hh, hH, hw, hf₁, hρ, hlow, hhigh, hm1, hmd, hr, hrt,
    hwρ, hl, hu, hf₂, hc, hy₁, hy₂, hf₃, hu', hj, hj', hj'', ?_⟩
  apply Real.exp_le_exp.mpr
  exact neg_le_neg (mul_le_mul (mul_le_mul_of_nonneg_left hmd' hC.le)
    hsq (sq_nonneg _) (by positivity))

end TetrominoDeposition.Ring
