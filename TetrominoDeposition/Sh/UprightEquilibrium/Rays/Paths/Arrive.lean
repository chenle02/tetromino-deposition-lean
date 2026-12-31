/- Le Chen. I2, L:sh-i2. Adapted from Sh/Rays/Paths/Arrive for move reward 3/4. -/
module

public import TetrominoDeposition.Sh.UprightEquilibrium.Rays.Tails.Lower
public import TetrominoDeposition.Speed.RaysPaths.Boxes

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Upright.Equilibrium.Rays.Strip

open Graphical Cell

open Tail
open Mix.ZeroTails (rew dis rew_add dis_add level level_lt first first_exists first_disjoint)
open Mix.ZeroTails (scale_double scale_le growth_nonneg)
open Speed.RaysPaths (band mem_band card_band)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {g : ℝ → ℝ} {b ν η B : ℝ}

/-- In a window of length κ L, paths join all outputs of a band of width L to its centre. -/
theorem link (h : Clocks P N) : ∃ κ : ℕ, 1 ≤ κ ∧ ∀ L : ℕ, 1 ≤ L → ∀ (a : Time) (z : ℤ),
    P {ω | ¬ ∀ w ∈ band z L, ∃ q, Hop (N ω) a (a + (κ * L : ℕ)) w z q} ≤ ENNReal.ofReal (1 / 8) := by
  have hc := Anchor.full_marked h
  obtain ⟨d,hd,conn⟩ := Cell.connection_bound (Cell.cell_inputs hc) (Cell.cell_interacts (by simp))
  obtain ⟨κ,hκ⟩ := exists_nat_gt (8 / d + 8)
  have h8 : 0 < 8 / d := by positivity
  have hκ8 : (8 : ℝ) ≤ κ := by linarith
  have hκd : 8 ≤ d * κ := by
    have : 8 / d < κ := by linarith
    rw [div_lt_iff₀ hd] at this; linarith
  refine ⟨κ,by exact_mod_cast (by linarith : (1 : ℝ) ≤ κ),fun L hL a z => ?_⟩
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  set k : ℕ := κ * L with hk
  have kr : (k : ℝ) = κ * L := by rw [hk]; push_cast; ring
  have kd : 8 * (L : ℝ) ≤ d * k := by
    rw [kr, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hκd (by linarith)
  have card : ((band z L).card : ℝ) ≤ Real.exp (2 * L) := by
    rw [card_band]; push_cast; exact Real.add_one_le_exp _
  have small : Real.exp (-5) ≤ 1 / 48 := by
    rw [Real.exp_neg, ← one_div]
    refine one_div_le_one_div_of_le (by norm_num) ?_
    have e : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_natCast_mul]; norm_num
    have := Real.exp_one_gt_d9
    rw [e]
    calc (48 : ℝ) ≤ 2.7 ^ 5 := by norm_num
      _ ≤ _ := by gcongr; linarith
  let E₁ : Set Ω := ⋃ w ∈ band z L,
    {ω | Cell.passage (N ω) (Cell.marks full) a (a + k) z w < 0}
  have p₁ : P.real E₁ ≤ 1 / 16 := by
    calc _ ≤ ∑ w ∈ band z L,
            P.real {ω | Cell.passage (N ω) (Cell.marks full) a (a + k) z w < 0} :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ w ∈ band z L, Real.exp (-(7 * L)) := by
        refine Finset.sum_le_sum fun w hw => (conn a k z w).trans (Real.exp_le_exp.mpr ?_)
        have := mem_band.mp hw
        rw [abs_sub_comm] at this
        push_cast
        linarith
      _ = (band z L).card * Real.exp (-(7 * L)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Real.exp (2 * L) * Real.exp (-(7 * L)) := by gcongr
      _ ≤ Real.exp (-5) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
      _ ≤ _ := small.trans (by norm_num)
  rw [← ofReal_measureReal (measure_ne_top P _)]
  refine ENNReal.ofReal_le_ofReal ((measureReal_mono ?_ (measure_ne_top P E₁)).trans (p₁.trans (by norm_num)))
  intro ω bad
  by_contra ok
  exact bad fun w hw => hop_passage fun h => ok (mem_iUnion₂.mpr ⟨w,hw,h⟩)

omit [IsProbabilityMeasure P] in
/-- The scale at 2T is small against T. -/
lemma scale_small (F : Facts g P N b ν η B) (C : ℝ) (hC : 0 ≤ C) :
    ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ T, T₀ ≤ T → C * scale P N b (2 * T) ≤ T := by
  have hB := growth_nonneg F.growth
  obtain ⟨T₀,h⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop (show (0 : ℝ) < 3 / 8 by norm_num)).eventually_ge_atTop
      (2 * C * (1 + B)))
  refine ⟨max T₀ 1,le_max_right _ _,fun T hT => ?_⟩
  have hT1 : 1 ≤ T := (le_max_right _ _).trans hT
  have hT0 : 0 < T := by linarith
  have s₁ : scale P N b (2 * T) ≤ 2 * scale P N b T := scale_double F.growth hT1
  have s₂ : scale P N b T ≤ (1 + B) * T ^ ((5 : ℝ) / 8) := scale_le F.growth hT1
  calc _ ≤ C * (2 * ((1 + B) * T ^ ((5 : ℝ) / 8))) := by gcongr; linarith
    _ = 2 * C * (1 + B) * T ^ ((5 : ℝ) / 8) := by ring
    _ ≤ T ^ ((3 : ℝ) / 8) * T ^ ((5 : ℝ) / 8) := by
      gcongr; exact h T ((le_max_left _ _).trans hT)
    _ = T := by rw [← Real.rpow_add hT0]; norm_num

/-- **A fresh path to a given site.** -/
theorem arrive (F : Facts g P N b ν η B) : ∃ K T₀ : ℝ, 0 < K ∧ 1 ≤ T₀ ∧ ∀ T, T₀ ≤ T →
    ∃ k : ℕ, (k : ℝ) ≤ T ∧ (1 + |ν|) * k ≤ K * scale P N b (2 * T) ∧
      ∀ a t : Time, a ≤ t → (t : ℝ) ≤ T → ∀ y z : ℤ, |dis ν a t y z| ≤ 1 →
        ENNReal.ofReal (1 / 4) ≤ P (reach N a (t + k) y z
          (level g b a (t + k) y z (-(K * scale P N b (2 * T))))) := by
  obtain ⟨κ,hκ1,join⟩ := link F.clocks
  obtain ⟨K₁,T₁,hK₁,hT₁,fall⟩ := fall_half F
  obtain ⟨A,M,T₂,hA,hM,hT₂,up⟩ := upper_tail F
  have hη := F.pos
  have hη1 := F.small
  have hκ : (1 : ℝ) ≤ κ := by exact_mod_cast hκ1
  set u := A + 8 with hu
  set V := 2 * (K₁ + u * M) / η + 1 with hV
  have hV1 : 1 ≤ V := by
    have : 0 ≤ 2 * (K₁ + u * M) / η := by positivity
    linarith
  have hVη : η / 2 * (V - 1) = K₁ + u * M := by rw [hV]; field_simp; ring
  set Q := |g b| + (1 + |ν|) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  obtain ⟨T₃,hT₃,sm⟩ := scale_small F (κ * (V + 1)) (by positivity)
  refine ⟨K₁ + κ * (V + 1) * Q + |b| * (V + 1),max (max T₁ T₂) T₃,by positivity,
    hT₃.trans (le_max_right _ _),fun T hT => ?_⟩
  have hT1 : 1 ≤ T := hT₃.trans ((le_max_right _ _).trans hT)
  have h2T : T ≤ 2 * T := by linarith
  have g₁ : T₁ ≤ 2 * T := ((le_max_left _ _).trans ((le_max_left _ _).trans hT)).trans h2T
  have g₂ : T₂ ≤ 2 * T := ((le_max_right _ _).trans ((le_max_left _ _).trans hT)).trans h2T
  have hD := F.scale_pos (hT1.trans h2T)
  have sm := sm T ((le_max_right _ _).trans hT)
  set D := scale P N b (2 * T) with hDd
  have hD0 : 0 < D := by linarith
  set L : ℕ := ⌈V * D⌉₊ with hL
  have L₁ : V * D ≤ L := Nat.le_ceil _
  have L₂ : (L : ℝ) ≤ (V + 1) * D := by
    have := Nat.ceil_lt_add_one (show 0 ≤ V * D by positivity)
    rw [← hL] at this; linarith
  have VD : 1 ≤ V * D := one_le_mul_of_one_le_of_one_le hV1 hD
  have hL1 : 1 ≤ L := by exact_mod_cast VD.trans L₁
  have kr : ((κ * L : ℕ) : ℝ) = κ * L := by push_cast; ring
  have k₁ : ((κ * L : ℕ) : ℝ) ≤ κ * (V + 1) * D := by rw [kr, mul_assoc]; gcongr
  have k0 : (0 : ℝ) ≤ (κ * L : ℕ) := Nat.cast_nonneg _
  have kQ : ((κ * L : ℕ) : ℝ) * Q ≤ κ * (V + 1) * Q * D := by
    calc _ ≤ κ * (V + 1) * D * Q := by gcongr
      _ = _ := by ring
  have bL : |b| * L ≤ |b| * (V + 1) * D := by rw [mul_assoc]; gcongr
  refine ⟨κ * L,k₁.trans sm,?_,fun a t hat ht y z hz => ?_⟩
  · have : 0 ≤ ((κ * L : ℕ) : ℝ) * (|g b|) := by positivity
    have h' : 0 ≤ |b| * (L : ℝ) := by positivity
    have h'' : 0 ≤ K₁ * D := by positivity
    rw [hQ] at kQ ⊢
    linarith
  set k : ℕ := κ * L with hk
  have hak : a ≤ a + (k : Time) := le_self_add
  have hakt : a + (k : Time) ≤ t + k := add_le_add_left hat _
  have hT' : ((t + k : Time) : ℝ) ≤ 2 * T := by
    have := k₁.trans sm
    push_cast; linarith
  -- the three bad events
  let S₁ : Set Ω := stuck g b N (a + k) (t + k) y (K₁ * D)
  let S₂ : Set Ω := over g b ν η N (t + k) y (M * D) (u * (M * D))
  let S₃ : Set Ω := {ω | ¬ ∀ w ∈ band z L, ∃ q, Hop (N ω) a (a + (k : ℕ)) w z q}
  have hMD : 0 < M * D := by positivity
  have p₁ : P S₁ ≤ ENNReal.ofReal (1 / 2) := by
    have := fall (2 * T) g₁ (fun i => if i = 0 then a + k else t + k)
      (monotone_nat_of_le_succ fun i => by rcases i with _ | i <;> simp [hat])
      1 (by simpa using hT') y
    simp only [Finset.range_one, Finset.sum_singleton, first, one_ne_zero, ↓reduceIte] at this
    have e : (⋃ k', ⋃ _ : 0 < k' ∧ k' < 1, stuck g b N (if k' = 0 then a + (k : Time) else t + k)
        (t + k) y (K₁ * scale P N b (2 * T))) = ∅ := by
      simp only [iUnion_eq_empty]; intro i hi; omega
    rw [e, sdiff_empty] at this
    refine this.trans_eq ?_
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  have p₂ : P S₂ ≤ ENNReal.ofReal (1 / 8) := by
    refine (up (2 * T) g₂ (t + k) hT' y (u * (M * D))).trans (ENNReal.ofReal_le_ofReal ?_)
    change Real.exp (A - u * (M * D) / (M * D)) ≤ _
    rw [mul_div_cancel_right₀ _ hMD.ne', show A - u = -8 by rw [hu]; ring, Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (8 : ℝ)])
  have p₃ : P S₃ ≤ ENNReal.ofReal (1 / 8) := join L hL1 a z
  set G := reach N a (t + k) y z (level g b a (t + k) y z
    (-((K₁ + κ * (V + 1) * Q + |b| * (V + 1)) * D))) with hG
  have cover : ∀ᵐ ω ∂P, ω ∈ G ∪ (S₁ ∪ S₂ ∪ S₃) := by
    filter_upwards [F.fine] with ω hω
    by_contra bad
    simp only [mem_union, not_or] at bad
    obtain ⟨b₀,⟨b₁,b₂⟩,b₃⟩ := bad
    have b₁ := mt (mem_stuck hω hakt).mpr b₁
    push Not at b₁
    obtain ⟨x,q₁,hx,r₁⟩ := b₁
    have r₂ : rew g b (a + k) (t + k) y x q₁ + η / 2 * |dis ν (a + k) (t + k) y x| ≤
        u * (M * D) := by
      by_contra c
      exact b₂ ⟨y,⟨le_rfl,by linarith⟩,a + k,hakt,x,q₁,hx,not_le.mp c⟩
    have d₁ : |dis ν (a + k) (t + k) y x| ≤ (V - 1) * D := by
      have : η / 2 * |dis ν (a + k) (t + k) y x| ≤ η / 2 * ((V - 1) * D) := by
        rw [← mul_assoc, hVη]; linarith
      exact le_of_mul_le_mul_left this (by linarith)
    have xz : |(x : ℝ) - z| ≤ L := by
      have e : (x : ℝ) - z = dis ν (a + k) (t + k) y x - dis ν a t y z := by
        simp only [dis]; push_cast; ring
      rw [e]
      refine (abs_sub _ _).trans ?_
      linarith
    obtain ⟨q₂,hz₂⟩ := not_not.mp b₃ x (mem_band.mpr xz)
    refine b₀ ((mem_reach hω (hak.trans hakt)).mpr ⟨q₁ + q₂,?_,hx.join hz₂ hak hakt⟩)
    rw [rew_add g b a (a + k) (t + k) y x z]
    have e₂ : rew g b a (a + k) x z q₂ = q₂ + b * ((z : ℝ) - x) - k * g b := by
      simp only [rew]; push_cast; ring
    have s₁ : -(|b| * L) ≤ b * ((z : ℝ) - x) := by
      refine le_trans (neg_le_neg ?_) (neg_abs_le _)
      rw [abs_mul, abs_sub_comm]; gcongr
    have s₂ : (k : ℝ) * g b ≤ k * |g b| := by gcongr; exact le_abs_self _
    have s₃ := hz₂.nonneg
    have s₄ : 0 ≤ (k : ℝ) * (1 + |ν|) := by positivity
    rw [e₂]
    rw [hQ] at kQ ⊢
    linarith
  have one : 1 ≤ P G + ENNReal.ofReal (3 / 4) := by
    calc 1 = P univ := measure_univ.symm
      _ ≤ P (G ∪ (S₁ ∪ S₂ ∪ S₃)) := measure_mono_ae (cover.mono fun ω h _ => h)
      _ ≤ P G + (P S₁ + P S₂ + P S₃) := (measure_union_le _ _).trans (by
        gcongr; exact (measure_union_le _ _).trans (by gcongr; exact measure_union_le _ _))
      _ ≤ P G + (ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 8) + ENNReal.ofReal (1 / 8)) := by
        gcongr
      _ = _ := by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
          ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num
  have f := measure_ne_top P G
  rw [ENNReal.ofReal_le_iff_le_toReal f]
  have := ENNReal.toReal_mono (by finiteness) one
  rw [ENNReal.toReal_add f (by finiteness), ENNReal.toReal_ofReal (by norm_num),
    ENNReal.toReal_one] at this
  linarith

end TetrominoDeposition.Sh.Upright.Equilibrium.Rays.Strip
