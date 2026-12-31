/- Le Chen. I2, L:sh-i2. Adapted from Sh/Rays/Paths/Strip for move reward 3/4. -/
module

public import TetrominoDeposition.Sh.UprightEquilibrium.Rays.Paths.Prefix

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
open Mix.ZeroTails (scale_double)

variable {Ω : Type*} {N : Ω → Counts} {g : ℝ → ℝ} {b ν η B : ℝ}

/-- Some path from the output 0 at the age t has a high part below some real cut s. -/
def raised (g : ℝ → ℝ) (b ν η : ℝ) (N : Ω → Counts) (t : Time) (c : ℝ) : Set Ω :=
  {ω | ∃ s ≤ t, ∃ z x q₁ q₂, Hop (N ω) s t 0 z q₁ ∧ Hop (N ω) 0 s z x q₂ ∧
    c + η / 8 * |dis ν s t 0 z| < rew g b 0 s z x q₂ + η / 4 * |dis ν 0 s z x|}

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **High prefixes are rare at all real cuts.** -/
theorem raised_le (F : Facts g P N b ν η B) : ∃ C T₀ : ℝ, 0 < C ∧ 1 ≤ T₀ ∧
    ∀ t : Time, T₀ ≤ t →
      P (raised g b ν η N t (C * scale P N b (2 * t))) ≤ ENNReal.ofReal (1 / 8) := by
  obtain ⟨C,T₀,hC,hT₀,grid_le⟩ := lofty_grid F
  have hη := F.pos
  have hη1 := F.small
  set c₀ := 2 + |b| + |g b| + |ν| with hc₀
  have hc₀0 : 0 ≤ c₀ := by positivity
  refine ⟨C + c₀,T₀,by positivity,hT₀,fun t ht => ?_⟩
  have t1 : (1 : ℝ) ≤ t := hT₀.trans ht
  have hD := F.scale_pos (show (1 : ℝ) ≤ 2 * t by linarith)
  set D := scale P N b (2 * t) with hDd
  refine Mix.ZeroTails.grid_limit (H := fun R => held N t 0 R)
    (E := fun _ k => ⋃ i ∈ Finset.range (Mix.ZeroTails.cells t k + 1),
      lofty g b ν η N t (C * D) (Mix.ZeroTails.grid t k i))
    (held_mono t 0) ?_ (fun R k => ?_) (by norm_num) (fun R k => ?_) fun R => ?_
  · filter_upwards [F.fine] with ω hω _
    exact spread_exists hω.1 t 0
  · exact Finset.measurableSet_biUnion _ fun i _ => past_le F.clocks _ _ (lofty_past le_rfl _)
  · exact grid_le t ht (Mix.ZeroTails.grid t k) (Mix.ZeroTails.grid_mono t k) (Mix.ZeroTails.cells t k)
      (Mix.ZeroTails.grid_last t k).le
  · filter_upwards [F.fine] with ω hω h
    obtain ⟨⟨s,hs,z,x,q₁,q₂,hz,hx,hq⟩,hR⟩ := h
    obtain ⟨δ,hδ,qu⟩ := quiet_exists hω.1.1 t R
    obtain ⟨K,hK⟩ := Mix.ZeroTails.grid_fine t hδ
    refine ⟨K,fun k hk => ?_⟩
    obtain ⟨i,hi,h₁,h₂⟩ := Mix.ZeroTails.grid_above hs k
    have hit : Mix.ZeroTails.grid t k i ≤ t := min_le_right _ _
    obtain ⟨z',p₁,p₂,hz',hc,rfl⟩ := hz.split h₁ hit
    obtain ⟨c₁,c₂⟩ := qu s _ h₁ hit (h₂.trans (hK k hk)) z' (hR _ hit z' p₁ hz') z p₂ hc
    refine mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr (Nat.lt_succ_of_le hi),
      (mem_lofty hω).mpr ⟨z',x,p₂ + q₂,hc.join hx bot_le h₁,?_⟩⟩
    have l0 : (0 : ℝ) ≤ (Mix.ZeroTails.grid t k i : ℝ) - s := sub_nonneg.mpr (NNReal.coe_le_coe.mpr h₁)
    have l1 : (Mix.ZeroTails.grid t k i : ℝ) - s ≤ 1 := h₂.trans (Mix.ZeroTails.grid_top t k)
    have cd : |dis ν s (Mix.ZeroTails.grid t k i) z' z| ≤ 1 + |ν| := by
      refine (abs_sub _ _).trans (add_le_add c₁ ?_)
      rw [abs_mul, abs_of_nonneg l0]; exact mul_le_of_le_one_right (abs_nonneg _) l1
    have cr : -(1 + |b| + |g b|) ≤ rew g b s (Mix.ZeroTails.grid t k i) z' z p₂ := by
      have r₁ : -|b| ≤ b * ((z : ℝ) - z') := by
        refine le_trans (neg_le_neg ?_) (neg_abs_le _)
        rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) c₁
      have r₂ : ((Mix.ZeroTails.grid t k i : ℝ) - s) * g b ≤ |g b| := (le_abs_self _).trans (by
        rw [abs_mul, abs_of_nonneg l0]; exact mul_le_of_le_one_left (abs_nonneg _) l1)
      have := (abs_le.mp c₂).1
      simp only [rew]; linarith
    have t₁ := abs_sub (dis ν s t 0 z) (dis ν s (Mix.ZeroTails.grid t k i) z' z)
    have t₂ := abs_sub (dis ν 0 (Mix.ZeroTails.grid t k i) z' x) (dis ν s (Mix.ZeroTails.grid t k i) z' z)
    have e₁ : dis ν s t 0 z - dis ν s (Mix.ZeroTails.grid t k i) z' z =
        dis ν (Mix.ZeroTails.grid t k i) t 0 z' := by
      rw [dis_add ν s (Mix.ZeroTails.grid t k i) t 0 z' z]; ring
    have e₂ : dis ν 0 (Mix.ZeroTails.grid t k i) z' x - dis ν s (Mix.ZeroTails.grid t k i) z' z =
        dis ν 0 s z x := by
      rw [dis_add ν 0 s (Mix.ZeroTails.grid t k i) z' z x]; ring
    rw [e₁] at t₁
    rw [e₂] at t₂
    rw [rew_add g b 0 s (Mix.ZeroTails.grid t k i) z' z x]
    have m₁ := mul_le_mul_of_nonneg_left (t₁.trans (add_le_add_right cd _))
      (by linarith : 0 ≤ η / 8)
    have m₂ := mul_le_mul_of_nonneg_left (t₂.trans (add_le_add_right cd _))
      (by linarith : 0 ≤ η / 4)
    have m₃ : η * (1 + |ν|) ≤ 1 + |ν| := mul_le_of_le_one_left (by positivity) hη1
    have m₄ : 0 ≤ η * (1 + |ν|) := by positivity
    have m₅ : c₀ ≤ c₀ * D := le_mul_of_one_le_right hc₀0 hD
    rw [hc₀] at m₅ hq
    linarith

/-- Apply the upper tail directly to the suffix of a winner. -/
lemma suffix (F : Facts g P N b ν η B) (htail : Tails P N b ν η) :
    ∃ w T₀ : ℝ, 1 ≤ w ∧ 1 ≤ T₀ ∧ ∀ T, T₀ ≤ T → ∀ t : Time, t ≤ T →
      let D := scale P N b T
      P (Tail.over g b ν η N t (0 : ℤ) D (w * D)) ≤ ENNReal.ofReal (1/8) := by
  obtain ⟨A,c,T₀,hA,hc,hT₀,up⟩ := htail
  let w := 1 + 8*A/c
  have hw : 1 ≤ w := le_add_of_nonneg_right (by positivity)
  refine ⟨w,T₀,hw,hT₀,fun T hT t ht => ?_⟩
  intro D
  have hu := (up T hT t ht).1 (0:ℤ) w hw
  rw [F.eq] at hu
  rw [← ofReal_measureReal (measure_ne_top P _)]
  refine ENNReal.ofReal_le_ofReal ((measureReal_mono ?_ (measure_ne_top P _)).trans (hu.trans ?_))
  · rintro ω ⟨y,⟨hy,hy'⟩,a,ha,x,v,⟨cs,h⟩,h'⟩
    exact ⟨a,y,ha,hy,hy',cs,x,v,h,h'⟩
  · rw [Real.exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
    have e : c*w = c + 8*A := by unfold w; field_simp
    linarith [Real.add_one_le_exp (c*w)]

/-- **The strip.** With probability at least 1/2 one maximizing path at the slope b + θ stays within
C D(T) of the line of slope ν at every real cut. The constants are the same for all small θ. -/
theorem strip (F : Facts g P N b ν η B) (htail : Tails P N b ν η)
    (line : ∀ θ, |θ| ≤ η → g (b + θ) = g b + ν * θ) : ∃ C T₀ : ℝ, 0 < C ∧ 1 ≤ T₀ ∧
    ∀ T, T₀ ≤ T → ∀ θ, |θ| ≤ η / 4 → ∃ E : Set Ω, MeasurableSet E ∧ 1 / 2 ≤ P.real E ∧
      ∀ᵐ ω ∂P, ω ∈ E → InStrip P N (b + θ) ν T (C * scale P N b T) ω := by
  obtain ⟨C,T₁,hC,hT₁,rare⟩ := raised_le F
  obtain ⟨w,T₂,hw,hT₂,up⟩ := suffix F htail
  have hη := F.pos
  have hη1 := F.small
  set H := 96 + w + 2 * C with hH
  have hH0 : 96 ≤ H := by
    linarith
  refine ⟨8 / η * H,max T₁ T₂,by positivity,hT₁.trans (le_max_left _ _),fun T hT θ hθ => ?_⟩
  have g₁ : T₁ ≤ T := (le_max_left _ _).trans hT
  have hT1 : 1 ≤ T := hT₁.trans g₁
  have hD := F.scale_pos hT1
  have dbl : scale P N b (2 * T) ≤ 2 * scale P N b T := scale_double F.growth hT1
  set t : Time := T.toNNReal with ht
  have tT : (t : ℝ) = T := Real.coe_toNNReal T (by linarith)
  have rare := rare t (by rw [tT]; exact g₁)
  rw [tT] at rare
  set D := scale P N b T with hDd
  have hD0 : 0 < D := by linarith
  have hθη : |θ| ≤ η := by linarith
  let S₁ : Set Ω := {ω | 96 * D ≤ |Tail.centred g b ν θ (N ω) 0 t|}
  let S₂ : Set Ω := Tail.over g b ν η N t (0 : ℤ) D (w * D)
  let S₃ : Set Ω := raised g b ν η N t (C * scale P N b (2 * T))
  have p₁ : P S₁ ≤ ENNReal.ofReal (1 / 8) := by
    refine (F.markov hT1 tT.le hθη 0 (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have p₂ : P S₂ ≤ ENNReal.ofReal (1 / 8) := up T ((le_max_right _ _).trans hT) t tT.le
  have bad : P (S₁ ∪ S₂ ∪ S₃) ≤ ENNReal.ofReal (1 / 2) := by
    calc _ ≤ P S₁ + P S₂ + P S₃ :=
          (measure_union_le _ _).trans (by gcongr; exact measure_union_le _ _)
      _ ≤ ENNReal.ofReal (1 / 8) + ENNReal.ofReal (1 / 8) + ENNReal.ofReal (1 / 8) := by gcongr
      _ = ENNReal.ofReal (3 / 8) := by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
          ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by norm_num)
  refine ⟨(toMeasurable P (S₁ ∪ S₂ ∪ S₃))ᶜ,(measurableSet_toMeasurable _ _).compl,?_,?_⟩
  · rw [probReal_compl_eq_one_sub (measurableSet_toMeasurable _ _), measureReal_def,
      measure_toMeasurable]
    have := ENNReal.toReal_le_of_le_ofReal (by norm_num) bad
    linarith
  filter_upwards [F.fine] with ω hω hE
  have ok : ω ∉ S₁ ∪ S₂ ∪ S₃ := fun h => hE (subset_toMeasurable _ _ h)
  simp only [mem_union, not_or] at ok
  obtain ⟨⟨o₁,o₂⟩,o₃⟩ := ok
  obtain ⟨x,v,⟨cs,hp⟩,e⟩ := (score_greatest hω.1 t (b + θ) 0).1
  have low : -(96 * D) ≤ v + (b + θ) * (x : ℝ) - T * g (b + θ) := by
    have h : |Tail.centred g b ν θ (N ω) 0 t| < 96 * D := not_le.mp o₁
    have h := (abs_lt.mp h).1
    simp only [Tail.centred] at h
    rw [e, tT, Int.cast_zero, sub_zero] at h
    rw [line θ hθη]; linarith
  have R96 : 96 * D ≤ 8 / η * H * D := by
    have : 1 ≤ 8 / η := by rw [le_div_iff₀ hη]; linarith
    calc _ ≤ H * D := by gcongr
      _ ≤ 8 / η * (H * D) := le_mul_of_one_le_left (by positivity) this
      _ = _ := by ring
  refine ⟨cs,x,v,hp,?_,?_,fun s hs z later earlier a d hl he cut => ?_⟩
  · rw [Int.cast_zero, sub_zero] at e
    exact e.symm
  · rw [F.eq]
    linarith
  have hst : s ≤ t := by rw [ht]; exact NNReal.le_toNNReal_of_coe_le hs
  have eq : v = d + a := by
    rw [hp.2, cut, reward_append, hl.2, he.2]
  have h₁ : Hop (N ω) s t 0 z d := ⟨_,hl⟩
  have h₂ : Hop (N ω) 0 s z x a := ⟨_,he⟩
  have r₁ : rew g b s t 0 z d + η / 2 * |dis ν s t 0 z| ≤ w * D := by
    by_contra c
    exact o₂ ⟨0,⟨le_rfl,by linarith⟩,s,hst,_,_,h₁,not_le.mp c⟩
  have r₂ : rew g b 0 s z x a +
      η / 4 * |dis ν 0 s z x| ≤
        C * scale P N b (2 * T) + η / 8 * |dis ν s t 0 z| := by
    by_contra c
    exact o₃ ⟨s,hst,_,_,_,_,h₁,h₂,not_le.mp c⟩
  have total : v + (b + θ) * (x : ℝ) - T * g (b + θ) =
      rew g b s t 0 z d + θ * dis ν s t 0 z +
        (rew g b 0 s z x a +
          θ * dis ν 0 s z x) := by
    rw [line θ hθη, eq]
    simp only [rew, dis, tT, NNReal.coe_zero, Int.cast_zero]
    ring
  have turn (x : ℝ) : θ * x ≤ η / 4 * |x| := (le_abs_self _).trans (by rw [abs_mul]; gcongr)
  have q₁ := turn (dis ν s t 0 z)
  have q₂ := turn (dis ν 0 s z x)
  have cd : C * scale P N b (2 * T) ≤ C * (2 * D) := by gcongr
  have fin : η / 8 * |dis ν s t 0 z| ≤ H * D := by
    rw [total] at low
    rw [hH]; linarith
  have shape : dis ν s t 0 z = (z : ℝ) - ν * (T - s) := by
    simp only [dis, tT, Int.cast_zero, sub_zero]
  rw [← shape]
  calc _ = 8 / η * (η / 8 * |dis ν s t 0 z|) := by field_simp
    _ ≤ 8 / η * (H * D) := by gcongr
    _ = _ := by ring

end TetrominoDeposition.Sh.Upright.Equilibrium.Rays.Strip
