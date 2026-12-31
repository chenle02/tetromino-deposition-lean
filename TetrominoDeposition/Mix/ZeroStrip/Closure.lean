/-
Le Chen. The maximizing path in its strip at the Brownian endpoint, and `ZeroRays.Paths`: from
the grid to every real cut, then one maximizing path at all cuts together.
-/
module

public import TetrominoDeposition.Mix.ZeroStrip.Prefix
public import TetrominoDeposition.Mix.ZeroMean
public import TetrominoDeposition.Mix.ZeroTails.Closure
public import TetrominoDeposition.Mix.PathSumCount

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Mix

open Graphical ZeroRays

universe u

namespace ZeroStrip

open ZeroScore ZeroTails

variable {Ω : Type*} {N : Ω → Counts} {W : Ω → Noise} {g : ℝ → ℝ} {b ν η B : ℝ}

/-- Some path from the output 0 at the age t has a high part below some real cut s. -/
def raised (g : ℝ → ℝ) (b ν η : ℝ) (N : Ω → Counts) (W : Ω → Noise) (t : Time) (c : ℝ) : Set Ω :=
  {ω | ∃ s ≤ t, ∃ z x q₁ q₂, Hop (N ω) (W ω) s t 0 z q₁ ∧ Hop (N ω) (W ω) 0 s z x q₂ ∧
    c + η / 8 * |dis ν s t 0 z| < rew g b 0 s z x q₂ + η / 4 * |dis ν 0 s z x|}

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **High prefixes are rare at all real cuts.** -/
theorem raised_le (F : Facts g P N W b ν η B) : ∃ C T₀ : ℝ, 0 < C ∧ 1 ≤ T₀ ∧
    ∀ t : Time, T₀ ≤ t →
      P (raised g b ν η N W t (C * scale g P N W b (2 * t))) ≤ ENNReal.ofReal (1 / 8) := by
  obtain ⟨C,T₀,hC,hT₀,grid_le⟩ := lofty_grid F
  have hη := F.pos
  have hη1 := F.small
  set c₀ := 2 + |b| + |g b| + |ν| with hc₀
  have hc₀0 : 0 ≤ c₀ := by positivity
  refine ⟨C + c₀,T₀,by positivity,hT₀,fun t ht => ?_⟩
  have t1 : (1 : ℝ) ≤ t := hT₀.trans ht
  have hD := F.scale_pos (show (1 : ℝ) ≤ 2 * t by linarith)
  set D := scale g P N W b (2 * t) with hDd
  refine ZeroTails.grid_limit (H := fun R => held N W t 0 R)
    (E := fun _ k => ⋃ i ∈ Finset.range (ZeroTails.cells t k + 1),
      lofty g b ν η N W t (C * D) (ZeroTails.grid t k i))
    (held_mono t 0) ?_ (fun R k => ?_) (by norm_num) (fun R k => ?_) fun R => ?_
  · filter_upwards [F.fine] with ω hω _
    exact spread_exists hω.1 (W ω) t 0
  · exact Finset.measurableSet_biUnion _ fun i _ => past_le F.sticky _ _ (lofty_past le_rfl _)
  · exact grid_le t ht (ZeroTails.grid t k) (ZeroTails.grid_mono t k) (ZeroTails.cells t k)
      (ZeroTails.grid_last t k).le
  · filter_upwards [F.fine, F.cont] with ω hω cω h
    obtain ⟨⟨s,hs,z,x,q₁,q₂,hz,hx,hq⟩,hR⟩ := h
    obtain ⟨δ,hδ,qu⟩ := quiet_exists hω.1.1 cω t R
    obtain ⟨K,hK⟩ := ZeroTails.grid_fine t hδ
    refine ⟨K,fun k hk => ?_⟩
    obtain ⟨i,hi,h₁,h₂⟩ := ZeroTails.grid_above hs k
    have hit : ZeroTails.grid t k i ≤ t := min_le_right _ _
    obtain ⟨z',p₁,p₂,hz',hc,rfl⟩ := hz.split h₁ hit
    obtain ⟨c₁,c₂⟩ := qu s _ h₁ hit (h₂.trans (hK k hk)) z' (hR _ hit z' p₁ hz') z p₂ hc
    refine mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr (Nat.lt_succ_of_le hi),
      (mem_lofty hω).mpr ⟨z',x,p₂ + q₂,hc.join hx bot_le h₁,?_⟩⟩
    have l0 : (0 : ℝ) ≤ (ZeroTails.grid t k i : ℝ) - s := sub_nonneg.mpr (NNReal.coe_le_coe.mpr h₁)
    have l1 : (ZeroTails.grid t k i : ℝ) - s ≤ 1 := h₂.trans (ZeroTails.grid_top t k)
    have cd : |dis ν s (ZeroTails.grid t k i) z' z| ≤ 1 + |ν| := by
      refine (abs_sub _ _).trans (add_le_add c₁ ?_)
      rw [abs_mul, abs_of_nonneg l0]; exact mul_le_of_le_one_right (abs_nonneg _) l1
    have cr : -(1 + |b| + |g b|) ≤ rew g b s (ZeroTails.grid t k i) z' z p₂ := by
      have r₁ : -|b| ≤ b * ((z : ℝ) - z') := by
        refine le_trans (neg_le_neg ?_) (neg_abs_le _)
        rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) c₁
      have r₂ : ((ZeroTails.grid t k i : ℝ) - s) * g b ≤ |g b| := (le_abs_self _).trans (by
        rw [abs_mul, abs_of_nonneg l0]; exact mul_le_of_le_one_left (abs_nonneg _) l1)
      have := (abs_le.mp c₂).1
      simp only [rew]; linarith
    have t₁ := abs_sub (dis ν s t 0 z) (dis ν s (ZeroTails.grid t k i) z' z)
    have t₂ := abs_sub (dis ν 0 (ZeroTails.grid t k i) z' x) (dis ν s (ZeroTails.grid t k i) z' z)
    have e₁ : dis ν s t 0 z - dis ν s (ZeroTails.grid t k i) z' z =
        dis ν (ZeroTails.grid t k i) t 0 z' := by
      rw [dis_add ν s (ZeroTails.grid t k i) t 0 z' z]; ring
    have e₂ : dis ν 0 (ZeroTails.grid t k i) z' x - dis ν s (ZeroTails.grid t k i) z' z =
        dis ν 0 s z x := by
      rw [dis_add ν 0 s (ZeroTails.grid t k i) z' z x]; ring
    rw [e₁] at t₁
    rw [e₂] at t₂
    rw [rew_add g b 0 s (ZeroTails.grid t k i) z' z x]
    have m₁ := mul_le_mul_of_nonneg_left (t₁.trans (add_le_add_right cd _))
      (by linarith : 0 ≤ η / 8)
    have m₂ := mul_le_mul_of_nonneg_left (t₂.trans (add_le_add_right cd _))
      (by linarith : 0 ≤ η / 4)
    have m₃ : η * (1 + |ν|) ≤ 1 + |ν| := mul_le_of_le_one_left (by positivity) hη1
    have m₄ : 0 ≤ η * (1 + |ν|) := by positivity
    have m₅ : c₀ ≤ c₀ * D := le_mul_of_one_le_right hc₀0 hD
    rw [hc₀] at m₅ hq
    linarith

/-- **The strip.** With probability at least 1/2 one maximizing path at the slope b + θ stays within
C D(T) of the line of slope ν at every real cut. The constants are the same for all small θ. -/
theorem strip (F : Facts g P N W b ν η B)
    (line : ∀ θ, |θ| ≤ η → g (b + θ) = g b + ν * θ) : ∃ C T₀ : ℝ, 0 < C ∧ 1 ≤ T₀ ∧
    ∀ T, T₀ ≤ T → ∀ θ, |θ| ≤ η / 4 → ∃ E : Set Ω, MeasurableSet E ∧ 1 / 2 ≤ P.real E ∧
      ∀ᵐ ω ∂P, ω ∈ E → InStrip g N W (b + θ) ν T (C * scale g P N W b T) ω := by
  obtain ⟨C,T₁,hC,hT₁,rare⟩ := raised_le F
  obtain ⟨A,M,T₂,hA,hM,hT₂,up⟩ := upper_tail F
  have hη := F.pos
  have hη1 := F.small
  set w := A + 8 with hw
  set H := 96 + w * M + 2 * C with hH
  have hH0 : 96 ≤ H := by
    have : 0 ≤ w * M := by positivity
    linarith
  refine ⟨8 / η * H,max T₁ T₂,by positivity,hT₁.trans (le_max_left _ _),fun T hT θ hθ => ?_⟩
  have g₁ : T₁ ≤ T := (le_max_left _ _).trans hT
  have hT1 : 1 ≤ T := hT₁.trans g₁
  have hD := F.scale_pos hT1
  have dbl : scale g P N W b (2 * T) ≤ 2 * scale g P N W b T := scale_double F.growth hT1
  set t : Time := T.toNNReal with ht
  have tT : (t : ℝ) = T := Real.coe_toNNReal T (by linarith)
  have rare := rare t (by rw [tT]; exact g₁)
  rw [tT] at rare
  set D := scale g P N W b T with hDd
  have hD0 : 0 < D := by linarith
  have hL0 : 0 < M * D := by positivity
  have hθη : |θ| ≤ η := by linarith
  let S₁ : Set Ω := {ω | 96 * D ≤ |centred g b ν θ (N ω) (W ω) 0 t|}
  let S₂ : Set Ω := ZeroTails.over g b ν η N W t (0 : ℤ) (M * D) (w * (M * D))
  let S₃ : Set Ω := raised g b ν η N W t (C * scale g P N W b (2 * T))
  have p₁ : P S₁ ≤ ENNReal.ofReal (1 / 8) := by
    refine (F.markov hT1 tT.le hθη 0 (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have p₂ : P S₂ ≤ ENNReal.ofReal (1 / 8) := by
    refine (up T ((le_max_right _ _).trans hT) t tT.le _ _).trans (ENNReal.ofReal_le_ofReal ?_)
    change Real.exp (A - w * (M * D) / (M * D)) ≤ _
    rw [mul_div_cancel_right₀ _ hL0.ne', show A - w = -8 by rw [hw]; ring, Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (8 : ℝ)])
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
  obtain ⟨p,hp,e⟩ := (straight_greatest hω.1 (W ω) (b + θ) 0 0 t).1
  dsimp only at e
  have low : -(96 * D) ≤ p.2.2 + (b + θ) * (p.2.1 : ℝ) - T * g (b + θ) := by
    have h : |centred g b ν θ (N ω) (W ω) 0 t| < 96 * D := not_le.mp o₁
    have h := (abs_lt.mp h).1
    simp only [centred] at h
    rw [← e, tT, Int.cast_zero, sub_zero] at h
    rw [line θ hθη]; linarith
  have R96 : 96 * D ≤ 8 / η * H * D := by
    have : 1 ≤ 8 / η := by rw [le_div_iff₀ hη]; linarith
    calc _ ≤ H * D := by gcongr
      _ ≤ 8 / η * (H * D) := le_mul_of_one_le_left (by positivity) this
      _ = _ := by ring
  refine ⟨p,hp,?_,by linarith,fun s hs later hl earlier he cut => ?_⟩
  · rw [← e]; simp
  have hst : s ≤ t := by rw [ht]; exact NNReal.le_toNNReal_of_coe_le hs
  -- the two parts make up the path
  have hl' : NoiseRoute 0 (N ω) (W ω) s true t 0 later.1 later.2.1 later.2.2 := hl
  have he' : NoiseRoute 0 (N ω) (W ω) 0 true s later.2.1 earlier.1 earlier.2.1 earlier.2.2 := he
  have hp' : NoiseRoute 0 (N ω) (W ω) 0 true t 0 p.1 p.2.1 p.2.2 := hp
  have j := hl'.join (show before true s t from hst) bot_le he'
  rw [← cut] at j
  obtain ⟨ex,eq⟩ := route_unique hp' j
  have h₁ : Hop (N ω) (W ω) s t 0 later.2.1 later.2.2 := ⟨_,hl'⟩
  have h₂ : Hop (N ω) (W ω) 0 s later.2.1 earlier.2.1 earlier.2.2 := ⟨_,he'⟩
  have r₁ : rew g b s t 0 later.2.1 later.2.2 + η / 2 * |dis ν s t 0 later.2.1| ≤ w * (M * D) := by
    by_contra c
    exact o₂ ⟨0,⟨le_rfl,by linarith⟩,s,hst,_,_,h₁,not_le.mp c⟩
  have r₂ : rew g b 0 s later.2.1 earlier.2.1 earlier.2.2 +
      η / 4 * |dis ν 0 s later.2.1 earlier.2.1| ≤
        C * scale g P N W b (2 * T) + η / 8 * |dis ν s t 0 later.2.1| := by
    by_contra c
    exact o₃ ⟨s,hst,_,_,_,_,h₁,h₂,not_le.mp c⟩
  have total : p.2.2 + (b + θ) * (p.2.1 : ℝ) - T * g (b + θ) =
      rew g b s t 0 later.2.1 later.2.2 + θ * dis ν s t 0 later.2.1 +
        (rew g b 0 s later.2.1 earlier.2.1 earlier.2.2 +
          θ * dis ν 0 s later.2.1 earlier.2.1) := by
    rw [line θ hθη, ex, eq]
    simp only [rew, dis, tT, NNReal.coe_zero, Int.cast_zero]
    ring
  have turn (x : ℝ) : θ * x ≤ η / 4 * |x| := (le_abs_self _).trans (by rw [abs_mul]; gcongr)
  have q₁ := turn (dis ν s t 0 later.2.1)
  have q₂ := turn (dis ν 0 s later.2.1 earlier.2.1)
  have cd : C * scale g P N W b (2 * T) ≤ C * (2 * D) := by gcongr
  have fin : η / 8 * |dis ν s t 0 later.2.1| ≤ H * D := by
    rw [total] at low
    rw [hH]; linarith
  have shape : dis ν s t 0 later.2.1 = (later.2.1 : ℝ) - ν * (T - s) := by
    simp only [dis, tT, Int.cast_zero, sub_zero]
  rw [← shape]
  calc _ = 8 / η * (η / 8 * |dis ν s t 0 later.2.1|) := by field_simp
    _ ≤ 8 / η * (H * D) := by gcongr
    _ = _ := by ring

end ZeroStrip

/-- **The paths at α = 0.** `Paths` holds at every affine piece of the speed, with no use of the
tails as a hypothesis: `ZeroTails` is a theorem. -/
theorem paths_zero {g : ℝ → ℝ} (hg : ScoreSpeed.{u} 0 g) {S : Type u} [MeasurableSpace S]
    {P : Measure S} [IsProbabilityMeasure P] {N : S → Counts} {W : S → Noise}
    (h : BrownianClocks P N W) {l r b ν η : ℝ} (hp : Piece g l r b ν η) : Paths g P N W b ν η := by
  obtain ⟨B,F⟩ := ZeroTails.facts h (ZeroScore.speed_zero hg) hp
  obtain ⟨m₁,m₂,m₃,m₄⟩ := ZeroPaths.mean_clauses hg h hp
  have hη := hp.pos
  have line (θ : ℝ) (hθ : |θ| ≤ η) : g (b + θ) = g b + ν * θ := by
    obtain ⟨lo,hi⟩ := abs_le.mp hθ
    rw [hp.line (b + θ) ⟨by linarith [hp.left],by linarith [hp.right]⟩]; ring
  obtain ⟨C,T₀,hC,_,use⟩ := ZeroStrip.strip F line
  refine ⟨m₁,m₂,m₃,m₄,C,hC,eventually_atTop.mpr ⟨T₀,fun T hT θ hθ => use T hT θ ?_⟩⟩
  rcases hθ with rfl | rfl | rfl
  · rw [abs_zero]; linarith
  · rw [abs_of_pos (by linarith)]
  · rw [abs_neg, abs_of_pos (by linarith)]

/-- **Part (a), second half.** L:power-affine-paths at α = 0. -/
theorem zeroPaths : ZeroPaths.{u} := fun _ hg _ _ _ _ _ _ h _ _ _ _ _ hp _ => paths_zero hg h hp

/-- **The interface.** Tails and paths for the speed at α = 0. -/
theorem zeroInterface {g : ℝ → ℝ} (hg : ScoreSpeed.{u} 0 g) : ZeroInterface.{u} g :=
  fun S _ P _ N W h l r b ν η hp =>
    ⟨zeroTails g hg S P N W h l r b ν η hp,paths_zero hg h hp⟩

end TetrominoDeposition.Mix
