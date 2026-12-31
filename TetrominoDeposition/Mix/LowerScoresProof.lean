/-
Le Chen. Proof of `LowerScoresSupplyEvery`, last part: the assembly of
L:mix-n-f07 with its constants. The tilt has mean (g + 1.001 b) m. Under it, off the far
paths, two whole scores of mass at least m^(-4) lie on both sides of the mean, and the list is
made of these two. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.ScoreBox
public import TetrominoDeposition.Mix.LowerScoresList

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Mix

open Graphical Cell Ages Ages.Diagram

universe v

/-- The smallness that `heavy_scores` asks for, with the slack 1 and the mass m^(-4). -/
lemma small_number {M Q : ℝ} {W m : ℕ} (hQ : 0 ≤ Q) (hW : 1 ≤ W) (hm : 1 ≤ m) (hM : |M| ≤ Q * m)
    (big : 2 * (Q+1) + 3 * W * (Q+1) + 2 + 3 * W^2 < (m:ℝ)) :
    (|M| + 1) * (Real.exp (-m) + (2 * ((W * m : ℕ) : ℝ) + 1) * (m:ℝ)^(-4:ℝ)) +
      (Real.exp (-m) + ((W * m : ℕ) : ℝ) * ((2 * ((W * m : ℕ) : ℝ) + 1) * (m:ℝ)^(-4:ℝ))) < 1 := by
  have W1 : (1:ℝ) ≤ W := by exact_mod_cast hW
  have m1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have m0 : (0:ℝ) < m := by linarith
  have e4 : (m:ℝ)^(-4:ℝ) = ((m:ℝ)^4)⁻¹ := by rw [Real.rpow_neg m0.le]; norm_cast
  have wm : (1:ℝ) ≤ W * m := one_le_mul_of_one_le_of_one_le W1 m1
  have a : Real.exp (-m) ≤ 2 / (m:ℝ)^2 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
    linarith [Real.quadratic_le_exp_of_nonneg m0.le]
  have b : (2 * ((W * m : ℕ) : ℝ) + 1) * (m:ℝ)^(-4:ℝ) ≤ 3 * W / (m:ℝ)^3 := by
    rw [e4, le_div_iff₀ (by positivity)]
    push_cast
    have e : (2 * ((W:ℝ) * m) + 1) * ((m:ℝ)^4)⁻¹ * (m:ℝ)^3 = (2 * ((W:ℝ) * m) + 1) / m := by
      field_simp
    rw [e, div_le_iff₀ m0]
    linarith
  have c : |M| + 1 ≤ (Q+1) * m := by linarith
  calc _ ≤ (Q+1) * m * (2 / (m:ℝ)^2 + 3 * W / (m:ℝ)^3) +
        (2 / (m:ℝ)^2 + ((W * m : ℕ) : ℝ) * (3 * W / (m:ℝ)^3)) := by gcongr
    _ = (2 * (Q+1) + 3 * W * (Q+1) / m + 2 / m + 3 * W^2 / m) / m := by
        push_cast; field_simp; ring
    _ ≤ (2 * (Q+1) + 3 * W * (Q+1) + 2 + 3 * W^2) / m := by
        gcongr
        · exact div_le_self (by positivity) m1
        · exact div_le_self (by positivity) m1
        · exact div_le_self (by positivity) m1
    _ < 1 := (div_lt_one m0).mpr big

/-- A whole score z that the list may use: some event has tilted mass at least m^(-4), and on it
the flat score is in [z,z+1) and no path reaches or scores more than W m. -/
def UsableScore {S : Type v} [MeasurableSpace S] (X : Diagram S) (θ : ℝ) (W m : ℕ) (z : ℤ) : Prop :=
  |(z:ℝ)| ≤ W * m ∧ ∃ E : Set S, MeasurableSet E ∧
    (∀ᵐ ω ∂X.law, ω ∈ E → ⌊X.score 0 m 0 0 ω⌋ = z ∧ ω ∉ farPath X m (W * m)) ∧
    (m:ℝ)^(-4:ℝ) ≤ (X.law.tilted fun ω => θ * X.score 0 m 0 0 ω).real E

/-- **The two heavy scores**, one below the tilted mean plus 1, one above it minus 2. -/
theorem two_usable {S : Type v} [MeasurableSpace S] (X : Diagram S) {Θ θ M Q : ℝ} {W m : ℕ}
    (hθ : 0 ≤ θ) (hΘ : θ ≤ Θ) (hQ : 0 ≤ Q) (hW : 1 ≤ W) (hW' : tailWidth Θ ≤ W) (hm : 1 ≤ m)
    (mean : ∫ ω, X.score 0 m 0 0 ω ∂(X.law.tilted fun ω => θ * X.score 0 m 0 0 ω) = M)
    (hM : 0 < M) (hM' : M ≤ Q * m)
    (big : 2 * (Q+1) + 3 * W * (Q+1) + 2 + 3 * W^2 < (m:ℝ)) :
    ∃ u v : ℤ, UsableScore X θ W m u ∧ UsableScore X θ W m v ∧ (u:ℝ) ≤ M + 1 ∧ M - 1 - 1 ≤ v := by
  have m1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have m0 : (0:ℝ) ≤ m := by linarith
  let G := X.score 0 m 0 0
  let ν := X.law.tilted fun ω => θ * G ω
  let Z := ∫ ω, Real.exp (θ * G ω) ∂X.law
  have iG := score_exp X m0 θ
  have pν : IsProbabilityMeasure ν := isProbabilityMeasure_tilted iG
  have ac : ν ≪ X.law := tilted_absolutelyContinuous _ _
  have Z1 : 1 ≤ Z := tilt_one X hθ
  have mG := (X.score_integrable Speed.lineInput.{v} 0 m 0 0).aestronglyMeasurable.aemeasurable
  let G' := mG.mk G
  have mG' : Measurable G' := mG.measurable_mk
  have eG : G =ᵐ[X.law] G' := mG.ae_eq_mk
  have iν : Integrable G ν := by
    by_contra no
    have h : ∫ ω, G ω ∂ν = 0 := integral_undef no
    exact hM.ne' (mean.symm.trans h)
  have mean' : ∫ ω, G' ω ∂ν = M := (integral_congr_ae (ac.ae_le eG)).symm.trans mean
  -- the points with a far path, and a null set
  let B := toMeasurable X.law (farPath X m (W * m) ∪
    {ω | ¬ (G ω = G' ω ∧ (W * m < |G ω| → ω ∈ farPath X m (W * m)))})
  have mB : MeasurableSet B := measurableSet_toMeasurable _ _
  have good : ∀ ω ∈ Bᶜ, ω ∉ farPath X m (W * m) ∧ G ω = G' ω ∧ |G ω| ≤ W * m := by
    intro ω hω
    have h1 : ω ∉ farPath X m (W * m) := fun k => hω (subset_toMeasurable _ _ (Or.inl k))
    have h2 : G ω = G' ω ∧ (W * m < |G ω| → ω ∈ farPath X m (W * m)) :=
      not_not.mp fun k => hω (subset_toMeasurable _ _ (Or.inr k))
    exact ⟨h1,h2.1,not_lt.mp fun k => h1 (h2.2 k)⟩
  have far : X.law.real B ≤
      3 * Real.exp (pathRate 2 * m - 2 * (tailWidth Θ * m)) := by
    have null : X.law {ω | ¬ (G ω = G' ω ∧ (W * m < |G ω| → ω ∈ farPath X m (W * m)))} = 0 :=
      ae_iff.mp (eG.and (score_far X m (W * m)))
    have e : X.law.real B ≤ X.law.real (farPath X m (W * m)) := by
      refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
      rw [measure_toMeasurable]
      refine (measure_union_le _ _).trans_eq ?_
      rw [null, add_zero]
    refine e.trans ?_
    refine (reach_rate X (z := W * m) m0 (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    have := mul_le_mul_of_nonneg_right hW' m0
    gcongr
  have off : ∫ ω in Bᶜᶜ, (1 + |G' ω|) ∂ν ≤ Real.exp (-m) := by
    rw [compl_compl, setIntegral_tilted' _ _ mB]
    have h := far_part X hθ hΘ m1 far
    have e : ∫ ω in B, (Real.exp (θ * G ω) / Z) • (1 + |G' ω|) ∂X.law =
        (∫ ω in B, (1 + |G ω|) * Real.exp (θ * G ω) ∂X.law) / Z := by
      rw [← integral_div]
      refine integral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [eG] with ω k
      rw [k, smul_eq_mul]; ring
    refine e.trans_le ((div_le_self (integral_nonneg fun _ => by positivity) Z1).trans h)
  have hL : ∀ ω ∈ Bᶜ, |G' ω| ≤ ((W * m : ℕ) : ℝ) := by
    intro ω hω
    obtain ⟨-,h1,h2⟩ := good ω hω
    rw [← h1]; push_cast; exact h2
  have small := small_number hQ hW hm (by rwa [abs_of_pos hM]) big
  rw [← mean'] at small
  obtain ⟨u,v,hu,hv,pu,pv,h1,h2⟩ := heavy_scores mG' (iν.congr (ac.ae_le eG)) mB.compl hL
    (τ := (m:ℝ)^(-4:ℝ)) (by positivity) off zero_le_one small
  rw [mean'] at h1 h2
  have use {z : ℤ} (hz : |(z:ℝ)| ≤ ((W * m : ℕ) : ℝ))
      (pz : (m:ℝ)^(-4:ℝ) ≤ ν.real (Bᶜ ∩ {ω | ⌊G' ω⌋ = z})) : UsableScore X θ W m z := by
    refine ⟨by push_cast at hz; exact hz,_,mB.compl.inter
      (mG'.floor (measurableSet_singleton z)),.of_forall fun ω hω => ?_,pz⟩
    obtain ⟨h1,h2,-⟩ := good ω hω.1
    exact ⟨(congrArg Int.floor h2).trans hω.2,h1⟩
  exact ⟨u,v,use hu pu,use hv pv,h1,h2⟩

/-- **L:mix-n-f07 with constants before the fraction**: the repaired list from the rate. -/
theorem lowerScoresSupplyEvery : LowerScoresSupplyEvery.{v} := by
  intro rate
  let Θ := topTilt
  let Q : ℝ := 1 + 8 * (Real.exp 1 + 1) + 1
  let W : ℕ := ⌈max 1 (tailWidth Θ)⌉₊
  have T1 : 1 ≤ Θ := by
    change 1 ≤ topTilt
    unfold topTilt; linarith [Real.exp_pos 1]
  have Q0 : 0 ≤ Q := by positivity
  have hW0 : max 1 (tailWidth Θ) ≤ W := Nat.le_ceil _
  have W1 : (1:ℝ) ≤ W := (le_max_left _ _).trans hW0
  have hW : 1 ≤ W := by exact_mod_cast W1
  obtain ⟨c,H,hc,hH,entry⟩ := entry_tests.{v} (by linarith : 0 ≤ Θ) hW
  let C₂ : ℝ := 4000 + (2 * (Q+1) + 3 * W * (Q+1) + 2 + 3 * W^2)
  have pC : 0 ≤ 2 * (Q+1) + 3 * W * (Q+1) + 2 + 3 * (W:ℝ)^2 := by positivity
  refine ⟨Θ,joinConst Θ,c,H,4000 * W,C₂,T1,one_le_joinConst (by linarith),hc,W1.trans hH,
    by linarith,by linarith,fun S _ X => ⟨first_clause rate Θ S X,fun b K hb hb2 hK => ?_⟩⟩
  have hb1 : b ≤ 1 := by linarith
  have K0 : 4000 ≤ K := by linarith
  have pow (r : ℝ) (hr : r ≤ -1) : b⁻¹ ≤ b^r := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_ge hb hb1 hr
  have ib : 1 ≤ b⁻¹ := (one_le_inv₀ hb).mpr hb1
  have hm0 : K * b^(-4:ℝ) ≤ (⌈K * b^(-4:ℝ)⌉₊ : ℝ) := Nat.le_ceil _
  intro m
  change K * b^(-4:ℝ) ≤ (m:ℝ) at hm0
  have mb : K * b⁻¹ ≤ m :=
    (mul_le_mul_of_nonneg_left (pow (-4) (by norm_num)) (by linarith)).trans hm0
  have mK : K ≤ m := (le_mul_of_one_le_right (by linarith) ib).trans mb
  have m1 : (1:ℝ) ≤ m := by linarith
  have hm : 1 ≤ m := by exact_mod_cast m1
  have bm : 4000 ≤ b * m := by
    have h := mul_le_mul_of_nonneg_left mb hb.le
    rw [mul_left_comm, mul_inv_cancel₀ hb.ne', mul_one] at h
    linarith
  obtain ⟨θ,⟨h0,h1⟩,mean⟩ := score_tilt X hm (y := 1.001 * b) (by positivity) (by linarith)
  have g0 : 0 ≤ X.speed 0 := by simpa using ((sticky_speed X).2.2.1 0).2
  have g1 := (sticky_speed X).2.2.2
  let M := (X.speed 0 + 1.001 * b) * m
  obtain ⟨u,v,hu,hv,lu,lv⟩ := two_usable X h0.le h1.le Q0 hW ((le_max_right _ _).trans hW0) hm
    mean (by positivity)
    (mul_le_mul_of_nonneg_right (by simp only [Q]; linarith) (by linarith)) (by linarith)
  have lu : (u:ℝ) ≤ M + 1 := lu
  have lv : M - 1 - 1 ≤ v := lv
  refine ⟨θ,h0,h1,fun N hN => ?_⟩
  have spread : |(u:ℝ) - v| ≤ 2 * (W * m) := by
    have := abs_sub (u:ℝ) v
    linarith [hu.1, hv.1]
  obtain ⟨z,hz,near⟩ := list_mean (M := M) (δ := 2) (by norm_num) (by linarith) (by linarith)
    spread hu hv N
  have site (i : Fin N) := (hz i).2.elim fun E h =>
    entry S X m θ (z i) E hm h0.le h1.le (hz i).1 h.1 h.2.1 h.2.2
  choose x hx tests using site
  have Nb : 4000 * W ≤ b * N := by
    have h : 4000 * W * b⁻¹ ≤ N :=
      (mul_le_mul_of_nonneg_left (pow (-2) (by norm_num)) (by positivity)).trans hN
    have k := mul_le_mul_of_nonneg_left h hb.le
    rwa [mul_left_comm, mul_inv_cancel₀ hb.ne', mul_one] at k
  have n0 : (0:ℝ) ≤ N := N.cast_nonneg
  have err : (N:ℝ) * 2 + 2 * (W * m) ≤ 0.001 * b * (m * N) := by
    have a := mul_le_mul_of_nonneg_right bm n0
    have b := mul_le_mul_of_nonneg_right Nb (by linarith : (0:ℝ) ≤ m)
    linarith
  obtain ⟨lo,hi⟩ := abs_le.mp near
  have e : (N:ℝ) * M = (X.speed 0 + 1.001 * b) * (m * N) := by simp only [M]; ring
  rw [e] at lo hi
  exact ⟨z,x,by linarith,by linarith,hx,tests⟩

end TetrominoDeposition.Mix
