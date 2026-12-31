/-
Le Chen. First part: the proof of `BlocksSupply`, the comparison of
squares inside L:mix-maxima. On m adjacent blocks the increments of a stationary limit are
near variables that are independent beyond a gap of order √m.
-/
module

public import TetrominoDeposition.Mix.Blocks.Near
import TetrominoDeposition.Mix.EarlyMomentsClosure
import TetrominoDeposition.Mix.SpeedModel

@[expose] public section
noncomputable section

open MeasureTheory Set ProbabilityTheory Filter

namespace TetrominoDeposition.Mix

open Graphical (Profile)
open Ages (Diagram repin)
open Gaussian (BlocksBound increment)
open Cell.BlockCompareProof
open Cell.SquareBlocksProof (sites_left sites_right sites_disjoint confined_meas
  confined_indep blockSites)
open Blocks

namespace Blocks

/-- Independence on the second factor of a product. -/
lemma indep_snd {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
    {R : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure R] {f g : Ω' → ℝ}
    (mf : AEMeasurable f R) (mg : AEMeasurable g R) (h : IndepFun f g R) :
    IndepFun (fun p : Ω × Ω' => f p.2) (fun p => g p.2) (P.prod R) := by
  have hp : MeasurePreserving Prod.snd (P.prod R) R := measurePreserving_snd
  have key : ∀ {β : Type} [MeasurableSpace β] {k : Ω' → β}, AEMeasurable k R →
      (P.prod R).map (fun p => k p.2) = R.map k := fun {β} _ {k} hk => by
    have hk' : AEMeasurable k ((P.prod R).map Prod.snd) := by rwa [hp.map_eq]
    have := AEMeasurable.map_map_of_aemeasurable hk' hp.measurable.aemeasurable
    rw [hp.map_eq] at this
    exact this.symm
  refine (indepFun_iff_map_prod_eq_prod_map_map
    (mf.comp_quasiMeasurePreserving hp.quasiMeasurePreserving)
    (mg.comp_quasiMeasurePreserving hp.quasiMeasurePreserving)).mpr ?_
  have h1 := (indepFun_iff_map_prod_eq_prod_map_map mf mg).mp h
  have a := key mf
  have b := key mg
  simp only [Function.comp_def]
  rw [a, b, ← h1]
  exact key (k := fun ω => (f ω, g ω)) (mf.prodMk mg)

/-- The numbers: with A² = l m^(1/4) and A the scale at s, the age is at least m^(1/4), and
m^(1/4)/8 is at least a constant times a fixed power of s. -/
lemma block_numbers {c q s A : ℝ} {p l m : ℕ} (hc : 0 < c) (hs : 0 < s)
    (hm : 1 ≤ m) (hlm : l ≤ m ^ p) (hA : 0 < A)
    (e : A ^ 2 = l * (m:ℝ) ^ ((1:ℝ)/4)) (h : c * s ^ q ≤ A) :
    c ^ (1/(4*((p:ℝ)+1))) / 8 * s ^ (q * (1/(4*((p:ℝ)+1)))) ≤ (m:ℝ) ^ ((1:ℝ)/4) / 8 := by
  have m1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have m0 : (0:ℝ) < m := by linarith
  set κ : ℝ := 1/(4*((p:ℝ)+1)) with hκ
  have κ0 : 0 < κ := by positivity
  have up : A ^ 2 ≤ (m:ℝ) ^ ((p:ℝ)+1) := by
    have : (l:ℝ) ≤ (m:ℝ) ^ (p:ℝ) := by rw [Real.rpow_natCast]; exact_mod_cast hlm
    rw [e, Real.rpow_add m0, Real.rpow_one]
    have q4 : (m:ℝ) ^ ((1:ℝ)/4) ≤ m := by
      simpa using Real.rpow_le_rpow_of_exponent_le m1 (by norm_num : (1:ℝ)/4 ≤ 1)
    gcongr
  have A2 : A ≤ (m:ℝ) ^ ((p:ℝ)+1) := by
    rcases le_total A 1 with a | a
    · exact a.trans (Real.one_le_rpow m1 (by positivity))
    · nlinarith
  have key : (c * s ^ q) ^ κ ≤ (m:ℝ) ^ ((1:ℝ)/4) := by
    calc (c * s ^ q) ^ κ ≤ ((m:ℝ) ^ ((p:ℝ)+1)) ^ κ :=
          Real.rpow_le_rpow (by positivity) (h.trans A2) κ0.le
      _ = (m:ℝ) ^ ((1:ℝ)/4) := by
          rw [← Real.rpow_mul m0.le, hκ]; congr 1; field_simp
  rw [Real.mul_rpow hc.le (by positivity), ← Real.rpow_mul hs.le] at key
  linarith

end Blocks

/-- **The comparison of squares in L:mix-maxima.** The age is the one whose scale A has
A² = l m^(1/4). The evolved limit, the flat score and the restricted flat height are taken with the
same clocks. -/
theorem blocksSupply.{v} : BlocksSupply.{v} := by
  intro hs ho hp hg hr p
  obtain ⟨c, q, s₁, hc, hq, hs₁, scale⟩ := hs
  obtain ⟨O, hO⟩ := ho
  obtain ⟨U, hU⟩ := hp
  obtain ⟨J, s₂, hJ, hs₂, grad⟩ := hg
  obtain ⟨E, hE⟩ := near_loss hr
  let κ : ℝ := 1/(4*((p:ℝ)+1))
  have hκ : 0 < κ := by positivity
  let c' : ℝ := c ^ κ / 8
  have hc' : 0 < c' := by positivity
  let ε : ℝ := q * κ
  have hε : 0 < ε := mul_pos hq hκ
  let E₁ : ℝ := max (E 1 1 c' ε) 0
  let E₈ : ℝ := max (E (8:ℕ) 1 c' ε) 0
  have e1 : 0 ≤ E₁ := le_max_right _ _
  have e8 : 0 ≤ E₈ := le_max_right _ _
  let K : ℝ := max (max (U 8) (O 8)) (256 * E₈ + 1)
  have hK : 1 ≤ K := le_trans (by linarith) (le_max_right _ _)
  let G : ℝ := J + 2 * E₁
  have hG : 0 < G := by positivity
  let B : ℝ := G ^ ((2:ℝ)/7) * (256 * (256 * K))
  have hB : 0 < B := by positivity
  obtain ⟨m₁, hm₁⟩ := eventually_atTop.1 (((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop (max 8 (max s₁ s₂)))
  refine ⟨max B (1 + 256 * K), max m₁ 1, lt_max_of_lt_left hB, le_max_right _ _, ?_⟩
  intro S _ X ν hν m hm l hl hlm x
  have hm1 : 1 ≤ m := (le_max_right _ _).trans hm
  have big := hm₁ m ((le_max_left _ _).trans hm)
  simp only [Function.comp, max_le_iff] at big
  obtain ⟨b8, bs1, bs2⟩ := big
  have : IsProbabilityMeasure ν := hν.1
  obtain ⟨inv, upper⟩ := hU S X ν hν
  have mR : (1:ℝ) ≤ m := by exact_mod_cast hm1
  have m0 : (0:ℝ) < m := by linarith
  have lR : (1:ℝ) ≤ l := by exact_mod_cast hl
  have l0 : (0:ℝ) < l := by linarith
  have sl : 1 ≤ Real.sqrt l := Real.one_le_sqrt.2 lR
  have sl0 : 0 < Real.sqrt l := by linarith
  have M8 : 0 < (m:ℝ) ^ ((1:ℝ)/8) := by positivity
  -- the scale and its age
  set A : ℝ := Real.sqrt l * (m:ℝ) ^ ((1:ℝ)/8) with hAdef
  have A1 : 1 ≤ A := one_le_mul_of_one_le_of_one_le sl (Real.one_le_rpow mR (by norm_num))
  have A0 : 0 < A := by linarith
  have A2 : A ^ 2 = l * (m:ℝ) ^ ((1:ℝ)/4) := by
    rw [hAdef, mul_pow, Real.sq_sqrt l0.le, ← Real.rpow_natCast ((m:ℝ) ^ _), ← Real.rpow_mul m0.le]
    norm_num
  obtain ⟨s, s0, hA⟩ := age_of_scale X A1
  have As : (m:ℝ) ^ ((1:ℝ)/4) ≤ s := by
    have a : A ^ 2 ≤ s := by
      calc A ^ 2 ≤ Real.sqrt s ^ 2 := pow_le_pow_left₀ A0.le (hA.le_sqrt s0) 2
        _ = s := Real.sq_sqrt s0.le
    have : (m:ℝ) ^ ((1:ℝ)/4) ≤ l * (m:ℝ) ^ ((1:ℝ)/4) :=
      le_mul_of_one_le_left (by positivity) lR
    linarith
  have s1 : 1 ≤ s := by linarith
  have num := block_numbers hc s0 hm1 hlm A0 A2 ((scale S X s (by linarith)).2 A hA).1
  -- the radius
  let ρ : ℝ := (m:ℝ) ^ ((1:ℝ)/4) / 8 * A ^ 2
  have hρ : ρ = l * Real.sqrt m / 8 := by
    have : (m:ℝ) ^ ((1:ℝ)/4) * (m:ℝ) ^ ((1:ℝ)/4) = Real.sqrt m := by
      rw [← Real.rpow_add m0, Real.sqrt_eq_rpow]; norm_num
    simp only [ρ]; rw [A2, ← this]; ring
  have ρ0 : 0 ≤ ρ := by positivity
  let r : ℕ := ⌊ρ⌋₊
  have rle : (r:ℝ) ≤ l * Real.sqrt m / 8 := (Nat.floor_le ρ0).trans_eq hρ
  have dist (i y : ℤ) (h : Endgame.distance i y ≤ ρ) : Endgame.distance i y ≤ r := by
    have e : Endgame.distance i y = ((i - y).natAbs : ℝ) := by
      rw [Endgame.distance, Nat.cast_natAbs]; push_cast; rfl
    rw [e] at h ⊢
    exact_mod_cast Nat.le_floor h
  have loss := hE S X s A s1 hA
  have L1 (y : ℤ) : Integrable (fun ω => |nearLoss X s ρ y ω|) X.law ∧
      ∫ ω, |nearLoss X s ρ y ω| ∂X.law ≤ E₁ * (m:ℝ) ^ (-(1:ℝ)/8) := by
    obtain ⟨-, i, b⟩ := loss y 1 1 c' ε le_rfl one_pos hc' hε _ (by linarith) num
    simp only [Real.rpow_one] at i b
    refine ⟨i, b.trans ?_⟩
    have h1 : s ^ (-(1:ℝ)) ≤ (m:ℝ) ^ (-(1:ℝ)/8) := by
      rw [Real.rpow_neg s0.le, Real.rpow_one]
      calc s⁻¹ ≤ ((m:ℝ) ^ ((1:ℝ)/4))⁻¹ := inv_anti₀ (by positivity) As
        _ = (m:ℝ) ^ (-((1:ℝ)/4)) := (Real.rpow_neg m0.le _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le mR (by norm_num)
    exact mul_le_mul (le_max_left _ _) h1 (by positivity) e1
  have L8 (y : ℤ) : Integrable (fun ω => |nearLoss X s ρ y ω| ^ 8) X.law ∧
      ∫ ω, |nearLoss X s ρ y ω| ^ 8 ∂X.law ≤ E₈ := by
    obtain ⟨-, i, b⟩ := loss y (8:ℕ) 1 c' ε (by norm_num) one_pos hc' hε _ (by linarith) num
    simp only [Real.rpow_natCast] at i b
    refine ⟨i, b.trans ?_⟩
    have h1 : (s ^ (-(1:ℝ))) ^ 8 ≤ 1 :=
      pow_le_one₀ (by positivity) (Real.rpow_le_one_of_one_le_of_nonpos s1 (by norm_num))
    calc _ ≤ E₈ * 1 := mul_le_mul (le_max_left _ _) h1 (by positivity) e8
      _ = E₈ := mul_one _
  -- the three fields
  let y (j : ℕ) : ℤ := x + (j:ℤ)*l
  let Q := ν.prod X.law
  let Y₀ (j : ℕ) (ω : S) : ℝ := (near X s ρ (y j + l) ω - near X s ρ (y j) ω) / Real.sqrt l
  let F₀ (j : ℕ) (ω : S) : ℝ := (X.score 0 s 0 (y j + l) ω - X.score 0 s 0 (y j) ω) / Real.sqrt l
  let Z (j : ℕ) (z : Profile ℝ × S) : ℝ := increment l x j (X.evolve s z.1 z.2)
  have mscore (i : ℤ) : AEMeasurable (fun ω => X.score 0 s 0 i ω) X.law := score_ae X s i
  have mnear (i : ℤ) : AEMeasurable (near X s ρ i) X.law :=
    (confined_meas X.clocks i ρ _).const_mul _
  have mY₀ (j : ℕ) : AEMeasurable (Y₀ j) X.law := ((mnear _).sub (mnear _)).div_const _
  have mF₀ (j : ℕ) : AEMeasurable (F₀ j) X.law := ((mscore _).sub (mscore _)).div_const _
  have snd : MeasurePreserving Prod.snd Q X.law := measurePreserving_snd
  have down {f : S → ℝ} (i : Integrable f X.law) :
      Integrable (fun z : Profile ℝ × S => f z.2) Q ∧ ∫ z, f z.2 ∂Q = ∫ ω, f ω ∂X.law := by
    refine ⟨snd.integrable_comp_of_integrable i, ?_⟩
    have := integral_fun_snd (μ := ν) (ν := X.law) f
    rwa [probReal_univ, one_smul] at this
  have mW (i : ℤ) : AEMeasurable (fun z : Profile ℝ × S => X.evolve s z.1 z.2 i) Q :=
    (X.evolve_joint s i).aemeasurable
  -- the score is the height, up to the drift
  have flat (i : ℤ) : ∀ᵐ ω ∂X.law, X.score 0 s 0 i ω =
      X.d * Endgame.height (X.N ω) (X.B ω) (X.physical s) i 0 - X.drift * s := by
    filter_upwards [Cell.FixedVariance.site_eq X.clocks (X.physical s) i] with ω h
    rw [score_zero, zero_div, h]
  have diff (j : ℕ) : (fun ω => (nearLoss X s ρ (y j + l) ω - nearLoss X s ρ (y j) ω) /
      Real.sqrt l) =ᵐ[X.law] fun ω => F₀ j ω - Y₀ j ω := by
    filter_upwards [flat (y j + l), flat (y j)] with ω h1 h2
    simp only [F₀, Y₀, nearLoss, h1, h2]; ring
  have hdiv (t : ℝ) : |t / Real.sqrt l| ≤ |t| := by
    rw [abs_div, abs_of_pos sl0]; exact div_le_self (abs_nonneg _) sl
  have mloss (i : ℤ) : AEMeasurable (nearLoss X s ρ i) X.law :=
    ((mscore i).add_const (X.drift * s)).sub (mnear i) |>.congr (by
      filter_upwards [flat i] with ω h
      simp only [Pi.sub_apply, nearLoss, h]; ring)
  have D1 (j : ℕ) : Integrable (fun ω => F₀ j ω - Y₀ j ω) X.law ∧
      ∫ ω, |F₀ j ω - Y₀ j ω| ∂X.law ≤ 2 * E₁ * (m:ℝ) ^ (-(1:ℝ)/8) := by
    have i := (L1 (y j + l)).1.add (L1 (y j)).1
    have le (ω : S) : |(nearLoss X s ρ (y j + l) ω - nearLoss X s ρ (y j) ω) / Real.sqrt l| ≤
        |nearLoss X s ρ (y j + l) ω| + |nearLoss X s ρ (y j) ω| := (hdiv _).trans (abs_sub _ _)
    have i' : Integrable (fun ω => (nearLoss X s ρ (y j + l) ω - nearLoss X s ρ (y j) ω) /
        Real.sqrt l) X.law :=
      i.mono' (((mloss _).sub (mloss _)).div_const _).aestronglyMeasurable (.of_forall le)
    refine ⟨i'.congr (diff j), ?_⟩
    have ae : (fun ω => |(nearLoss X s ρ (y j + l) ω - nearLoss X s ρ (y j) ω) / Real.sqrt l|)
        =ᵐ[X.law] fun ω => |F₀ j ω - Y₀ j ω| := by
      filter_upwards [diff j] with ω h
      rw [h]
    rw [← integral_congr_ae ae]
    refine (integral_mono i'.abs i le).trans ((integral_add (L1 _).1 (L1 _).1).trans_le ?_)
    linarith [(L1 (y j + l)).2, (L1 (y j)).2]
  have D8 (j : ℕ) : Integrable (fun ω => |F₀ j ω - Y₀ j ω| ^ 8) X.law ∧
      ∫ ω, |F₀ j ω - Y₀ j ω| ^ 8 ∂X.law ≤ K := by
    have n8 : Integrable (fun ω => |-nearLoss X s ρ (y j) ω| ^ 8) X.law ∧
        ∫ ω, |-nearLoss X s ρ (y j) ω| ^ 8 ∂X.law ≤ E₈ := by simpa only [abs_neg] using L8 (y j)
    obtain ⟨i, b⟩ := eighth_add (mloss (y j + l)).aestronglyMeasurable
      (mloss (y j)).neg.aestronglyMeasurable (L8 (y j + l)).1 (L8 (y j + l)).2 n8.1 n8.2
    have le (ω : S) : |(nearLoss X s ρ (y j + l) ω - nearLoss X s ρ (y j) ω) / Real.sqrt l| ^ 8 ≤
        |nearLoss X s ρ (y j + l) ω + (-nearLoss X s ρ (y j)) ω| ^ 8 := by
      rw [Pi.neg_apply, ← sub_eq_add_neg]
      exact pow_le_pow_left₀ (abs_nonneg _) (hdiv _) 8
    have i' : Integrable (fun ω => |(nearLoss X s ρ (y j + l) ω - nearLoss X s ρ (y j) ω) /
        Real.sqrt l| ^ 8) X.law :=
      i.mono' ((((mloss _).sub (mloss _)).div_const _).norm.pow_const 8).aestronglyMeasurable
        (.of_forall fun ω => by rw [Real.norm_of_nonneg (by positivity)]; exact le ω)
    have ae : (fun ω => |(nearLoss X s ρ (y j + l) ω - nearLoss X s ρ (y j) ω) / Real.sqrt l| ^ 8)
        =ᵐ[X.law] fun ω => |F₀ j ω - Y₀ j ω| ^ 8 := by
      filter_upwards [diff j] with ω h
      rw [h]
    refine ⟨i'.congr ae, ?_⟩
    rw [← integral_congr_ae ae]
    refine (integral_mono i' i le).trans (b.trans ?_)
    exact le_trans (by linarith) (le_max_right _ _)
  have F8 (j : ℕ) : Integrable (fun ω => |F₀ j ω| ^ 8) X.law ∧ ∫ ω, |F₀ j ω| ^ 8 ∂X.law ≤ K := by
    obtain ⟨i, b⟩ := increment_eighth (W := fun ω i => X.score 0 s 0 i ω) mscore hl (y j)
      (hO S X s s0.le 8 l (y j) (by norm_num) hl)
    exact ⟨i, b.trans ((le_max_right _ _).trans (le_max_left _ _))⟩
  -- the law of the evolved increments
  have law : HasLaw (fun z j => Z j z) (ν.map fun P j => increment l x j P) Q := by
    have hf : Measurable (fun (P : Profile ℝ) (j : ℕ) => increment l x j P) := by
      unfold Gaussian.increment; fun_prop
    have g : HasLaw (fun (P : Profile ℝ) (j : ℕ) => increment l x j P)
        (ν.map fun P j => increment l x j P) ν := ⟨hf.aemeasurable, rfl⟩
    refine (g.comp (inv.2 s s0.le).1).congr (Eventually.of_forall fun z => ?_)
    funext j
    simp [Z, Gaussian.increment, Ages.repin]
  have Z8 (j : ℕ) : Integrable (fun z => |Z j z| ^ 8) Q ∧ ∫ z, |Z j z| ^ 8 ∂Q ≤ K := by
    obtain ⟨i, b⟩ := increment_eighth (P := ν) (W := id)
      (fun i => (measurable_pi_apply i).aemeasurable)
      hl (y j) (upper 8 l (y j) (by norm_num) hl)
    have e : (fun z => |Z j z| ^ 8) = (fun P : Profile ℝ => |(P (y j + l) - P (y j)) /
        Real.sqrt l| ^ 8) ∘ fun z => repin (X.evolve s z.1 z.2) := by
      funext z; simp [Z, Gaussian.increment, Ages.repin, y]
    have h := (inv.2 s s0.le).1
    rw [e]
    exact ⟨h.integrable_comp i, (h.integral_comp i.aestronglyMeasurable).trans_le
      (b.trans ((le_max_left _ _).trans (le_max_left _ _)))⟩
  have mZ (j : ℕ) : AEMeasurable (Z j) Q := ((mW _).sub (mW _)).div_const _
  have ZF (j : ℕ) : Integrable (fun z : Profile ℝ × S => Z j z - F₀ j z.2) Q ∧
      ∫ z : Profile ℝ × S, |Z j z - F₀ j z.2| ∂Q ≤ J * (m:ℝ) ^ (-(1:ℝ)/8) := by
    have h := block_first (P := Q) (b := J / A)
      (W := fun i (z : Profile ℝ × S) => X.evolve s z.1 z.2 i - X.score 0 s 0 i z.2) l hl (y j)
      fun i => by
        obtain ⟨a, b⟩ := grad S X ν s A hν (by linarith) hA i
        have e (z : Profile ℝ × S) : (X.evolve s z.1 z.2 (i+1) - X.score 0 s 0 (i+1) z.2) -
            (X.evolve s z.1 z.2 i - X.score 0 s 0 i z.2) =
            (X.evolve s z.1 z.2 (i+1) - X.evolve s z.1 z.2 i) -
              (X.score 0 s 0 (i+1) z.2 - X.score 0 s 0 i z.2) := by ring
        simp only [e]
        exact ⟨a, b⟩
    have e (z : Profile ℝ × S) : ((X.evolve s z.1 z.2 (y j + l) - X.score 0 s 0 (y j + l) z.2) -
        (X.evolve s z.1 z.2 (y j) - X.score 0 s 0 (y j) z.2)) / Real.sqrt l =
        Z j z - F₀ j z.2 := by
      simp only [Z, Gaussian.increment, F₀, y]; ring
    simp only [e] at h
    refine ⟨h.1, h.2.trans_eq ?_⟩
    rw [neg_div, Real.rpow_neg m0.le, hAdef]; field_simp
  refine ⟨Profile ℝ × S, inferInstance, Q, inferInstance, Z, fun j z => Y₀ j z.2, law,
    fun j => (mY₀ j).comp_quasiMeasurePreserving snd.quasiMeasurePreserving, ?_, ?_, ?_⟩
  all_goals
    have main (j : ℕ) := one_block (P := Q) (Z := Z j) (F := fun z => F₀ j z.2)
      (Y := fun z => Y₀ j z.2) (a := J * (m:ℝ) ^ (-(1:ℝ)/8))
      (b := 2 * E₁ * (m:ℝ) ^ (-(1:ℝ)/8)) (by positivity) (by positivity) hK (mZ j)
      ((mF₀ j).comp_quasiMeasurePreserving snd.quasiMeasurePreserving)
      ((mY₀ j).comp_quasiMeasurePreserving snd.quasiMeasurePreserving) (ZF j)
      ⟨(down (D1 j).1).1, (down (D1 j).1.abs).2.trans_le (D1 j).2⟩ (Z8 j)
      ⟨(down (F8 j).1).1, (down (F8 j).1).2.trans_le (F8 j).2⟩
      ⟨(down (D8 j).1).1, (down (D8 j).1).2.trans_le (D8 j).2⟩
  · intro j
    refine ⟨(main j).1, (main j).2.1.trans ?_⟩
    have e : (J * (m:ℝ) ^ (-(1:ℝ)/8) + 2 * E₁ * (m:ℝ) ^ (-(1:ℝ)/8)) ^ ((2:ℝ)/7) =
        G ^ ((2:ℝ)/7) * (m:ℝ) ^ (-(1:ℝ)/28) := by
      rw [← add_mul, Real.mul_rpow hG.le (by positivity), ← Real.rpow_mul m0.le]
      norm_num [G]
    rw [e]
    calc _ = B * (m:ℝ) ^ (-(1:ℝ)/28) := by simp only [B]; ring
      _ ≤ _ := by gcongr; exact le_max_left _ _
  · exact fun j => ⟨(main j).2.2.1, (main j).2.2.2.trans (le_max_right _ _)⟩
  · intro i j hij
    clear main
    have h := confined_indep X.clocks (sites_disjoint hl rle x hij) (X.physical s)
      (y := y i + l) (y' := y i) (z := y j + l) (z' := y j) (r := ρ)
      (fun a ha => sites_right (dist a _ ha)) (fun a ha => sites_left (dist a _ ha))
      (fun a ha => sites_right (dist a _ ha)) (fun a ha => sites_left (dist a _ ha))
    have g : Measurable fun t : ℝ => X.d * t / Real.sqrt l := by fun_prop
    have h := (h.comp g g).congr (f' := Y₀ i) (g' := Y₀ j)
      (.of_forall fun ω => by simp only [Function.comp, Y₀, near]; ring)
      (.of_forall fun ω => by simp only [Function.comp, Y₀, near]; ring)
    exact indep_snd (mY₀ i) (mY₀ j) h

end TetrominoDeposition.Mix
