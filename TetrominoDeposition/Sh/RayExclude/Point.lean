/-
Le Chen. T:sh-order, Q2 (E2 of P:sh-equilibrium), part D3. At the times at which the mean size
of the score is comparable to D(T), with a fixed probability every path from a short interval
loses a fixed multiple of D(T). The argument is that of `Mix.ZeroExclude.Point`. Book, Chapter
20.
-/
module

public import TetrominoDeposition.Sh.RayExclude.Cost
public import TetrominoDeposition.Mix.ZeroExclude.Point

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.RayExclude

open Graphical Cell Rays
open Mix.ZeroTails (rew dis)
open Mix.ZeroExclude (real_mono low_mass bond_sum)

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {b ν η : ℝ}

/-- The mean bond of the score, at every site and age. -/
lemma score_bond (h : Clocks P N) (b : ℝ) (T : Time) (i : ℤ) :
    Integrable (fun ω => anchorScore N T b (i + 1) ω - anchorScore N T b i ω) P ∧
      ∫ ω, |anchorScore N T b (i + 1) ω - anchorScore N T b i ω| ∂P ≤
        4 * anchorSpeed P N b + 2 * |b| := by
  refine ⟨(score_int h T b (i + 1)).sub (score_int h T b i), ?_⟩
  have m0 := (anchorBondMoment.{u} Ω P N h T b).2
  have hg : Measurable fun v : ℤ → ℝ × ℝ => |(v 0).1 - b| := by fun_prop
  have k := ((Equilibrium.ageField_law pathMaxima h T b i).comp hg).integral_eq
  have e₁ : ∫ ω, |anchorScore N T b (i + 1) ω - anchorScore N T b i ω| ∂P =
      ∫ ω, |(shift i (Equilibrium.ageField T b (N ω)) 0).1 - b| ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [search_event h] with ω hω
    rw [Equilibrium.score_flow scoreMaxima hω.1, Equilibrium.score_flow scoreMaxima hω.1]
    simp only [shift, Equilibrium.ageField, Speed.gradPair, Speed.grad, zero_add]
    push_cast
    congr 1
    ring
  rw [e₁]
  exact k.trans_le m0

/-- **All paths from a short interval lose a multiple of D(T), with a fixed probability.** -/
theorem point (h : Clocks P N) (hη : 0 < η) (ht : Tails P N b ν η)
    (hp : Paths P N b ν η)
    (cost : ∀ A ε δ : ℝ, 0 ≤ A → 0 < ε → 0 < δ → ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ T : Time, T₀ ≤ T →
      P.real (costly P N b ν A ε (fun d => η / 4 * |d|) T) ≤ δ)
    {G : ℝ} (hG : 0 ≤ G) (grad : ∀ (T : Time) (i : ℤ),
      Integrable (fun ω => anchorScore N T b (i + 1) ω - anchorScore N T b i ω) P ∧
      ∫ ω, |anchorScore N T b (i + 1) ω - anchorScore N T b i ω| ∂P ≤ G) :
    ∃ ρ δ T₀ : ℝ, 0 < ρ ∧ 0 < δ ∧ 1 ≤ T₀ ∧ ∀ T : Time, T₀ ≤ T →
      scale P N b T = 1 + scoreMean P N b T →
        P.real {ω | ∃ (y x : ℤ) (q : ℝ), Hop (N ω) 0 T y x q ∧
          |(y : ℝ)| ≤ ρ * scale P N b T ∧
            -(1 / 8 * scale P N b T) < rew (anchorSpeed P N) b 0 T y x q} ≤ 1 - δ := by
  obtain ⟨one,-,-,grow,-⟩ := Speed.affineTimes _ hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1
  have one' : ∀ T : ℝ, 1 ≤ T → 1 ≤ scale P N b T := one
  obtain ⟨K,T₁,hK,hT₁,second⟩ := centred_sq h ht one'
  obtain ⟨C,c,T₂,hC,hc,hT₂,tail⟩ := centred_up h ht one'
  obtain ⟨δ,hδ,mass⟩ := low_mass (P := P) hK
  obtain ⟨z,hz1,hz⟩ : ∃ z : ℝ, 1 ≤ z ∧ C * Real.exp (-(c * z)) ≤ δ / 2 := by
    have : Tendsto (fun z : ℝ => C * Real.exp (-(c * z))) atTop (𝓝 (C * 0)) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc)).const_mul C
    rw [mul_zero] at this
    obtain ⟨z,h₁,h₂⟩ := ((eventually_ge_atTop (1 : ℝ)).and
      (this.eventually_le_const (half_pos hδ))).exists
    exact ⟨z,h₁,h₂⟩
  obtain ⟨T₃,hT₃,dear⟩ := cost (2 * z / η) (1 / 24) (δ / 2) (by positivity) (by norm_num)
    (half_pos hδ)
  obtain ⟨T₄,big⟩ := eventually_atTop.mp (grow.eventually_ge_atTop 8)
  let r := δ / (16 * (G + 1))
  have hr : 0 < r := by positivity
  refine ⟨r,δ,max (max T₁ T₂) (max T₃ T₄),hr,hδ,
    (hT₁.trans (le_max_left _ _)).trans (le_max_left _ _),fun T hT record => ?_⟩
  have t₁ : T₁ ≤ T := ((le_max_left _ _).trans (le_max_left _ _)).trans hT
  have t₂ : T₂ ≤ T := ((le_max_right _ _).trans (le_max_left _ _)).trans hT
  have t₃ : T₃ ≤ T := ((le_max_left _ _).trans (le_max_right _ _)).trans hT
  have t₄ : T₄ ≤ T := ((le_max_right _ _).trans (le_max_right _ _)).trans hT
  have D8 : 8 ≤ scale P N b T := big T t₄
  have hcost := dear T t₃
  obtain ⟨-,far,-⟩ := tail T t₂ z hz1
  obtain ⟨iS,sS⟩ := second T t₁ 0 (by rw [abs_zero]; positivity)
  set D := scale P N b T
  have D0 : 0 < D := by linarith
  let c₀ (ω : Ω) : ℝ := centred P N b ν 0 ω 0 T
  have size : ∫ ω, |c₀ ω| ∂P = D - 1 := by
    rw [record, add_sub_cancel_left, scoreMean]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp [c₀, centred, Real.toNNReal_coe]
  have rare : P.real {ω | 1 / 24 * D < c₀ ω} ≤ δ := by
    have sub : ∀ᵐ ω ∂P, ω ∈ {ω | 1 / 24 * D < c₀ ω} →
        ω ∈ costly P N b ν (2 * z / η) (1 / 24) (fun d => η / 4 * |d|) T ∪
          {ω | ∃ (x : ℤ) (q : ℝ), Hop (N ω) 0 T 0 x q ∧
            z * D < rew (anchorSpeed P N) b 0 T 0 x q + η / 2 * |dis ν 0 T 0 x|} := by
      filter_upwards [search_event h] with ω hω hc₀
      obtain ⟨x,q,hx,e⟩ := centred_path (P := P) (b := b) (ν := ν) (φ := 0) hω.1 T 0
      have hc₁ : 1 / 24 * D < rew (anchorSpeed P N) b 0 T 0 x q := by
        have : 1 / 24 * D < c₀ ω := hc₀
        simp only [c₀] at this
        rw [e] at this; linarith
      have d₁ : dis ν 0 T 0 x = x - ν * T := by simp [dis]
      by_cases hx' : |(x : ℝ) - ν * T| ≤ 2 * z / η * D
      · refine .inl ⟨0,x,q,hx,by simp only [Int.cast_zero, abs_zero]; positivity,hx',?_⟩
        exact hc₁.trans_le (le_add_of_nonneg_right (by positivity))
      · refine .inr ⟨x,q,hx,?_⟩
        push Not at hx'
        have : z * D < η / 2 * |dis ν 0 T 0 x| := by
          rw [d₁]
          calc z * D = η / 2 * (2 * z / η * D) := by field_simp
            _ < _ := by gcongr
        have : 0 < 1 / 24 * D := by positivity
        linarith
    refine (real_mono sub).trans ((measureReal_union_le _ _).trans ?_)
    linarith
  have low := mass D c₀ D0 (centred_int h 0 0 T) (by rw [size]; linarith) iS sS rare
  let m : ℕ := ⌊r * D⌋₊
  have hm : (m : ℝ) ≤ r * D := Nat.floor_le (by positivity)
  let V (i : ℤ) (ω : Ω) : ℝ :=
    |anchorScore N T b (i + 1) ω - anchorScore N T b i ω|
  let Z (ω : Ω) : ℝ := ∑ i ∈ Finset.Ico (-(m : ℤ)) m, V i ω
  have iZ : Integrable Z P := integrable_finsetSum _ fun i _ => (grad T i).1.abs
  have mZ : ∫ ω, Z ω ∂P ≤ 1 / 8 * D * δ := by
    simp only [Z]
    rw [integral_finsetSum _ fun i _ => (grad T i).1.abs]
    calc _ ≤ ∑ _i ∈ Finset.Ico (-(m : ℤ)) m, G := Finset.sum_le_sum fun i _ => (grad T i).2
      _ = 2 * m * G := by
        rw [Finset.sum_const, Int.card_Ico, nsmul_eq_mul]
        have : ((m : ℤ) - -(m : ℤ)).toNat = 2 * m := by omega
        rw [this]; push_cast; ring
      _ ≤ 2 * (r * D) * (G + 1) := by gcongr; linarith
      _ = 1 / 8 * D * δ := by simp only [r]; field_simp; norm_num
  have steep : P.real {ω | 1 / 8 * D ≤ Z ω} ≤ δ := by
    have := mul_meas_ge_le_integral_of_nonneg (ae_of_all P fun ω =>
      (Finset.sum_nonneg fun i _ => abs_nonneg _ : 0 ≤ Z ω)) iZ (1 / 8 * D)
    exact le_of_mul_le_mul_left (this.trans mZ) (by positivity)
  let L := toMeasurable P {ω | c₀ ω < -(1 / 4 * D)}
  have pL : 2 * δ ≤ P.real L := by
    rw [measureReal_def, measure_toMeasurable]; exact low
  have mc : NullMeasurableSet {ω | c₀ ω < -(1 / 4 * D)} P :=
    nullMeasurableSet_lt (centred_int h 0 0 T).aemeasurable aemeasurable_const
  have same : L =ᵐ[P] {ω | c₀ ω < -(1 / 4 * D)} := mc.toMeasurable_ae_eq
  have sub : ∀ᵐ ω ∂P, ω ∈ {ω | ∃ (y x : ℤ) (q : ℝ), Hop (N ω) 0 T y x q ∧
      |(y : ℝ)| ≤ r * D ∧ -(1 / 8 * D) < rew (anchorSpeed P N) b 0 T y x q} →
        ω ∈ Lᶜ ∪ {ω | 1 / 8 * D ≤ Z ω} := by
    filter_upwards [search_event h,same.mem_iff] with ω hω hL
    rintro ⟨y,x,q,hx,hy,hq⟩
    by_contra no
    simp only [mem_union, mem_compl_iff, not_or, not_not, mem_ofPred_eq, not_le] at no
    obtain ⟨n₁,n₂⟩ := no
    have n₃ : c₀ ω < -(1 / 4 * D) := hL.mp n₁
    have g₁ := centred_ge (P := P) (b := b) (ν := ν) (φ := 0) hω.1 hx
    have hy' : |y| ≤ (m : ℤ) := by
      have : y.natAbs ≤ m := Nat.le_floor (by rw [Nat.cast_natAbs, Int.cast_abs]; exact hy)
      rw [Int.abs_eq_natAbs]; exact_mod_cast this
    have g₂ := bond_sum (fun i => anchorScore N T b i ω) m hy'
    have g₃ : anchorScore N T b y ω - anchorScore N T b 0 ω < 1 / 8 * D :=
      (le_abs_self _).trans_lt (g₂.trans_lt n₂)
    simp only [c₀, centred, add_zero, mul_zero] at n₃ g₁
    linarith
  refine (real_mono sub).trans ((measureReal_union_le _ _).trans ?_)
  rw [probReal_compl_eq_one_sub (measurableSet_toMeasurable _ _)]
  linarith

end TetrominoDeposition.Sh.RayExclude
