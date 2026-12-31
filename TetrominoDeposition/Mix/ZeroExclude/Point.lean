/-
Le Chen. From `ZeroStationary` to `ZeroExclusion`, step 5: at the times at which the mean size of
the score is comparable to D(T), with a fixed probability every path from a short interval loses a
fixed multiple of D(T).
-/
module

public import TetrominoDeposition.Mix.ZeroExclude.Cost

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Mix.ZeroExclude

open Graphical ZeroTails ZeroRays

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **A variable that is of size D in the mean and rarely above D/24 is often below -D/4.** -/
theorem low_mass {K : ℝ} (hK : 0 ≤ K) : ∃ δ : ℝ, 0 < δ ∧ ∀ (D : ℝ) (X : Ω → ℝ), 0 < D →
    Integrable X P → 7 / 8 * D ≤ ∫ ω, |X ω| ∂P → Integrable (fun ω => X ω ^ 2) P →
      ∫ ω, X ω ^ 2 ∂P ≤ K * D ^ 2 → P.real {ω | 1 / 24 * D < X ω} ≤ δ →
        2 * δ ≤ P.real {ω | X ω < -(1 / 4 * D)} := by
  let a := 24 * (K + 1)
  have ha : 0 < a := by positivity
  refine ⟨1 / (24 * a),by positivity,fun D X hD iX big iS size rare => ?_⟩
  let E := toMeasurable P {ω | 1 / 24 * D < X ω}
  let F := toMeasurable P {ω | X ω < -(1 / 4 * D)}
  have mE : MeasurableSet E := measurableSet_toMeasurable _ _
  have mF : MeasurableSet F := measurableSet_toMeasurable _ _
  have pE : P.real E ≤ 1 / (24 * a) := by
    rw [measureReal_def, measure_toMeasurable]; exact rare
  have pF : P.real F = P.real {ω | X ω < -(1 / 4 * D)} := by
    rw [measureReal_def, measure_toMeasurable]; rfl
  have aD : 0 < a * D := mul_pos ha hD
  have iE : Integrable (E.indicator fun _ => a * D) P := (integrable_const _).indicator mE
  have iF : Integrable (F.indicator fun _ => a * D) P := (integrable_const _).indicator mF
  have point (ω : Ω) : |X ω| ≤ 7 / 24 * D + E.indicator (fun _ => a * D) ω +
      F.indicator (fun _ => a * D) ω + X ω ^ 2 / (a * D) := by
    have h₁ : 0 ≤ E.indicator (fun _ => a * D) ω := indicator_nonneg (fun _ _ => aD.le) _
    have h₂ : 0 ≤ F.indicator (fun _ => a * D) ω := indicator_nonneg (fun _ _ => aD.le) _
    have h₃ : 0 ≤ X ω ^ 2 / (a * D) := by positivity
    have h₄ : |X ω| ≤ a * D + X ω ^ 2 / (a * D) := by
      rcases le_total |X ω| (a * D) with h₅ | h₅
      · linarith
      · have : |X ω| ≤ X ω ^ 2 / (a * D) := by
          rw [le_div_iff₀ aD, ← sq_abs, sq]
          exact mul_le_mul_of_nonneg_left h₅ (abs_nonneg _)
        linarith
    by_cases hE : ω ∈ E
    · rw [indicator_of_mem hE]; linarith
    by_cases hF : ω ∈ F
    · rw [indicator_of_mem hF]; linarith
    have j₁ : X ω ≤ 1 / 24 * D := not_lt.mp fun h => hE (subset_toMeasurable P _ h)
    have j₂ : -(1 / 4 * D) ≤ X ω := not_lt.mp fun h => hF (subset_toMeasurable P _ h)
    have : |X ω| ≤ 7 / 24 * D := abs_le.mpr ⟨by linarith,by linarith⟩
    linarith
  have total := integral_mono iX.abs
    ((((integrable_const _).add iE).add iF).add (iS.div_const (a * D))) point
  have e₁ := integral_add (((integrable_const (μ := P) (7 / 24 * D)).add iE).add iF)
    (iS.div_const (a * D))
  have e₂ := integral_add ((integrable_const (μ := P) (7 / 24 * D)).add iE) iF
  have e₃ := integral_add (integrable_const (μ := P) (7 / 24 * D)) iE
  simp only [Pi.add_apply] at e₁ e₂ e₃ total
  rw [e₁, e₂, e₃, integral_indicator_const _ mE, integral_indicator_const _ mF,
    integral_div] at total
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at total
  have h₁ : P.real E * (a * D) ≤ 1 / 24 * D := by
    calc _ ≤ 1 / (24 * a) * (a * D) := by gcongr
      _ = _ := by field_simp
  have h₂ : (∫ ω, X ω ^ 2 ∂P) / (a * D) ≤ 1 / 24 * D := by
    rw [div_le_iff₀ aD]
    calc _ ≤ K * D ^ 2 := size
      _ ≤ (K + 1) * D ^ 2 := by gcongr; linarith
      _ = _ := by simp only [a]; ring
  rw [← pF]
  have h₃ : 1 / 2 * D ≤ P.real F * (a * D) := by linarith
  have h₄ : 1 / 2 ≤ P.real F * a := le_of_mul_le_mul_right (by linarith) hD
  calc 2 * (1 / (24 * a)) = 1 / 12 / a := by field_simp; norm_num
    _ ≤ 1 / 2 / a := by gcongr; norm_num
    _ ≤ P.real F := (div_le_iff₀ ha).mpr h₄

variable {N : Ω → Counts} {W : Ω → Noise} {g : ℝ → ℝ} {b ν η : ℝ}

lemma straight_evolve (n : Counts) (w : Noise) (v : ℝ) (y : ℤ) (T : Time) (hn : good n) :
    evolveAt n w v T 0 y = straight n w v y 0 T := by
  have h₁ := straight_greatest hn w v y 0 T
  have h₂ := (best_greatest hn w (fun i => (0 : Profile ℝ) i + v * i) y 0 T).2
  have e : best n w (fun i => (0 : Profile ℝ) i + v * i) y 0 T =
      evolve n w T (fun i => (0 : Profile ℝ) i + v * i) y := by
    rw [evolve, Real.toNNReal_coe, best]
  rw [evolveAt, ← e]
  refine le_antisymm ?_ ?_
  · obtain ⟨p,hp,h⟩ := h₂.1
    have := h₁.2 (mem_image_of_mem _ hp)
    rw [← h]
    simp only [Pi.zero_apply] at this ⊢
    linarith
  · obtain ⟨p,hp,h⟩ := h₁.1
    have := h₂.2 (mem_image_of_mem _ hp)
    rw [← h]
    simp only [Pi.zero_apply] at this ⊢
    linarith

/-- The change of a function over [-m,m] is at most the sum of its bonds. -/
lemma bond_sum (f : ℤ → ℝ) (m : ℕ) {y : ℤ} (hy : |y| ≤ m) :
    |f y - f 0| ≤ ∑ i ∈ Finset.Ico (-(m : ℤ)) m, |f (i + 1) - f i| := by
  have up (a : ℤ) (l : ℕ) : |f (a + l) - f a| ≤ ∑ i ∈ Finset.Ico a (a + l), |f (i + 1) - f i| := by
    induction l with
    | zero => simp
    | succ l ih =>
      have e : Finset.Ico a (a + (l + 1 : ℕ)) = insert (a + l) (Finset.Ico a (a + l)) := by
        ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; push_cast; omega
      rw [e, Finset.sum_insert (by simp)]
      have := abs_sub_le (f (a + l + 1)) (f (a + l)) (f a)
      push_cast
      rw [← add_assoc]
      linarith
  obtain ⟨h₁,h₂⟩ := abs_le.mp hy
  rcases le_total 0 y with h | h
  · obtain ⟨l,rfl⟩ := Int.eq_ofNat_of_zero_le h
    have := up 0 l
    rw [zero_add] at this
    refine this.trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => abs_nonneg _)
    exact Finset.Ico_subset_Ico (by omega) h₂
  · obtain ⟨l,hl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -y by omega)
    have := up y l
    rw [← hl, add_neg_cancel, abs_sub_comm] at this
    refine this.trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => abs_nonneg _)
    exact Finset.Ico_subset_Ico h₁ (by omega)

/-- **All paths from a short interval lose a multiple of D(T), with a fixed probability.** -/
theorem point (h : BrownianClocks P N W) (hη : 0 < η) (ht : Tails g P N W b ν η)
    (hp : Paths g P N W b ν η)
    (cost : ∀ A ε δ : ℝ, 0 ≤ A → 0 < ε → 0 < δ → ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ T : Time, T₀ ≤ T →
      P.real (costly g P N W b ν A ε (fun d => η / 4 * |d|) T) ≤ δ)
    {G : ℝ} (hG : 0 ≤ G) (grad : ∀ (T : Time) (i : ℤ),
      Integrable (fun ω => evolveAt (N ω) (W ω) b T 0 (i + 1) - evolveAt (N ω) (W ω) b T 0 i) P ∧
      ∫ ω, |evolveAt (N ω) (W ω) b T 0 (i + 1) - evolveAt (N ω) (W ω) b T 0 i| ∂P ≤ G) :
    ∃ ρ δ T₀ : ℝ, 0 < ρ ∧ 0 < δ ∧ 1 ≤ T₀ ∧ ∀ T : Time, T₀ ≤ T →
      scale g P N W b T = 1 + scoreMean g P N W b T →
        P.real {ω | ∃ (y x : ℤ) (q : ℝ), Hop (N ω) (W ω) 0 T y x q ∧
          |(y : ℝ)| ≤ ρ * scale g P N W b T ∧
            -(1 / 8 * scale g P N W b T) < rew g b 0 T y x q} ≤ 1 - δ := by
  obtain ⟨one,-,-,grow,-⟩ := Speed.affineTimes _ hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1
  have one' : ∀ T : ℝ, 1 ≤ T → 1 ≤ scale g P N W b T := one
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
  have D8 : 8 ≤ scale g P N W b T := big T t₄
  have hcost := dear T t₃
  obtain ⟨-,far,-⟩ := tail T t₂ z hz1
  obtain ⟨iS,sS⟩ := second T t₁ 0 (by rw [abs_zero]; positivity)
  set D := scale g P N W b T
  have D0 : 0 < D := by linarith
  let c₀ (ω : Ω) : ℝ := centred g b ν 0 (N ω) (W ω) 0 T
  have size : ∫ ω, |c₀ ω| ∂P = D - 1 := by
    rw [record, add_sub_cancel_left, scoreMean]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp [c₀, centred]
  have rare : P.real {ω | 1 / 24 * D < c₀ ω} ≤ δ := by
    have sub : ∀ᵐ ω ∂P, ω ∈ {ω | 1 / 24 * D < c₀ ω} →
        ω ∈ costly g P N W b ν (2 * z / η) (1 / 24) (fun d => η / 4 * |d|) T ∪
          {ω | ∃ (x : ℤ) (q : ℝ), Hop (N ω) (W ω) 0 T 0 x q ∧
            z * D < rew g b 0 T 0 x q + η / 2 * |dis ν 0 T 0 x|} := by
      filter_upwards [paths_good h] with ω hω hc₀
      obtain ⟨x,q,hx,e⟩ := centred_path (g := g) (b := b) (ν := ν) (θ := 0) hω.1 (W ω) T 0
      have hc₁ : 1 / 24 * D < rew g b 0 T 0 x q := by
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
    |evolveAt (N ω) (W ω) b T 0 (i + 1) - evolveAt (N ω) (W ω) b T 0 i|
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
  have sub : ∀ᵐ ω ∂P, ω ∈ {ω | ∃ (y x : ℤ) (q : ℝ), Hop (N ω) (W ω) 0 T y x q ∧
      |(y : ℝ)| ≤ r * D ∧ -(1 / 8 * D) < rew g b 0 T y x q} →
        ω ∈ Lᶜ ∪ {ω | 1 / 8 * D ≤ Z ω} := by
    filter_upwards [paths_good h,same.mem_iff] with ω hω hL
    rintro ⟨y,x,q,hx,hy,hq⟩
    by_contra no
    simp only [mem_union, mem_compl_iff, not_or, not_not, mem_ofPred_eq, not_le] at no
    obtain ⟨n₁,n₂⟩ := no
    have n₃ : c₀ ω < -(1 / 4 * D) := hL.mp n₁
    have g₁ := centred_ge (g := g) (b := b) (ν := ν) (θ := 0) hω.1 hx
    have hy' : |y| ≤ (m : ℤ) := by
      have : y.natAbs ≤ m := Nat.le_floor (by rw [Nat.cast_natAbs, Int.cast_abs]; exact hy)
      rw [Int.abs_eq_natAbs]; exact_mod_cast this
    have g₂ := bond_sum (fun i => evolveAt (N ω) (W ω) b T 0 i) m hy'
    have g₃ : evolveAt (N ω) (W ω) b T 0 y - evolveAt (N ω) (W ω) b T 0 0 < 1 / 8 * D :=
      (le_abs_self _).trans_lt (g₂.trans_lt n₂)
    rw [straight_evolve _ _ _ _ _ hω.1, straight_evolve _ _ _ _ _ hω.1] at g₃
    simp only [c₀, centred, add_zero, mul_zero] at n₃ g₁
    linarith
  refine (real_mono sub).trans ((measureReal_union_le _ _).trans ?_)
  rw [probReal_compl_eq_one_sub (measurableSet_toMeasurable _ _)]
  linarith

end TetrominoDeposition.Mix.ZeroExclude
