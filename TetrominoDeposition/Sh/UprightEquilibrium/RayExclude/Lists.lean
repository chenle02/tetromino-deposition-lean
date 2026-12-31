/- Le Chen. I2, L:sh-i2. Adapted from Sh/RayExclude/Lists for move reward 3/4. -/
module

public import TetrominoDeposition.Sh.UprightEquilibrium.RayExclude.Found
public import TetrominoDeposition.Sh.UprightEquilibrium.RayExclude.Point
public import TetrominoDeposition.Mix.ZeroExclude.Lists

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Upright.Equilibrium.RayExclude

open Graphical Cell Rays Speed.RaysFinish
open Mix.ZeroTails (rew dis level level_lt)
open Mix.ZeroExclude (ages ages_mono ages_succ pay pay_in pay_out pay_meas pay_abs
  pay_mean area dearLevel short lossLevel mid)

universe v

section Slabs

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {T : Time}

/-- The event `found` in the slab over (j T,(j+1) T], about the site p. -/
def shown (R : Set (ℤ × ℤ)) (lev : ℤ → ℤ → ℝ) (N : Ω → Counts) (T : Time)
    (j : ℕ) (p : ℤ) : Set Ω :=
  N ⁻¹' found {e | (e.1 - p,e.2 - p) ∈ R} (fun y x => lev (y - p) (x - p)) (ages T j)
    (ages T (j+1))

variable {R : Set (ℤ × ℤ)} {lev : ℤ → ℤ → ℝ}

lemma shown_prob (h : Clocks P N) (j : ℕ) (p : ℤ) :
    P (shown R lev N T j p) = P (N ⁻¹' found R lev 0 T) := by
  rw [shown, ages_succ, found_prob h]

omit [MeasurableSpace Ω] in
lemma shown_out {ω : Ω} (hω : good (N ω)) {j : ℕ} {p y x : ℤ} {q : ℝ}
    (no : ω ∉ shown R lev N T j p) (hop : Hop (N ω) (ages T j) (ages T (j+1)) y x q)
    (hR : (y - p,x - p) ∈ R) : q ≤ lev (y - p) (x - p) := by
  by_contra hq
  refine no ?_
  rw [shown, mem_preimage, mem_found hω (ages_mono (Nat.le_succ j))]
  exact ⟨y,x,q,hR,not_le.mp hq,hop⟩

/-- Along every fixed list the slabs are independent. -/
lemma pay_indep (h : Clocks P N) (κ : ℝ) (k : ℕ) (p : Fin k → ℤ) :
    iIndepFun (fun i : Fin k => Mix.ZeroExclude.pay κ (shown R lev N T (k - 1 - i) (p i))) P := by
  have inj : Injective fun i : Fin k => k - 1 - (i : ℕ) := fun i j hij => by
    have := i.2; have := j.2; simp only at hij; ext; omega
  rw [iIndepFun_iff_iIndep]
  have hs := slab_indep h (ages_mono (T := T))
  rw [iIndepFun_iff_iIndep] at hs
  refine iIndep_of_iIndep_of_le (hs.precomp inj) fun i => ?_
  exact measurable_iff_comap_le.mp (pay_meas κ found_slab)

end Slabs

/-- **A path in the strip follows a list that pays**, if no displacement is dear. -/
theorem listed {Ω : Type*} {N : Ω → Counts} {g : ℝ → ℝ} {b ν η : ℝ} {ω : Ω}
    (hω : good (N ω)) {T : Time} {t : ℝ} (Tt : (T : ℝ) = t) {k : ℕ} (hk : 1 ≤ k)
    {C V D ρ κ ε : ℝ} (D0 : 0 < D) (hη : 0 < η) (hρ : 0 < ρ) (hV : 1 ≤ V)
    (ρD : 1 ≤ ρ * D) (D1 : 1 ≤ D) (h₁ : ε ≤ κ) (h₂ : ε ≤ 1 / k) {cs : List ℤ} {x : ℤ} {q : ℝ}
    (route : Walk (N ω) (ages T 0) (ages T k) 0 cs x q)
    (low : -(C * V * D) ≤ q + b * x - k * t * g b)
    (near : ∀ i ≤ k, ∀ (l₁ l₂ : List ℤ) (z : ℤ) (q₁ q₂ : ℝ),
      Walk (N ω) (ages T i) (ages T k) 0 l₁ z q₁ →
      Walk (N ω) (ages T 0) (ages T i) z l₂ x q₂ → cs = l₁ ++ l₂ →
        |(z : ℝ) - ν * (k * t - i * t)| ≤ C * V * D)
    (no : ∀ i : Fin k, ω ∉ shown (area ν (C * V + 2) D T) (dearLevel g b ν ε η D T) N T
      (k - 1 - i) ⌊((i : ℕ) : ℝ) * t * ν⌋) :
    ω ∈ large ρ (adjust C η * V) fun (i : Fin k) j =>
      Mix.ZeroExclude.pay κ (shown (short (2 * ρ) D) (lossLevel g b D T) N T (k - 1 - i) (mid t ν ρ D i j)) := by
  obtain ⟨p,r,p0,pk,site,hops,sum⟩ := chain_cuts (ages_mono (T := T)) k
    (S := fun i z => |(z : ℝ) - ν * (k * t - i * t)| ≤ C * V * D) route
    near
  have place (i : ℕ) (hi : i ≤ k) : |(p i : ℝ) - i * t * ν| ≤ C * V * D := by
    have := site i hi
    rw [Nat.cast_sub hi] at this
    convert this using 2; ring
  let f (i : Fin k) : ℝ := r i + b * ((p (i+1) : ℝ) - p i)
  have total : ∑ i, f i = q + b * x := by
    simp only [f]
    rw [Finset.sum_add_distrib, sum, ← Finset.mul_sum,
      Fin.sum_univ_eq_sum_range (fun i => (p (i+1) : ℝ) - p i) k,
      Finset.sum_range_sub (fun i => (p i : ℝ)), p0, pk]
    simp
  have lowf : -(C * V * D) ≤ (∑ i, f i) - k * (t * g b) := by
    rw [total]
    have : (k : ℝ) * t * g b = k * (t * g b) := mul_assoc _ _ _
    linarith
  have disf (i : Fin k) (c : ℤ) :
      dis ν 0 T (p i - c) (p (i+1) - c) = (p (i+1) : ℝ) - p i - ν * t := by
    simp only [dis, Tt]; push_cast; ring
  have rewf (i : Fin k) (c : ℤ) {e : ℝ} (hr : r i ≤ Mix.ZeroTails.level g b 0 T (p i - c) (p (i+1) - c) e) :
      f i - t * g b ≤ e := by
    simp only [Mix.ZeroTails.level, Tt, NNReal.coe_zero] at hr
    push_cast at hr
    simp only [f]
    linarith
  have cheap (i : Fin k) :
      f i - t * g b + η / 4 * |(p (i+1) : ℝ) - p i - ν * t| ≤ ε * D := by
    let c := ⌊((i : ℕ) : ℝ) * t * ν⌋
    have c₁ : (c : ℝ) ≤ (i : ℕ) * t * ν := Int.floor_le _
    have c₂ : ((i : ℕ) : ℝ) * t * ν < c + 1 := Int.lt_floor_add_one _
    have a₁ := abs_le.mp (place i i.2.le)
    have a₂ := abs_le.mp (place (i+1) i.2)
    push_cast at a₂
    have mem : (p i - c,p (i+1) - c) ∈ area ν (C * V + 2) D T := by
      refine ⟨?_,?_⟩
      · push_cast
        rw [abs_le]; constructor <;> nlinarith [a₁.1, a₁.2]
      · push_cast
        rw [abs_le, Tt]; constructor <;> nlinarith [a₂.1, a₂.2]
    have out : ω ∉ shown (area ν (C * V + 2) D T) (dearLevel g b ν ε η D T) N T
        (k - 1 - i) c := no i
    have := rewf i c (shown_out hω out (hops i) mem)
    rw [disf] at this
    linarith
  let z := pos ν t D p
  have z0 : z 0 = 0 := by simp [z, pos, p0]
  have gap (i : ℕ) : |z (i+1) - z i| * D = |(p (i+1) : ℝ) - p i - ν * t| := by
    have e : |z (i+1) - z i| * D = |(z (i+1) - z i) * D| := by rw [abs_mul, abs_of_pos D0]
    rw [e]
    congr 1
    simp only [z, pos]
    field_simp
    push_cast
    ring
  refine ⟨z,z0,variation hk D0 hη hV _ lowf fun i => ?_,sum_follow D0 hV _ lowf fun i => ?_⟩
  · rw [gap]
    refine (cheap i).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left h₂ D0.le
  · obtain ⟨_,_,close,_⟩ := Speed.listCount ρ hρ
    let j := Speed.follow ρ z i
    have c₀ := close_centre D0 p i j (close z z0 i)
    have c₁ : (mid t ν ρ D i j : ℝ) ≤ (i : ℕ) * t * ν + ρ * j * D := Int.floor_le _
    have c₂ : ((i : ℕ) : ℝ) * t * ν + ρ * j * D < mid t ν ρ D i j + 1 := Int.lt_floor_add_one _
    change f i - t * g b ≤ D * Mix.ZeroExclude.pay κ (shown (short (2 * ρ) D) (lossLevel g b D T) N T
      (k - 1 - i) (mid t ν ρ D i j)) ω
    by_cases hF : ω ∈ shown (short (2 * ρ) D) (lossLevel g b D T) N T (k - 1 - i)
        (mid t ν ρ D i j)
    · rw [pay_in hF]
      have := cheap i
      have a₁ : 0 ≤ η / 4 * |(p (i+1) : ℝ) - p i - ν * t| := by positivity
      have a₂ : ε * D ≤ D * κ := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left h₁ D0.le
      linarith
    · rw [pay_out hF]
      have mem : (p i - mid t ν ρ D i j,p (i+1) - mid t ν ρ D i j) ∈ short (2 * ρ) D := by
        change |((p i - mid t ν ρ D i j : ℤ) : ℝ)| ≤ 2 * ρ * D
        push_cast
        have a := abs_le.mp c₀
        rw [mul_assoc, abs_le]
        constructor <;> linarith [a.1, a.2]
      have := rewf i _ (shown_out hω hF (hops i) mem)
      linarith

/-- **No path pays.** At the slope b of an affine piece the cost of a displacement and the loss of
the paths from a short interval contradict the path in the strip. -/
theorem no_piece {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} {b ν η : ℝ} (h : Clocks P N)
    (hη : 0 < η) (hp : Paths P N b ν η)
    (cost : ∀ A ε δ : ℝ, 0 ≤ A → 0 < ε → 0 < δ → ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ T : Time, T₀ ≤ T →
      P.real (costly P N b ν A ε (fun d => η / 4 * |d|) T) ≤ δ)
    (loss : ∃ ρ δ T₀ : ℝ, 0 < ρ ∧ 0 < δ ∧ 1 ≤ T₀ ∧ ∀ T : Time, T₀ ≤ T →
      Rays.scale P N b T = 1 + scoreMean P N b T →
        P.real {ω | ∃ (y x : ℤ) (q : ℝ), Hop (N ω) 0 T y x q ∧
          |(y : ℝ)| ≤ ρ * Rays.scale P N b T ∧
            -(1 / 8 * Rays.scale P N b T) < rew (Growth.speed P N) b 0 T y x q} ≤ 1 - δ) : False := by
  obtain ⟨m₁,m₂,m₃,m₄,C,hC,strip⟩ := hp
  obtain ⟨one,-,grow,big,rec⟩ := Speed.affineTimes _ m₁ m₂ m₃ m₄
  obtain ⟨ρ₀,δ,T₁,hρ₀,hδ,hT₁,loss⟩ := loss
  let ρ := ρ₀ / 2
  have hρ : 0 < ρ := half_pos hρ₀
  have ha : 0 < adjust C η := hC.trans_le (le_max_left _ _)
  obtain ⟨k,hk,bar⟩ := Speed.listBarrier_of.{v} Speed.listCount Speed.negativeDriftSum
    ρ (adjust C η) (δ / 16) 1 (Real.exp 1) hρ ha (by positivity) one_pos
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast hk
  let V := (k : ℝ) ^ ((3 : ℝ) / 4)
  have hV : 1 ≤ V := Real.one_le_rpow (by exact_mod_cast hk) (by norm_num)
  let κ := min (δ / 16) 1
  have hκ : 0 < κ := lt_min (by positivity) one_pos
  let ε := min κ (1 / k)
  have hε : 0 < ε := lt_min hκ (by positivity)
  obtain ⟨T₂,hT₂,dear⟩ := cost (C * V + 2) ε (1 / 8 / k) (by positivity) hε (by positivity)
  have many : Tendsto (fun t : ℝ => (k : ℝ) * t) atTop atTop :=
    tendsto_id.const_mul_atTop hk0
  obtain ⟨T₃,late⟩ := eventually_atTop.mp
    ((many.eventually strip).and (big.eventually_ge_atTop (1 / ρ)))
  obtain ⟨t,ht,ht1,record⟩ := rec (max T₁ (max T₂ T₃))
  let T : Time := ⟨t,zero_le_one.trans ht1⟩
  have Tt : (T : ℝ) = t := rfl
  have t₁ : T₁ ≤ T := (le_max_left _ _).trans ht
  have t₂ : T₂ ≤ T := ((le_max_left _ _).trans (le_max_right _ _)).trans ht
  have t₃ : T₃ ≤ t := ((le_max_right _ _).trans (le_max_right _ _)).trans ht
  obtain ⟨strip,Dρ⟩ := late t t₃
  obtain ⟨E,-,hE,inside⟩ := strip 0 (.inl rfl)
  have D1 : 1 ≤ Rays.scale P N b T := one t ht1
  have Dρ : 1 / ρ ≤ Rays.scale P N b T := Dρ
  have dear := dear T t₂
  have loss := loss T t₁ record
  have wide : Rays.scale P N b (k * t) ≤ V * Rays.scale P N b T :=
    grow t ht1 k (by exact_mod_cast hk)
  set D := Rays.scale P N b T
  have D0 : 0 < D := zero_lt_one.trans_le D1
  have ρD : 1 ≤ ρ * D := by
    rw [div_le_iff₀ hρ] at Dρ; linarith
  let A := C * V + 2
  -- the two events of a slab
  let R₁ := area ν A D T
  let l₁ := dearLevel (Growth.speed P N) b ν ε η D T
  let R₂ := short (2 * ρ) D
  let l₂ := lossLevel (Growth.speed P N) b D T
  have p₁ (j : ℕ) (p : ℤ) : P.real (shown R₁ l₁ N T j p) ≤ 1 / 8 / k := by
    rw [measureReal_def, shown_prob h, ← measureReal_def]
    refine (Mix.ZeroExclude.real_mono ?_).trans dear
    filter_upwards [good_ae h] with ω hω hf
    obtain ⟨y,x,q,hR,hq,hop⟩ := (mem_found hω (zero_le : (0 : Time) ≤ T)).mp hf
    refine ⟨y,x,q,hop,hR.1,hR.2,?_⟩
    have := level_lt.mp hq
    linarith
  have p₂ (j : ℕ) (p : ℤ) : P.real (shown R₂ l₂ N T j p) ≤ 1 - δ := by
    rw [measureReal_def, shown_prob h, ← measureReal_def]
    refine (Mix.ZeroExclude.real_mono ?_).trans loss
    filter_upwards [good_ae h] with ω hω hf
    obtain ⟨y,x,q,hR,hq,hop⟩ := (mem_found hω (zero_le : (0 : Time) ≤ T)).mp hf
    have hR : |(y : ℝ)| ≤ 2 * ρ * D := hR
    have e : 2 * ρ = ρ₀ := by simp only [ρ]; ring
    rw [e] at hR
    exact ⟨y,x,q,hop,hR,level_lt.mp hq⟩
  let B (i : Fin k) (j : ℤ) : Ω → ℝ := Mix.ZeroExclude.pay κ (shown R₂ l₂ N T (k - 1 - i) (mid t ν ρ D i j))
  have mB (i : Fin k) (j : ℤ) : Measurable (B i j) := pay_meas κ (h.1 found_meas)
  have few := bar k le_rfl Ω P B mB (fun l => pay_indep h κ k fun i => mid t ν ρ D i (l i))
    (fun i j => by
      have le (ω : Ω) : Real.exp (1 * |B i j ω|) ≤ Real.exp 1 := by
        rw [one_mul]
        exact Real.exp_le_exp.mpr (pay_abs hκ.le (min_le_right _ _) _ _)
      have int : Integrable (fun ω => Real.exp (1 * |B i j ω|)) P :=
        (integrable_const (Real.exp 1)).mono'
          (Real.measurable_exp.comp ((continuous_abs.measurable.comp
            (mB i j)).const_mul 1)).aestronglyMeasurable
          (ae_of_all _ fun ω => by rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact le ω)
      refine ⟨int,(integral_mono int (integrable_const _) le).trans ?_⟩
      simp)
    (fun i j => pay_mean hκ.le hδ.le (min_le_left _ _) (h.1 found_meas) (p₂ _ _))
  let U : Set Ω := ⋃ i : Fin k, shown R₁ l₁ N T (k - 1 - i) ⌊((i : ℕ) : ℝ) * t * ν⌋
  have pU : P.real U ≤ 1 / 8 := by
    calc P.real U ≤ ∑ i : Fin k, P.real (shown R₁ l₁ N T (k - 1 - i) ⌊((i : ℕ) : ℝ) * t * ν⌋) :=
          measureReal_iUnion_fintype_le _
      _ ≤ ∑ _i : Fin k, 1 / 8 / (k : ℝ) := Finset.sum_le_sum fun i _ => p₁ _ _
      _ = 1 / 8 := by simp; field_simp
  have cover : ∀ᵐ ω ∂P, ω ∈ E → ω ∈ U ∪ large ρ (adjust C η * V) B := by
    filter_upwards [good_ae h,inside] with ω hω hin hωE
    by_cases hU : ω ∈ U
    · exact .inl hU
    refine .inr ?_
    obtain ⟨cs, x, q, route, -, low, near⟩ := hin hωE
    have s0 : ages T 0 = 0 := by simp [ages]
    have sk : (k * t).toNNReal = ages T k := by
      rw [Real.toNNReal_mul (Nat.cast_nonneg k), Real.toNNReal_natCast,
        Real.toNNReal_of_nonneg (zero_le_one.trans ht1)]
      rfl
    have wide' : C * Rays.scale P N b (k * t) ≤ C * V * D := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left wide hC.le
    rw [sk] at near route
    have route : Walk (N ω) (ages T 0) (ages T k) 0 cs x q := by
      rw [s0]; exact route
    have low' : -(C * V * D) ≤ q + b * x - k * t * Growth.speed P N b := by
      have : -(C * Rays.scale P N b (k * t)) ≤ q + (b + 0) * x - k * t * Growth.speed P N (b + 0) := low
      rw [add_zero] at this
      linarith
    have near' (i : ℕ) (hi : i ≤ k) (l₁ l₂ : List ℤ) (z : ℤ) (q₁ q₂ : ℝ)
        (g₁ : Walk (N ω) (ages T i) (ages T k) 0 l₁ z q₁)
        (g₂ : Walk (N ω) (ages T 0) (ages T i) z l₂ x q₂)
        (e : cs = l₁ ++ l₂) : |(z : ℝ) - ν * (k * t - i * t)| ≤ C * V * D := by
      have val : ((ages T i : Time) : ℝ) = i * t := by simp [ages, Tt]
      rw [s0] at g₂
      have := near (ages T i) (by rw [val]; gcongr) z l₁ l₂ q₂ q₁ g₁ g₂ e
      rw [val] at this
      exact this.trans wide'
    exact listed hω Tt hk D0 hη hρ hV ρD D1 (min_le_left _ _) (min_le_right _ _) route low'
      near' fun i hc => hU (mem_iUnion.mpr ⟨i,hc⟩)
  have few : P.real (large ρ (adjust C η * V) B) < 1 / 4 := few
  have := hE.trans ((Mix.ZeroExclude.real_mono cover).trans (measureReal_union_le _ _))
  linarith

end TetrominoDeposition.Sh.Upright.Equilibrium.RayExclude
