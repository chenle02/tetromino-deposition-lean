/-
Le Chen. From `ZeroStationary` to `ZeroExclusion`, step 6b: the count of lists. The path of length
k T in the strip gives a list of k slabs, and no list pays.
-/
module

public import TetrominoDeposition.Mix.ZeroExclude.Found
public import TetrominoDeposition.Mix.ZeroExclude.Point
public import TetrominoDeposition.Speed.RaysFinish.Sum
public import TetrominoDeposition.Speed.RaysFinish.Follow
public import TetrominoDeposition.Speed.RaysAssembly.Barrier
public import TetrominoDeposition.Speed.ListCount.Closure
public import TetrominoDeposition.Speed.NegativeDriftSum.Closure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Mix.ZeroExclude

open Graphical ZeroTails ZeroRays Speed.RaysFinish

universe v

section Slabs

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {W : Ω → Noise} {T : Time}

/-- The ages j T. -/
def ages (T : Time) (j : ℕ) : Time := j * T

lemma ages_mono : Monotone (ages T) := fun i j hij => by
  unfold ages; gcongr

lemma ages_succ (j : ℕ) : ages T (j+1) = ages T j + T := by
  unfold ages; push_cast; ring

/-- The event `found` in the slab over (j T,(j+1) T], about the site p. -/
def shown (R : Set (ℤ × ℤ)) (lev : ℤ → ℤ → ℝ) (N : Ω → Counts) (W : Ω → Noise) (T : Time)
    (j : ℕ) (p : ℤ) : Set Ω :=
  found {e | (e.1 - p,e.2 - p) ∈ R} (fun y x => lev (y - p) (x - p)) N W (ages T j)
    (ages T (j+1))

variable {R : Set (ℤ × ℤ)} {lev : ℤ → ℤ → ℝ}

lemma shown_prob (h : BrownianClocks P N W) (j : ℕ) (p : ℤ) :
    P (shown R lev N W T j p) = P (found R lev N W 0 T) := by
  rw [shown, ages_succ, found_prob h]

omit [MeasurableSpace Ω] in
lemma shown_out {ω : Ω} (hω : Fine (N ω) (W ω)) {j : ℕ} {p y x : ℤ} {q : ℝ}
    (no : ω ∉ shown R lev N W T j p) (hop : Hop (N ω) (W ω) (ages T j) (ages T (j+1)) y x q)
    (hR : (y - p,x - p) ∈ R) : q ≤ lev (y - p) (x - p) := by
  by_contra hq
  exact no ((mem_found hω (ages_mono (Nat.le_succ j))).mpr ⟨y,x,q,hR,not_le.mp hq,hop⟩)

/-- The normalized gain of a slab: κ if a path is found, -1/8 if none is. -/
def pay (κ : ℝ) (F : Set Ω) (ω : Ω) : ℝ := F.indicator (fun _ => κ + 1 / 8) ω - 1 / 8

omit [MeasurableSpace Ω] in
lemma pay_in {κ : ℝ} {F : Set Ω} {ω : Ω} (h : ω ∈ F) : pay κ F ω = κ := by
  rw [pay, indicator_of_mem h]; ring

omit [MeasurableSpace Ω] in
lemma pay_out {κ : ℝ} {F : Set Ω} {ω : Ω} (h : ω ∉ F) : pay κ F ω = -(1 / 8) := by
  rw [pay, indicator_of_notMem h]; ring

omit [MeasurableSpace Ω] in
lemma pay_meas (κ : ℝ) {m : MeasurableSpace Ω} {F : Set Ω} (h : MeasurableSet[m] F) :
    Measurable[m] (pay κ F) :=
  (measurable_const.indicator h).sub_const _

omit [MeasurableSpace Ω] in
lemma pay_abs {κ : ℝ} (h₀ : 0 ≤ κ) (h₁ : κ ≤ 1) (F : Set Ω) (ω : Ω) : |pay κ F ω| ≤ 1 := by
  by_cases h : ω ∈ F
  · rw [pay_in h, abs_of_nonneg h₀]; exact h₁
  · rw [pay_out h, abs_neg, abs_of_pos (by norm_num)]; norm_num

lemma pay_mean {κ δ : ℝ} (h₀ : 0 ≤ κ) (hδ : 0 ≤ δ) (h₁ : κ ≤ δ / 16) {F : Set Ω}
    (hF : MeasurableSet F) (hP : P.real F ≤ 1 - δ) : ∫ ω, pay κ F ω ∂P ≤ -(δ / 16) := by
  simp only [pay]
  rw [integral_sub ((integrable_const _).indicator hF) (integrable_const _),
    integral_indicator_const _ hF, integral_const, probReal_univ, smul_eq_mul, smul_eq_mul]
  have := mul_le_mul_of_nonneg_right hP (show 0 ≤ κ + 1 / 8 by linarith)
  nlinarith [mul_nonneg hδ h₀]

/-- Along every fixed list the slabs are independent. -/
lemma pay_indep (h : BrownianClocks P N W) (κ : ℝ) (k : ℕ) (p : Fin k → ℤ) :
    iIndepFun (fun i : Fin k => pay κ (shown R lev N W T (k - 1 - i) (p i))) P := by
  have hs : StickyNoise P N W := (mix h).toStickyNoise
  have inj : Injective fun i : Fin k => k - 1 - (i : ℕ) := fun i j hij => by
    have := i.2; have := j.2; simp only at hij; ext; omega
  rw [iIndepFun_iff_iIndep]
  refine iIndep_of_iIndep_of_le ((slab_indep hs (ages_mono (T := T))).precomp inj) fun i => ?_
  exact measurable_iff_comap_le.mp (pay_meas κ found_slab)

end Slabs

/-- The box of the cost of a displacement. -/
def area (ν A D : ℝ) (T : Time) : Set (ℤ × ℤ) :=
  {e | |(e.1 : ℝ)| ≤ A * D ∧ |(e.2 : ℝ) - ν * T| ≤ A * D}

/-- The noise above which a displacement is dear. -/
def dearLevel (g : ℝ → ℝ) (b ν ε η D : ℝ) (T : Time) (y x : ℤ) : ℝ :=
  level g b 0 T y x (ε * D - η / 4 * |dis ν 0 T y x|)

/-- The outputs in an interval. -/
def short (ρ D : ℝ) : Set (ℤ × ℤ) := {e | |(e.1 : ℝ)| ≤ ρ * D}

/-- The noise above which a path loses less than D/8. -/
def lossLevel (g : ℝ → ℝ) (b D : ℝ) (T : Time) (y x : ℤ) : ℝ := level g b 0 T y x (-(1 / 8 * D))

/-- The site next to the centre j of the slab i, counted from the output. -/
def mid (t ν ρ D : ℝ) (i : ℕ) (j : ℤ) : ℤ := ⌊(i : ℝ) * t * ν + ρ * j * D⌋

/-- **A path in the strip follows a list that pays**, if no displacement is dear. -/
theorem listed {Ω : Type*} {N : Ω → Counts} {W : Ω → Noise} {g : ℝ → ℝ} {b ν η : ℝ} {ω : Ω}
    (hω : Fine (N ω) (W ω)) {T : Time} {t : ℝ} (Tt : (T : ℝ) = t) {k : ℕ} (hk : 1 ≤ k)
    {C V D ρ κ ε : ℝ} (D0 : 0 < D) (hη : 0 < η) (hρ : 0 < ρ) (hV : 1 ≤ V)
    (ρD : 1 ≤ ρ * D) (D1 : 1 ≤ D) (h₁ : ε ≤ κ) (h₂ : ε ≤ 1 / k) {cs : List ℤ} {x : ℤ} {q : ℝ}
    (route : NoiseRoute 0 (N ω) (W ω) (ages T 0) true (ages T k) 0 cs x q)
    (low : -(C * V * D) ≤ q + b * x - k * t * g b)
    (near : ∀ i ≤ k, ∀ (l₁ l₂ : List ℤ) (z : ℤ) (q₁ q₂ : ℝ),
      NoiseRoute 0 (N ω) (W ω) (ages T i) true (ages T k) 0 l₁ z q₁ →
      NoiseRoute 0 (N ω) (W ω) (ages T 0) true (ages T i) z l₂ x q₂ → cs = l₁ ++ l₂ →
        |(z : ℝ) - ν * (k * t - i * t)| ≤ C * V * D)
    (no : ∀ i : Fin k, ω ∉ shown (area ν (C * V + 2) D T) (dearLevel g b ν ε η D T) N W T
      (k - 1 - i) ⌊((i : ℕ) : ℝ) * t * ν⌋) :
    ω ∈ large ρ (adjust C η * V) fun (i : Fin k) j =>
      pay κ (shown (short (2 * ρ) D) (lossLevel g b D T) N W T (k - 1 - i) (mid t ν ρ D i j)) := by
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
  have rewf (i : Fin k) (c : ℤ) {e : ℝ} (hr : r i ≤ level g b 0 T (p i - c) (p (i+1) - c) e) :
      f i - t * g b ≤ e := by
    simp only [level, Tt, NNReal.coe_zero] at hr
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
    have out : ω ∉ shown (area ν (C * V + 2) D T) (dearLevel g b ν ε η D T) N W T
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
    change f i - t * g b ≤ D * pay κ (shown (short (2 * ρ) D) (lossLevel g b D T) N W T
      (k - 1 - i) (mid t ν ρ D i j)) ω
    by_cases hF : ω ∈ shown (short (2 * ρ) D) (lossLevel g b D T) N W T (k - 1 - i)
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
    {N : Ω → Counts} {W : Ω → Noise} {g : ℝ → ℝ} {b ν η : ℝ} (h : BrownianClocks P N W)
    (hη : 0 < η) (hp : Paths g P N W b ν η)
    (cost : ∀ A ε δ : ℝ, 0 ≤ A → 0 < ε → 0 < δ → ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ T : Time, T₀ ≤ T →
      P.real (costly g P N W b ν A ε (fun d => η / 4 * |d|) T) ≤ δ)
    (loss : ∃ ρ δ T₀ : ℝ, 0 < ρ ∧ 0 < δ ∧ 1 ≤ T₀ ∧ ∀ T : Time, T₀ ≤ T →
      scale g P N W b T = 1 + scoreMean g P N W b T →
        P.real {ω | ∃ (y x : ℤ) (q : ℝ), Hop (N ω) (W ω) 0 T y x q ∧
          |(y : ℝ)| ≤ ρ * scale g P N W b T ∧
            -(1 / 8 * scale g P N W b T) < rew g b 0 T y x q} ≤ 1 - δ) : False := by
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
  have D1 : 1 ≤ scale g P N W b T := one t ht1
  have Dρ : 1 / ρ ≤ scale g P N W b T := Dρ
  have dear := dear T t₂
  have loss := loss T t₁ record
  have wide : scale g P N W b (k * t) ≤ V * scale g P N W b T :=
    grow t ht1 k (by exact_mod_cast hk)
  set D := scale g P N W b T
  have D0 : 0 < D := zero_lt_one.trans_le D1
  have ρD : 1 ≤ ρ * D := by
    rw [div_le_iff₀ hρ] at Dρ; linarith
  let A := C * V + 2
  -- the two events of a slab
  let R₁ := area ν A D T
  let l₁ := dearLevel g b ν ε η D T
  let R₂ := short (2 * ρ) D
  let l₂ := lossLevel g b D T
  have hs : StickyNoise P N W := (mix h).toStickyNoise
  have p₁ (j : ℕ) (p : ℤ) : P.real (shown R₁ l₁ N W T j p) ≤ 1 / 8 / k := by
    rw [measureReal_def, shown_prob h, ← measureReal_def]
    refine (real_mono ?_).trans dear
    filter_upwards [paths_good h] with ω hω hf
    obtain ⟨y,x,q,hR,hq,hop⟩ := (mem_found hω (zero_le : (0 : Time) ≤ T)).mp hf
    refine ⟨y,x,q,hop,hR.1,hR.2,?_⟩
    have := level_lt.mp hq
    linarith
  have p₂ (j : ℕ) (p : ℤ) : P.real (shown R₂ l₂ N W T j p) ≤ 1 - δ := by
    rw [measureReal_def, shown_prob h, ← measureReal_def]
    refine (real_mono ?_).trans loss
    filter_upwards [paths_good h] with ω hω hf
    obtain ⟨y,x,q,hR,hq,hop⟩ := (mem_found hω (zero_le : (0 : Time) ≤ T)).mp hf
    have hR : |(y : ℝ)| ≤ 2 * ρ * D := hR
    have e : 2 * ρ = ρ₀ := by simp only [ρ]; ring
    rw [e] at hR
    exact ⟨y,x,q,hop,hR,level_lt.mp hq⟩
  let B (i : Fin k) (j : ℤ) : Ω → ℝ := pay κ (shown R₂ l₂ N W T (k - 1 - i) (mid t ν ρ D i j))
  have mB (i : Fin k) (j : ℤ) : Measurable (B i j) := pay_meas κ (found_meas hs)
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
    (fun i j => pay_mean hκ.le hδ.le (min_le_left _ _) (found_meas hs) (p₂ _ _))
  let U : Set Ω := ⋃ i : Fin k, shown R₁ l₁ N W T (k - 1 - i) ⌊((i : ℕ) : ℝ) * t * ν⌋
  have pU : P.real U ≤ 1 / 8 := by
    calc P.real U ≤ ∑ i : Fin k, P.real (shown R₁ l₁ N W T (k - 1 - i) ⌊((i : ℕ) : ℝ) * t * ν⌋) :=
          measureReal_iUnion_fintype_le _
      _ ≤ ∑ _i : Fin k, 1 / 8 / (k : ℝ) := Finset.sum_le_sum fun i _ => p₁ _ _
      _ = 1 / 8 := by simp; field_simp
  have cover : ∀ᵐ ω ∂P, ω ∈ E → ω ∈ U ∪ large ρ (adjust C η * V) B := by
    filter_upwards [paths_good h,inside] with ω hω hin hωE
    by_cases hU : ω ∈ U
    · exact .inl hU
    refine .inr ?_
    obtain ⟨⟨cs,x,q⟩,route,-,low,near⟩ := hin hωE
    have s0 : ages T 0 = 0 := by simp [ages]
    have sk : (k * t).toNNReal = ages T k := by
      rw [Real.toNNReal_mul (Nat.cast_nonneg k), Real.toNNReal_natCast,
        Real.toNNReal_of_nonneg (zero_le_one.trans ht1)]
      rfl
    have wide' : C * scale g P N W b (k * t) ≤ C * V * D := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left wide hC.le
    rw [sk] at near route
    have route : NoiseRoute 0 (N ω) (W ω) (ages T 0) true (ages T k) 0 cs x q := by
      rw [s0]; exact route
    have low' : -(C * V * D) ≤ q + b * x - k * t * g b := by
      have : -(C * scale g P N W b (k * t)) ≤ q + (b + 0) * x - k * t * g (b + 0) := low
      rw [add_zero] at this
      linarith
    have near' (i : ℕ) (hi : i ≤ k) (l₁ l₂ : List ℤ) (z : ℤ) (q₁ q₂ : ℝ)
        (g₁ : NoiseRoute 0 (N ω) (W ω) (ages T i) true (ages T k) 0 l₁ z q₁)
        (g₂ : NoiseRoute 0 (N ω) (W ω) (ages T 0) true (ages T i) z l₂ x q₂)
        (e : cs = l₁ ++ l₂) : |(z : ℝ) - ν * (k * t - i * t)| ≤ C * V * D := by
      have val : ((ages T i : Time) : ℝ) = i * t := by simp [ages, Tt]
      rw [s0] at g₂
      have := near (ages T i) (by rw [val]; gcongr) (l₁,z,q₁) g₁ (l₂,x,q₂) g₂ e
      rw [val] at this
      exact this.trans wide'
    exact listed hω Tt hk D0 hη hρ hV ρD D1 (min_le_left _ _) (min_le_right _ _) route low'
      near' fun i hc => hU (mem_iUnion.mpr ⟨i,hc⟩)
  have few : P.real (large ρ (adjust C η * V) B) < 1 / 4 := few
  have := hE.trans ((real_mono cover).trans (measureReal_union_le _ _))
  linarith

end TetrominoDeposition.Mix.ZeroExclude
