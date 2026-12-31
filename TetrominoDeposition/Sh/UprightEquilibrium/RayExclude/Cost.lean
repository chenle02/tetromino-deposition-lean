/- Le Chen. I2, L:sh-i2. Adapted from Sh/RayExclude/Cost for move reward 3/4. -/
module

public import TetrominoDeposition.Sh.UprightEquilibrium.RayExclude.Ends
public import TetrominoDeposition.Sh.UprightEquilibrium.RayExclude.Fill
public import TetrominoDeposition.Sh.UprightGrowth.Shape
public import TetrominoDeposition.Mix.ZeroExclude.Cost

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Upright.Equilibrium.RayExclude

open Graphical Cell Rays
open Mix.ZeroTails (rew dis)
open Mix.ZeroExclude (real_mono tail_sq balance)

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {b ν η : ℝ}

omit [MeasurableSpace Ω] in
/-- On good clocks the score is the largest value plus tilt over the paths. -/
theorem score_of_paths {ω : Ω} (hn : good (N ω)) (t : Time) (b : ℝ)
    (y : ℤ) : IsGreatest {r | ∃ cs x v, moves (3/4) (N ω) full 0 y (Ioc 0 t) cs x v ∧
      r = v + b * ((x : ℝ) - y)} (field N t b y ω) := by
  have hm := (((pathMaxima (3/4) (by constructor <;> norm_num)).2 (N ω) hn full).2 0 t zero_le y).2.2.2 fun x => b * x
  have e : run (3/4) (N ω) full 0 (fun x => b * x) t y - b * y = field N t b y ω :=
    (scoreMaxima (3/4) (by constructor <;> norm_num) (N ω) hn full y (initialWindow t) b).1
  rw [← e]
  constructor
  · obtain ⟨x, v, cs, hv, h⟩ := hm.1
    exact ⟨cs, x, v, hv, by rw [h]; ring⟩
  · rintro r ⟨cs, x, v, hv, rfl⟩
    have := hm.2 ⟨x, v, cs, hv, rfl⟩
    linarith

/-- The centred score at the slope b+φ, on an affine piece of slope ν. -/
def centred (P : Measure Ω) (N : Ω → Counts) (b ν φ : ℝ) (ω : Ω) (y : ℤ) (t : Time) : ℝ :=
  field N t (b + φ) y ω - t * (Growth.speed P N b + ν * φ)

omit [IsProbabilityMeasure P] in
/-- One path bounds the score from below. -/
lemma centred_ge {φ : ℝ} {ω : Ω} (hn : good (N ω)) {t : Time} {y x : ℤ} {q : ℝ}
    (h : Hop (N ω) 0 t y x q) :
    rew (Growth.speed P N) b 0 t y x q + φ * dis ν 0 t y x ≤ centred P N b ν φ ω y t := by
  obtain ⟨cs, h⟩ := h
  have := (score_of_paths hn t (b + φ) y).2 ⟨cs, x, q, h, rfl⟩
  simp only [rew, dis, centred, NNReal.coe_zero]
  linarith

omit [IsProbabilityMeasure P] in
/-- The best path. -/
lemma centred_path {φ : ℝ} {ω : Ω} (hn : good (N ω)) (t : Time) (y : ℤ) : ∃ x q,
    Hop (N ω) 0 t y x q ∧
      centred P N b ν φ ω y t = rew (Growth.speed P N) b 0 t y x q + φ * dis ν 0 t y x := by
  obtain ⟨cs, x, q, h, e⟩ := (score_of_paths hn t (b + φ) y).1
  refine ⟨x, q, ⟨cs, h⟩, ?_⟩
  simp only [rew, dis, centred, e, NNReal.coe_zero]
  ring

lemma score_int (h : Clocks P N) (t : Time) (u : ℝ) (i : ℤ) :
    Integrable (field N t u i) P := by
  obtain ⟨g, hg⟩ := barShape Growth.speedShape.{u}
  exact (hg Ω P N h).2.1 t u i

lemma centred_int (h : Clocks P N) (φ : ℝ) (y : ℤ) (T : Time) :
    Integrable (fun ω => centred P N b ν φ ω y T) P :=
  (score_int h T (b + φ) y).sub (integrable_const _)

omit [IsProbabilityMeasure P] in
lemma centred_convex {ω : Ω} (hn : good (N ω)) (φ : ℝ) (y : ℤ) (T : Time) :
    2 * centred P N b ν 0 ω y T ≤ centred P N b ν φ ω y T + centred P N b ν (-φ) ω y T := by
  obtain ⟨x, q, hx, e⟩ := centred_path (P := P) (b := b) (ν := ν) (φ := 0) hn T y
  have h₁ := centred_ge (P := P) (b := b) (ν := ν) (φ := φ) hn hx
  have h₂ := centred_ge (P := P) (b := b) (ν := ν) (φ := -φ) hn hx
  rw [e]
  linarith

/-- The upper tail at all slopes near b. -/
lemma centred_up (h : Clocks P N) (ht : Tails P N b ν η)
    (one : ∀ T : ℝ, 1 ≤ T → 1 ≤ Rays.scale P N b T) :
    ∃ C c T₀ : ℝ, 0 < C ∧ 0 < c ∧ 1 ≤ T₀ ∧ ∀ T : Time, T₀ ≤ T → ∀ z : ℝ, 1 ≤ z →
      (∀ φ, |φ| ≤ η / 2 → P.real {ω | z * Rays.scale P N b T < centred P N b ν φ ω 0 T} ≤
        C * Real.exp (-(c * z))) ∧
      P.real {ω | ∃ (x : ℤ) (q : ℝ), Hop (N ω) 0 T 0 x q ∧
        z * Rays.scale P N b T < rew (Growth.speed P N) b 0 T 0 x q + η / 2 * |dis ν 0 T 0 x|} ≤
          C * Real.exp (-(c * z)) ∧
      P.real {ω | centred P N b ν 0 ω 0 T < -(z * Rays.scale P N b T)} ≤
        C * Real.exp (-(c * z)) := by
  obtain ⟨C,c,T₀,hC,hc,hT₀,use⟩ := ht
  refine ⟨C,c,T₀,hC,hc,hT₀,fun T hT z hz => ?_⟩
  obtain ⟨up,low⟩ := use T hT T le_rfl
  have hD : 0 ≤ Rays.scale P N b T := zero_le_one.trans (one T (hT₀.trans hT))
  have all : P.real {ω | ∃ (x : ℤ) (q : ℝ), Hop (N ω) 0 T 0 x q ∧
      z * Rays.scale P N b T < rew (Growth.speed P N) b 0 T 0 x q + η / 2 * |dis ν 0 T 0 x|} ≤
        C * Real.exp (-(c * z)) := by
    refine (measureReal_mono ?_).trans (up 0 z hz)
    rintro ω ⟨x,q,hx,hq⟩
    obtain ⟨cs, hp⟩ := hx
    refine ⟨0, 0, bot_le, by simp, by simpa using hD, cs, x, q, hp, ?_⟩
    simpa [rew, dis] using hq
  refine ⟨fun φ hφ => le_trans (real_mono ?_) all,all,?_⟩
  · filter_upwards [search_event h] with ω hω hz'
    obtain ⟨x,q,hx,e⟩ := centred_path (P := P) (b := b) (ν := ν) (φ := φ) hω.1 T 0
    refine ⟨x,q,hx,?_⟩
    have : φ * dis ν 0 T 0 x ≤ η / 2 * |dis ν 0 T 0 x| :=
      (le_abs_self _).trans ((abs_mul _ _).trans_le (by gcongr))
    have hz'' : z * Rays.scale P N b T < centred P N b ν φ ω 0 T := hz'
    rw [e] at hz''
    linarith
  · refine (measureReal_mono ?_).trans (low z hz)
    intro ω hω
    simpa [centred] using hω

/-- **The second moment** at all slopes near b. -/
theorem centred_sq (h : Clocks P N) (ht : Tails P N b ν η)
    (hD : ∀ T : ℝ, 1 ≤ T → 1 ≤ Rays.scale P N b T) : ∃ K T₀ : ℝ, 0 ≤ K ∧ 1 ≤ T₀ ∧
    ∀ T : Time, T₀ ≤ T → ∀ φ, |φ| ≤ η / 2 →
      Integrable (fun ω => centred P N b ν φ ω 0 T ^ 2) P ∧
        ∫ ω, centred P N b ν φ ω 0 T ^ 2 ∂P ≤ K * Rays.scale P N b T ^ 2 := by
  obtain ⟨C,c,T₀,hC,hc,hT₀,use⟩ := centred_up h ht hD
  obtain ⟨K,hK,sq⟩ := tail_sq (P := P) (C := 3 * C + Real.exp c) (c := c / 3) (by positivity)
    (by positivity)
  refine ⟨K,T₀,hK,hT₀,fun T hT φ hφ => ?_⟩
  have D1 := hD T (hT₀.trans hT)
  set D := Rays.scale P N b T
  have := sq (fun ω => |centred P N b ν φ ω 0 T|) D (by linarith)
    (centred_int h φ 0 T).abs.aestronglyMeasurable (fun ω => abs_nonneg _) fun z hz => ?_
  · simpa only [sq_abs] using this
  rcases lt_or_ge z 3 with h3 | h3
  · refine measureReal_le_one.trans ?_
    have h₁ : 1 ≤ Real.exp c * Real.exp (-(c / 3 * z)) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith)
    have h₂ : 0 ≤ 3 * C * Real.exp (-(c / 3 * z)) := by positivity
    linarith
  obtain ⟨up,-,low⟩ := use T hT (z / 3) (by linarith)
  have e : c * (z / 3) = c / 3 * z := by ring
  rw [e] at up low
  have up₁ := up φ hφ
  have up₂ := up (-φ) (by rwa [abs_neg])
  have sub : ∀ᵐ ω ∂P, ω ∈ {ω | z * D < |centred P N b ν φ ω 0 T|} →
      ω ∈ {ω | z / 3 * D < centred P N b ν φ ω 0 T} ∪
        ({ω | z / 3 * D < centred P N b ν (-φ) ω 0 T} ∪
          {ω | centred P N b ν 0 ω 0 T < -(z / 3 * D)}) := by
    filter_upwards [search_event h] with ω hω hz'
    have hz'' : z * D < |centred P N b ν φ ω 0 T| := hz'
    have cv := centred_convex (P := P) (b := b) (ν := ν) hω.1 φ 0 T
    have zD : 0 < z * D := by positivity
    by_contra no
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at no
    obtain ⟨n₁,n₂,n₃⟩ := no
    rcases abs_cases (centred P N b ν φ ω 0 T) with ⟨a,-⟩ | ⟨a,-⟩
    · rw [a] at hz''; linarith
    · rw [a] at hz''; linarith
  calc _ ≤ _ := real_mono sub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ _ := add_le_add le_rfl (measureReal_union_le _ _)
    _ ≤ 3 * C * Real.exp (-(c / 3 * z)) := by linarith
    _ ≤ _ := by gcongr; linarith [Real.exp_pos c]

/-- All paths in the box of size A D(T) with reward plus φ(d) above ε D(T). -/
def costly (P : Measure Ω) (N : Ω → Counts) (b ν A ε : ℝ)
    (φ : ℝ → ℝ) (T : Time) : Set Ω :=
  {ω | ∃ (y x : ℤ) (q : ℝ), Hop (N ω) 0 T y x q ∧ |(y : ℝ)| ≤ A * Rays.scale P N b T ∧
    |(x : ℝ) - ν * T| ≤ A * Rays.scale P N b T ∧
      ε * Rays.scale P N b T < rew (Growth.speed P N) b 0 T y x q + φ (dis ν 0 T y x)}

/-- One of the two slopes b ± η/4. -/
theorem cost_side (h : Clocks P N) (hη : 0 < η) (ht : Tails P N b ν η)
    (hp : Paths P N b ν η) {θ : ℝ} (hθ : θ = η / 4 ∨ θ = -(η / 4))
    (line : Growth.speed P N (b + θ) = Growth.speed P N b + ν * θ)
    {Y : Time → Ω → ℝ} (pot : Potential (Growth.speed P N) P N b ν θ Y)
    {A ε δ : ℝ} (hA : 0 ≤ A) (hε : 0 < ε) (hδ : 0 < δ) : ∃ T₀ : ℝ, 1 ≤ T₀ ∧
      ∀ T : Time, T₀ ≤ T → P.real (costly P N b ν A ε (fun d => θ * d) T) ≤ δ := by
  obtain ⟨one,-,-,big,-⟩ := Speed.affineTimes _ hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1
  have one' : ∀ T : ℝ, 1 ≤ T → 1 ≤ Rays.scale P N b T := one
  obtain ⟨K,T₁,hK,hT₁,second⟩ := centred_sq h ht one'
  obtain ⟨C,hC,below⟩ := pot.below (η / 4) (by positivity)
  obtain ⟨e,r,δ₁,he,hr,hδ₁,bal⟩ := balance (P := P) (M := 5 * (11 * K + C ^ 2)) (by positivity)
    hε hδ
  obtain ⟨A₁,T₂,hA₁,hT₂,full⟩ := fill h hp (.inr hθ) he hδ₁
  obtain ⟨D₀,above⟩ := pot.above (max A A₁) (hA.trans (le_max_left _ _)) r hr
  obtain ⟨T₃,hT₃⟩ := eventually_atTop.mp (big.eventually_ge_atTop D₀)
  refine ⟨max T₁ (max T₂ T₃),hT₁.trans (le_max_left _ _),fun T hT => ?_⟩
  have h₁ : T₁ ≤ T := (le_max_left _ _).trans hT
  have h₂ : T₂ ≤ T := ((le_max_left _ _).trans (le_max_right _ _)).trans hT
  have h₃ : T₃ ≤ T := ((le_max_right _ _).trans (le_max_right _ _)).trans hT
  have D1 := one' T (hT₁.trans h₁)
  obtain ⟨ρ,iρ,mρ,pρ,box⟩ := above (Rays.scale P N b T) (hT₃ T h₃) T
  obtain ⟨E,mE,hE,good⟩ := full T h₂
  set D := Rays.scale P N b T
  have aθ : |θ| = η / 4 := by
    rcases hθ with rfl | rfl
    · exact abs_of_pos (by positivity)
    · rw [abs_neg]; exact abs_of_pos (by positivity)
  let c (φ : ℝ) (ω : Ω) : ℝ := centred P N b ν φ ω 0 T
  have a₁ : |θ| ≤ η / 2 := by rw [aθ]; linarith
  have a₂ : |θ + η / 4| ≤ η / 2 := (abs_add_le _ _).trans (by
    rw [aθ, abs_of_pos (show 0 < η / 4 by positivity)]; linarith)
  have a₃ : |θ - η / 4| ≤ η / 2 := (abs_sub _ _).trans (by
    rw [aθ, abs_of_pos (show 0 < η / 4 by positivity)]; linarith)
  obtain ⟨i₁,s₁⟩ := second T h₁ _ a₁
  obtain ⟨i₂,s₂⟩ := second T h₁ _ a₂
  obtain ⟨i₃,s₃⟩ := second T h₁ _ a₃
  let X (ω : Ω) : ℝ := 3 * |c θ ω| + |c (θ + η / 4) ω| + |c (θ - η / 4) ω| + C
  have mX : AEStronglyMeasurable X P :=
    ((((centred_int h θ 0 T).abs.const_mul 3).add (centred_int h (θ + η / 4) 0 T).abs).add
      (centred_int h (θ - η / 4) 0 T).abs).aestronglyMeasurable.add aestronglyMeasurable_const
  have dom (ω : Ω) : X ω ^ 2 ≤
      5 * (9 * c θ ω ^ 2 + c (θ + η / 4) ω ^ 2 + c (θ - η / 4) ω ^ 2 + C ^ 2) := by
    simp only [X]
    rw [← sq_abs (c θ ω), ← sq_abs (c (θ + η / 4) ω), ← sq_abs (c (θ - η / 4) ω)]
    nlinarith [sq_nonneg (3 * |c θ ω| - |c (θ + η / 4) ω|),
      sq_nonneg (3 * |c θ ω| - |c (θ - η / 4) ω|), sq_nonneg (3 * |c θ ω| - C),
      sq_nonneg (|c (θ + η / 4) ω| - |c (θ - η / 4) ω|), sq_nonneg (|c (θ + η / 4) ω| - C),
      sq_nonneg (|c (θ - η / 4) ω| - C), sq_nonneg (|c θ ω|), sq_nonneg (|c (θ + η / 4) ω|),
      sq_nonneg (|c (θ - η / 4) ω|), sq_nonneg C]
  have iZ : Integrable (fun ω => 5 * (9 * c θ ω ^ 2 + c (θ + η / 4) ω ^ 2 +
      c (θ - η / 4) ω ^ 2 + C ^ 2)) P :=
    ((((i₁.const_mul 9).add i₂).add i₃).add (integrable_const _)).const_mul 5
  have iX : Integrable (fun ω => X ω ^ 2) P := iZ.mono' (mX.pow 2) (ae_of_all _ fun ω => by
    rw [Real.norm_of_nonneg (sq_nonneg _)]; exact dom ω)
  have sX : ∫ ω, X ω ^ 2 ∂P ≤ 5 * (11 * K + C ^ 2) * D ^ 2 := by
    refine (integral_mono iX iZ dom).trans ?_
    have e₁ := integral_add ((i₁.const_mul 9).add i₂) i₃
    have e₂ := integral_add (i₁.const_mul 9) i₂
    have e₃ := integral_add (((i₁.const_mul 9).add i₂).add i₃) (integrable_const (μ := P) (C ^ 2))
    simp only [Pi.add_apply] at e₁ e₂ e₃
    rw [integral_const_mul, e₃, e₁, e₂, integral_const_mul]
    simp only [integral_const, probReal_univ, one_smul]
    have : C ^ 2 ≤ C ^ 2 * D ^ 2 := le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ D1)
    linarith
  have low : ∀ᵐ ω ∂P, -X ω ≤ Y T ω := by
    filter_upwards [search_event h,below T] with ω hω hb
    obtain ⟨x,q,hx,ec⟩ := centred_path (P := P) (b := b) (ν := ν) (φ := θ) hω.1 T 0
    have g₁ := centred_ge (P := P) (b := b) (ν := ν) (φ := θ + η / 4) hω.1 hx
    have g₂ := centred_ge (P := P) (b := b) (ν := ν) (φ := θ - η / 4) hω.1 hx
    have g₃ := hb x q hx
    have b₁ : c θ ω = rew (Growth.speed P N) b 0 T 0 x q + θ * dis ν 0 T 0 x := ec
    have b₂ : η / 4 * |dis ν 0 T 0 x| ≤ |c (θ + η / 4) ω| + |c (θ - η / 4) ω| + |c θ ω| := by
      have j₁ := le_abs_self (c (θ + η / 4) ω)
      have j₂ := le_abs_self (c (θ - η / 4) ω)
      have j₃ := neg_abs_le (c θ ω)
      have k₁ := abs_nonneg (c (θ + η / 4) ω)
      have k₂ := abs_nonneg (c (θ - η / 4) ω)
      change _ ≤ c (θ + η / 4) ω at g₁
      change _ ≤ c (θ - η / 4) ω at g₂
      rcases abs_cases (dis ν 0 T 0 x) with ⟨a,-⟩ | ⟨a,-⟩ <;> rw [a] <;> linarith
    have j₃ := neg_abs_le (c θ ω)
    have k₃ := abs_nonneg (c θ ω)
    simp only [X]
    linarith
  have miss : P.real {ω | Y T ω + ρ ω ≤ -(e * D)} ≤ δ₁ := by
    refine (real_mono (F := Eᶜ) ?_).trans ?_
    · filter_upwards [good,box] with ω hg hb hω hωE
      obtain ⟨y,x,q,hop,hy,hx,hq⟩ := hg hωE
      have := hb y x q hop (hy.trans (by gcongr; exact le_max_right _ _))
        (hx.trans (by gcongr; exact le_max_right _ _))
      have hω' : Y T ω + ρ ω ≤ -(e * D) := hω
      rw [line] at hq
      simp only [rew, dis, NNReal.coe_zero, sub_zero] at this
      linarith
    · rw [probReal_compl_eq_one_sub mE]; linarith
  refine (real_mono ?_).trans (bal D (Y T) ρ X (by linarith) (pot.int T) (pot.mean T) iρ pρ mρ iX
    sX low miss)
  filter_upwards [box] with ω hb hω
  obtain ⟨y,x,q,hop,hy,hx,hq⟩ := hω
  exact hq.trans_le (hb y x q hop (hy.trans (by gcongr; exact le_max_left _ _))
    (hx.trans (by gcongr; exact le_max_left _ _)))

/-- **The cost of a displacement.** -/
theorem cost (h : Clocks P N) (hη : 0 < η) (ht : Tails P N b ν η)
    (hp : Paths P N b ν η) (line : ∀ θ, |θ| ≤ η →
      Growth.speed P N (b + θ) = Growth.speed P N b + ν * θ)
    {Y Y' : Time → Ω → ℝ} (pot : Potential (Growth.speed P N) P N b ν (η / 4) Y)
    (pot' : Potential (Growth.speed P N) P N b ν (-(η / 4)) Y') {A ε δ : ℝ} (hA : 0 ≤ A) (hε : 0 < ε)
    (hδ : 0 < δ) : ∃ T₀ : ℝ, 1 ≤ T₀ ∧
      ∀ T : Time, T₀ ≤ T → P.real (costly P N b ν A ε (fun d => η / 4 * |d|) T) ≤ δ := by
  have a : |η / 4| ≤ η := by rw [abs_of_pos (by positivity)]; linarith
  obtain ⟨T₁,h₁,use₁⟩ := cost_side h hη ht hp (.inl rfl) (line _ a) pot hA hε (half_pos hδ)
  obtain ⟨T₂,h₂,use₂⟩ := cost_side h hη ht hp (.inr rfl) (line _ (by rwa [abs_neg])) pot' hA hε
    (half_pos hδ)
  refine ⟨max T₁ T₂,h₁.trans (le_max_left _ _),fun T hT => ?_⟩
  have sub : costly P N b ν A ε (fun d => η / 4 * |d|) T ⊆
      costly P N b ν A ε (fun d => η / 4 * d) T ∪
        costly P N b ν A ε (fun d => -(η / 4) * d) T := by
    rintro ω ⟨y,x,q,hop,hy,hx,hq⟩
    rcases abs_cases (dis ν 0 T y x) with ⟨a,-⟩ | ⟨a,-⟩
    · exact .inl ⟨y,x,q,hop,hy,hx,by simpa only [a] using hq⟩
    · refine .inr ⟨y,x,q,hop,hy,hx,hq.trans_eq ?_⟩
      simp only [a]; ring
  have := (measureReal_mono (μ := P) sub).trans (measureReal_union_le _ _)
  linarith [use₁ T ((le_max_left _ _).trans hT),use₂ T ((le_max_right _ _).trans hT)]

end TetrominoDeposition.Sh.Upright.Equilibrium.RayExclude
