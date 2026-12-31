/-
Le Chen. L:mix-double: all diagrams, limits, walks and ages form one
family. A bound along the filter of large ages has one constant for all of them. The moments
and the losses of the gains come from L:mix-local. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Double.Middle
public import TetrominoDeposition.Mix.Double.Split
public import TetrominoDeposition.Mix.ResponseTarget
public import TetrominoDeposition.Mix.ProfileTarget
public import TetrominoDeposition.Mix.ScaleTarget

@[expose] public section
noncomputable section

universe v

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Mix.Double

open Graphical (Profile good)
open Ages (Diagram)
open Endgame (Cut Moment)

/-- One diagram, one flat limit, one walk close to it, and one age with its scale. -/
structure Case (lo hi : ℝ≥0) (γ e K : ℝ) (N : ℕ) : Type (v + 1) where
  S : Type v
  [meas : MeasurableSpace S]
  X : Diagram S
  ν : Gaussian.Law
  flat : X.FlatLimit ν
  D : ℝ≥0
  low : lo ≤ D
  high : D ≤ hi
  ξ : Gaussian.Law
  [prob : IsProbabilityMeasure ξ]
  walk : Gaussian.Walk ξ D
  close : MaximaClose X ν ξ γ e K N
  n : ℕ
  A : ℝ
  scale : IsScale X n A

attribute [instance] Case.meas Case.prob

variable {lo hi : ℝ≥0} {γ e K : ℝ} {N : ℕ}

instance (i : Case.{v} lo hi γ e K N) : IsProbabilityMeasure i.ν := i.flat.1

/-- The large ages, uniformly in all other data. -/
def far (lo hi : ℝ≥0) (γ e K : ℝ) (N : ℕ) : Filter (Case.{v} lo hi γ e K N) :=
  comap Case.n atTop

lemma far_iff {P : Case.{v} lo hi γ e K N → Prop} :
    (∀ᶠ i in far lo hi γ e K N, P i) ↔ ∃ n₀ : ℕ, ∀ i, n₀ ≤ i.n → P i := by
  rw [far, eventually_comap, eventually_atTop]
  exact ⟨fun ⟨n, h⟩ => ⟨n, fun i hi => h _ hi i rfl⟩,
    fun ⟨n, h⟩ => ⟨n, fun m hm i hi => h i (hi ▸ hm)⟩⟩

lemma far_ge (n₀ : ℕ) : ∀ᶠ i in far.{v} lo hi γ e K N, n₀ ≤ i.n := far_iff.2 ⟨n₀, fun _ h => h⟩

lemma far_power (c : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in far.{v} lo hi γ e K N, c ≤ (i.n : ℝ) ^ ε :=
  (((tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop).comp
    tendsto_comap).eventually_ge_atTop c

lemma between : Between (far.{v} lo hi γ e K N) Case.n Case.A :=
  Eventually.of_forall fun i => ⟨i.scale.1, by
    have h := Restrict.scale_square (Nat.cast_nonneg i.n) i.scale
    nlinarith [i.scale.1]⟩

lemma moment_nat {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → ℝ} {q : ℕ} {C u : ℝ}
    (h : Moment P Y q C u) (hu : 0 ≤ u) :
    Integrable (fun w => |Y w| ^ q) P ∧ (∫ w, |Y w| ^ q ∂P) ≤ max C 1 * u ^ q := by
  obtain ⟨-, h₁, h₂⟩ := h
  simp only [Real.rpow_natCast] at h₁ h₂
  exact ⟨h₁, h₂.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hu q))⟩

/-- Radii of the order n^ε A² at least. -/
def Wide (ε : ℝ) (ρ : Case.{v} lo hi γ e K N → ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in far lo hi γ e K N, i.A ^ 2 ≤ ρ i ∧
    c * (i.n : ℝ) ^ ε * i.A ^ 2 ≤ ρ i

abbrev rad (ε : ℝ) (i : Case.{v} lo hi γ e K N) : ℕ := radius Case.n Case.A ε i

lemma rad_ge (ε : ℝ) (i : Case.{v} lo hi γ e K N) : (i.n : ℝ) ^ ε * i.A ^ 2 ≤ rad ε i :=
  Nat.le_ceil _

lemma wide_rad {ε : ℝ} (he : 0 < ε) : Wide ε (rad.{v} (lo := lo) (hi := hi) (γ := γ) (e := e)
    (K := K) (N := N) ε) := by
  refine ⟨1, one_pos, ?_⟩
  filter_upwards [far_power 1 he] with i hi
  have h := rad_ge ε i
  exact ⟨(le_mul_of_one_le_left (sq_nonneg _) hi).trans h, by rwa [one_mul]⟩

lemma wide_eighth {ε : ℝ} (he : 0 < ε) : Wide ε (fun i : Case.{v} lo hi γ e K N =>
    rad ε i / 8) := by
  refine ⟨1 / 16, by norm_num, ?_⟩
  filter_upwards [far_power 16 he] with i hi
  have h := rad_ge ε i
  have hA : 1 ≤ i.A ^ 2 := one_le_pow₀ i.scale.1
  have hr : (rad ε i : ℝ) ≤ 8 * ((rad ε i / 8 : ℕ) : ℝ) + 7 := by
    exact_mod_cast (show rad ε i ≤ 8 * (rad ε i / 8) + 7 by omega)
  have hp : 16 * i.A ^ 2 ≤ (i.n : ℝ) ^ ε * i.A ^ 2 := mul_le_mul_of_nonneg_right hi (by positivity)
  constructor <;> linarith

lemma rad_two {ε : ℝ} (he : 0 < ε) : ∀ᶠ i in far.{v} lo hi γ e K N, 2 ≤ rad ε i := by
  filter_upwards [far_power 2 he] with i hi
  have h := rad_ge ε i
  have hA : 1 ≤ i.A ^ 2 := one_le_pow₀ i.scale.1
  have : (2 : ℝ) ≤ rad ε i := by nlinarith
  exact_mod_cast this

section Inputs

variable {U : ℕ → ℝ} {σ : Case.{v} lo hi γ e K N → Gaussian.Law}
  [∀ i, IsProbabilityMeasure (σ i)]

/-- One gain, with an age and a site chosen for each case. -/
lemma gain_growth (hR : UniformRestriction.{v}) (hσ : ∀ i, RoughBy U (σ i))
    (s : Case.{v} lo hi γ e K N → ℝ) (y : Case.{v} lo hi γ e K N → ℤ)
    (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 2 * i.n) :
    Growth (far lo hi γ e K N) (fun i => (σ i).prod i.X.law) Case.A
      (fun i => i.X.current (s i) (y i)) := by
  obtain ⟨M, J, E, h⟩ := hR U
  refine ⟨fun i => (Restrict.current_meas i.X _ _).aemeasurable, fun q hq =>
    ⟨max (M q) 1, by positivity, ?_⟩⟩
  filter_upwards [far_ge 1] with i hi
  exact moment_nat (h i.S i.X i.n i.A (by exact_mod_cast hi) i.scale (σ i) (hσ i) (s i) (hs i).1
    (hs i).2 (y i) q (by exact_mod_cast hq)).1 (zero_le_one.trans i.scale.1)

/-- The losses at all ages and sites, with one constant. -/
lemma losses (hR : UniformRestriction.{v}) (hσ : ∀ i, RoughBy U (σ i)) {ε : ℝ} (he : 0 < ε)
    {ρ : Case.{v} lo hi γ e K N → ℕ} (hρ : Wide ε ρ) (k : Cut) {q : ℕ} (hq : 1 ≤ q) {H : ℝ}
    (hH : 0 < H) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in far lo hi γ e K N, ∀ s : ℝ, 0 ≤ s → s ≤ 2 * i.n →
      ∀ y : ℤ, Integrable (fun z => |restrictLoss i.X k s y (ρ i) z| ^ q) ((σ i).prod i.X.law) ∧
        (∫ z, |restrictLoss i.X k s y (ρ i) z| ^ q ∂(σ i).prod i.X.law) ≤
          C * ((i.n : ℝ) ^ (-H)) ^ q := by
  obtain ⟨M, J, E, h⟩ := hR U
  obtain ⟨c, hc, hw⟩ := hρ
  refine ⟨max (E q H c ε) 1, by positivity, ?_⟩
  filter_upwards [far_ge 1, hw] with i hi hw s h₀ h₁ y
  have hA : 0 < i.A ^ 2 := pow_pos (one_pos.trans_le i.scale.1) 2
  have hm := (h i.S i.X i.n i.A (by exact_mod_cast hi) i.scale (σ i) (hσ i) s h₀ h₁ y q
    (by exact_mod_cast hq)).2.2 H c ε hH hc he (ρ i / i.A ^ 2) ((one_le_div hA).2 hw.1)
    ((le_div_iff₀ hA).2 hw.2) k
  rw [div_mul_cancel₀ _ hA.ne'] at hm
  exact moment_nat hm (Real.rpow_nonneg (Nat.cast_nonneg _) _)

lemma loss_growth (hR : UniformRestriction.{v}) (hσ : ∀ i, RoughBy U (σ i)) {ε : ℝ} (he : 0 < ε)
    {ρ : Case.{v} lo hi γ e K N → ℕ} (hρ : Wide ε ρ) (k : Cut)
    (s : Case.{v} lo hi γ e K N → ℝ) (y : Case.{v} lo hi γ e K N → ℤ)
    (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 2 * i.n) {H : ℝ} (hH : 0 < H) :
    Growth (far lo hi γ e K N) (fun i => (σ i).prod i.X.law) (fun i => (i.n : ℝ) ^ (-H))
      (fun i => restrictLoss i.X k (s i) (y i) (ρ i)) := by
  refine ⟨fun i => Restrict.loss_ae i.X (σ i) k _ _ (Nat.cast_nonneg _), fun q hq => ?_⟩
  obtain ⟨C, hC, h⟩ := losses hR hσ he hρ k hq hH
  exact ⟨C, hC, h.mono fun i hi => hi _ (hs i).1 (hs i).2 _⟩

omit [∀ i, IsProbabilityMeasure (σ i)] in
lemma site_osc {P : Profile ℝ} (h0 : P 0 = 0) {m : ℕ} {x : ℤ} (hx : |x| ≤ m) :
    |P x| ≤ Gaussian.oscillation m 0 P := by
  have h := Finset.le_sup' (s := Gaussian.radius m) (fun i => |P (0 + i) - P 0|)
    (Finset.mem_Icc.mpr (abs_le.1 hx))
  simp only [zero_add, h0, sub_zero] at h
  unfold Gaussian.oscillation
  simpa only [zero_add, h0, sub_zero] using h

omit [∀ i, IsProbabilityMeasure (σ i)] in
/-- The profile at one site, from the moments of its largest increment. -/
lemma site_moment {μ : Gaussian.Law} (h0 : ∀ᵐ P ∂μ, P 0 = 0) (hμ : RoughBy U μ) {m q : ℕ}
    (hm : 1 ≤ m) (hq : 1 ≤ q) {x : ℤ} (hx : |x| ≤ m) :
    Integrable (fun P : Profile ℝ => |P x| ^ q) μ ∧
      (∫ P : Profile ℝ, |P x| ^ q ∂μ) ≤ max (U q) 1 * Real.sqrt m ^ q := by
  obtain ⟨h₁, h₂⟩ := hμ q m 0 hq hm
  have hle : ∀ᵐ P ∂μ, |P x| ^ q ≤ Gaussian.oscillation m 0 P ^ q :=
    h0.mono fun P hP => pow_le_pow_left₀ (abs_nonneg _) (site_osc hP hx) q
  have hi : Integrable (fun P : Profile ℝ => |P x| ^ q) μ :=
    h₁.mono_nonneg ((continuous_abs.measurable.comp
      (measurable_pi_apply x)).pow_const q).aestronglyMeasurable
      (Eventually.of_forall fun _ => by positivity) hle
  refine ⟨hi, (integral_mono_ae hi h₁ hle).trans (h₂.trans ?_)⟩
  rw [← Real.rpow_natCast (Real.sqrt m), Restrict.sqrt_half]
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

lemma site_growth (hξ : ∀ i : Case.{v} lo hi γ e K N, RoughBy U i.ξ) {ε : ℝ} (he : 0 < ε)
    (x : Case.{v} lo hi γ e K N → ℤ) (hx : ∀ i, |x i| ≤ rad ε i) :
    Growth (far lo hi γ e K N) (fun i => i.ξ.prod i.X.law) (size Case.n Case.A ε)
      (fun i z => z.1 (x i)) := by
  refine Growth.mono (u := fun i => Real.sqrt (rad ε i)) ⟨fun i =>
    ((measurable_pi_apply (x i)).comp measurable_fst).aemeasurable, fun q hq =>
    ⟨max (U q) 1, by positivity, ?_⟩⟩ (below_root he between)
  filter_upwards [rad_two he] with i hi
  obtain ⟨h₁, h₂⟩ := site_moment i.walk.1 (hξ i) (by omega : 1 ≤ rad ε i) hq (hx i)
  have hp : MeasurePreserving Prod.fst (i.ξ.prod i.X.law) i.ξ := measurePreserving_fst
  refine ⟨hp.integrable_comp_of_integrable h₁, ?_⟩
  have e₁ := hp.hasLaw.integral_comp h₁.aestronglyMeasurable
  exact e₁.trans_le h₂

end Inputs

end TetrominoDeposition.Mix.Double
