/-
Le Chen. L:mix-a7, step 1: the first allowance D₁, which is A plus the
largest second norm of the flat score about r g up to the age s, is finite, and the three
tests of L:power-path-test hold at slope 1/A with the allowance M D₁. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.DisplacementTarget
public import TetrominoDeposition.Mix.GrowthReduction
public import TetrominoDeposition.Mix.ScoreBias
public import TetrominoDeposition.Mix.ScoreUniform
public import TetrominoDeposition.Speed.StrictClauses
public import TetrominoDeposition.Ages.SpeedInputSpread
public import TetrominoDeposition.Cell.FixedTestsMean
public import TetrominoDeposition.Cell.FixedTestsSpatial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Mix.Displace

open Graphical Cell
open Ages (Diagram)
open Ages.SpeedInputProof (score_int score_eq)

universe v

variable {S : Type v} [MeasurableSpace S] (X : Diagram S)

/-- The flat score at the site 0 about r g. -/
def cen (r : ℝ) (ω : S) : ℝ := X.score 0 r 0 0 ω - r * X.speed 0

/-- Its second norm. -/
def size (r : ℝ) : ℝ := √(∫ ω, cen X r ω ^ 2 ∂X.law)

/-- The first allowance D₁. -/
def allow (s A : ℝ) : ℝ := A + sSup (size X '' Icc 0 s)

lemma physical_coe {r : ℝ} (hr : 0 ≤ r) : (X.physical r : ℝ) = r / X.α :=
  Real.coe_toNNReal _ (div_nonneg hr X.pos.le)

lemma d_sq : X.d * X.d = (X.α : ℝ) := Real.mul_self_sqrt X.pos.le

/-- The score about r times the speed at its slope, in physical units. -/
lemma units {r : ℝ} (hr : 0 ≤ r) (u : ℝ) (y : ℤ) (ω : S) :
    X.score 0 r u y ω - r * X.speed u =
      X.d * (scoreFromZero X.N (marks ∘ X.B) .output (u / X.d) y (X.physical r) ω -
        X.physical r * velocity X.law X.N (marks ∘ X.B) (u / X.d)) := by
  have hd := X.d_pos
  rw [score_eq, physical_coe X hr, Diagram.speed, ← d_sq]
  field_simp
  ring

lemma cen_int (r : ℝ) : Integrable (cen X r) X.law :=
  (score_int X 0 r 0 0).sub (integrable_const _)

lemma cen_two {r : ℝ} (hr : 0 ≤ r) : MemLp (cen X r) 2 X.law :=
  (score_square uniformScore.{v} X hr).sub (memLp_const _)

lemma cen_sq_int {r : ℝ} (hr : 0 ≤ r) : Integrable (fun ω => cen X r ω ^ 2) X.law :=
  (cen_two X hr).integrable_sq

/-- The second norms are bounded on a bounded range of ages. -/
lemma size_bdd (s : ℝ) : BddAbove (size X '' Icc 0 s) := by
  obtain ⟨_,_,h⟩ := uniformScore.{v} 0 le_rfl
  obtain ⟨-,h,-,-,-,-⟩ := h S X
  obtain ⟨hinc,hexp,-,hle,-⟩ := h 0 (by simp)
  have hD : 0 < stickyGain 0 := by unfold stickyGain; positivity
  let θ := 1/(2*stickyGain 0)
  have hθ : 0 < θ := by positivity
  let W := (1 + stickyGain 0 ^ 2) * θ ^ 2
  have hW : 0 ≤ W := by positivity
  let G := |s * X.speed 0| + |X.mean 0 0|
  refine ⟨√(2 * (2 * Real.exp (W * s) / θ ^ 2) + 2 * G ^ 2),?_⟩
  rintro _ ⟨r,⟨hr,hrs⟩,rfl⟩
  refine Real.sqrt_le_sqrt ?_
  let F := fun ω => X.score 0 r 0 0 ω - X.mean r 0
  have hF : MemLp F 2 X.law := (score_square uniformScore.{v} X hr).sub (memLp_const _)
  obtain ⟨i₁,e₁⟩ := hexp r θ hr (abs_of_pos hθ).le 0
  obtain ⟨i₂,e₂⟩ := hexp r (-θ) hr (by rw [abs_neg]; exact (abs_of_pos hθ).le) 0
  have ew : (1 + stickyGain 0 ^ 2) * θ ^ 2 * r ≤ W * s := mul_le_mul_of_nonneg_left hrs hW
  have hsq : ∫ ω, F ω ^ 2 ∂X.law ≤ 2 * Real.exp (W * s) / θ ^ 2 := by
    rw [le_div_iff₀ (by positivity),← integral_mul_const]
    calc ∫ ω, F ω ^ 2 * θ ^ 2 ∂X.law
        ≤ ∫ ω, (Real.exp (θ * F ω) + Real.exp (-θ * F ω)) ∂X.law := by
          refine integral_mono (hF.integrable_sq.mul_const _) (i₁.add i₂) fun ω => ?_
          have := square_le_exp (θ * F ω)
          rw [← neg_mul] at this
          change F ω ^ 2 * θ ^ 2 ≤ Real.exp (θ * F ω) + Real.exp (-θ * F ω)
          nlinarith only [this]
      _ ≤ _ := by
          rw [integral_add i₁ i₂]
          rw [neg_sq] at e₂
          linarith only [e₁.trans (Real.exp_le_exp.2 ew),e₂.trans (Real.exp_le_exp.2 ew)]
  have hg : |X.mean r 0 - r * X.speed 0| ≤ G := by
    have h₀ : 0 ≤ X.speed 0 := by simpa using Speed.abs_le_speed X 0
    have h₁ := (hinc 0 r le_rfl hr).1
    have h₂ := hle r hr
    have h₃ : r * X.speed 0 ≤ s * X.speed 0 := mul_le_mul_of_nonneg_right hrs h₀
    rw [abs_of_nonpos (by linarith only [h₂])]
    linarith only [h₁,h₃,neg_abs_le (X.mean 0 0),le_abs_self (s * X.speed 0)]
  have hG : (X.mean r 0 - r * X.speed 0) ^ 2 ≤ G ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hg 2
  calc ∫ ω, cen X r ω ^ 2 ∂X.law ≤ ∫ ω, (2 * F ω ^ 2 + 2 * G ^ 2) ∂X.law := by
        refine integral_mono (cen_sq_int X hr)
          ((hF.integrable_sq.const_mul 2).add (integrable_const _)) fun ω => ?_
        have e : cen X r ω = F ω + (X.mean r 0 - r * X.speed 0) := by simp only [cen,F]; ring
        change cen X r ω ^ 2 ≤ 2 * F ω ^ 2 + 2 * G ^ 2
        rw [e]
        nlinarith only [hG,sq_nonneg (F ω - (X.mean r 0 - r * X.speed 0))]
    _ ≤ _ := by
        rw [integral_add (hF.integrable_sq.const_mul 2) (integrable_const _),integral_const_mul,
          integral_const,probReal_univ,one_smul]
        linarith only [hsq]

lemma size_nonneg (r : ℝ) : 0 ≤ size X r := Real.sqrt_nonneg _

lemma size_le {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) (A : ℝ) : size X r ≤ allow X s A - A := by
  rw [allow,add_sub_cancel_left]
  exact le_csSup (size_bdd X s) ⟨r,⟨hr,hrs⟩,rfl⟩

lemma le_allow {s : ℝ} (hs : 0 ≤ s) (A : ℝ) : A ≤ allow X s A := by
  linarith only [size_le X le_rfl hs A,size_nonneg X 0]

/-- The first moment is at most the second norm. -/
lemma first_le {r : ℝ} (hr : 0 ≤ r) : ∫ ω, |cen X r ω| ∂X.law ≤ size X r := by
  have := FixedTests.l1_le_l2 (cen_two X hr)
  rwa [FixedTests.l2_eq (cen_two X hr)] at this

lemma square_le {r : ℝ} : ∫ ω, cen X r ω ^ 2 ∂X.law = size X r ^ 2 :=
  (Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)).symm

/-- The second test: the largest excess within the distance b. -/
lemma rise_two {r b O : ℝ} (hr : 0 ≤ r) (hb : 0 ≤ b)
    (ho : Integrable (fun ω => Gaussian.oscillation ⌈b⌉₊ 0 (fun i => X.score 0 r 0 i ω) ^ 2) X.law)
    (ho' : ∫ ω, Gaussian.oscillation ⌈b⌉₊ 0 (fun i => X.score 0 r 0 i ω) ^ 2 ∂X.law ≤ O) :
    Integrable (fun ω => X.rise 0 r b ω ^ 2) X.law ∧
      ∫ ω, X.rise 0 r b ω ^ 2 ∂X.law ≤ 2 * size X r ^ 2 + 2 * O := by
  let c := r * X.speed 0
  let Q := fun ω => Gaussian.oscillation ⌈b⌉₊ 0 (fun i => X.score 0 r 0 i ω)
  have e : X.rise 0 r b = (FixedTests.sites b).sup' (FixedTests.sites_nonempty hb)
      (fun i ω => max (X.score 0 r 0 i ω - c) 0) := by
    funext ω
    exact FixedTests.testMax_eq (fun i => X.score 0 r 0 i) c b hb ω
  have hm : AEMeasurable (X.rise 0 r b) X.law := by
    rw [e]
    exact FixedTests.aem_sup' _ fun i _ =>
      ((score_int X 0 r 0 i).aemeasurable.sub_const c).max aemeasurable_const
  have h₀ : (0:ℤ) ∈ FixedTests.sites b := by simp [FixedTests.sites,Gaussian.radius,hb]
  have hn (ω : S) : 0 ≤ X.rise 0 r b ω := by
    rw [e,Finset.sup'_apply]
    exact (le_max_right _ 0).trans
      (Finset.le_sup' (fun i => max (X.score 0 r 0 i ω - c) 0) h₀)
  have hl (ω : S) : X.rise 0 r b ω ≤ |cen X r ω| + Q ω := by
    rw [e,Finset.sup'_apply]
    exact FixedTests.testMax_le (fun i => X.score 0 r 0 i ω) c b hb
  have hq (ω : S) : X.rise 0 r b ω ^ 2 ≤ 2 * cen X r ω ^ 2 + 2 * Q ω ^ 2 := by
    have := pow_le_pow_left₀ (hn ω) (hl ω) 2
    nlinarith only [this,sq_abs (cen X r ω),sq_nonneg (|cen X r ω| - Q ω)]
  have hi := ((cen_sq_int X hr).const_mul 2).add (ho.const_mul 2)
  have hi' : Integrable (fun ω => X.rise 0 r b ω ^ 2) X.law :=
    hi.mono' (hm.pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hq ω)
  refine ⟨hi',(integral_mono hi' hi hq).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add ((cen_sq_int X hr).const_mul 2) (ho.const_mul 2),integral_const_mul,
    integral_const_mul,square_le]
  linarith only [ho']

/-- The third test, from the relation s K(l) = 1/l. -/
lemma tilts_three {s l D K : ℝ} (hs : 0 ≤ s) (hK : 0 < K)
    (hk : s * (X.speed l - X.speed 0) ≤ D) (hy : ∫ ω, |cen X s ω| ∂X.law ≤ D) :
    X.law.real {ω | K < X.score 0 s (0+l) 0 ω + X.score 0 s (0-l) 0 ω - 2*s*X.speed 0} ≤
      12 * D / K := by
  have hd := X.d_pos
  have h := FixedTests.test_three X.clocks (X.physical s) (l / X.d) (D / X.d) (K / X.d)
    (div_pos hK hd) ?_ ?_
  · refine le_trans (measureReal_mono fun ω hω => ?_) (h.trans_eq (by field_simp))
    have e₁ := score_eq X s (0+l) 0 ω
    have e₂ := score_eq X s (0-l) 0 ω
    have e₃ := units X hs 0 0 ω
    rw [score_eq,zero_div] at e₃
    change K < X.score 0 s (0+l) 0 ω + X.score 0 s (0-l) 0 ω - 2*s*X.speed 0 at hω
    change K / X.d < _
    rw [div_lt_iff₀ hd]
    rw [e₁,e₂,zero_add,zero_sub,neg_div] at hω
    linarith only [hω,e₃]
  · rw [le_div_iff₀ hd]
    refine le_trans (le_of_eq ?_) hk
    rw [physical_coe X hs,← d_sq]
    simp only [Shells.Variables.kappa,Diagram.speed,zero_div]
    field_simp
    ring
  · rw [le_div_iff₀ hd,mul_comm,← integral_const_mul]
    refine le_trans (le_of_eq (integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_))) hy
    have e := units X hs 0 0 ω
    rw [zero_div] at e
    change X.d * |_| = |cen X s ω|
    rw [cen,e,abs_mul,abs_of_pos hd]

/-- **Step 1.** The three tests at slope 1/A with the allowance M D₁. -/
theorem tests {O : ℝ} (hO : 0 ≤ O) {η M s A : ℝ} (hη : 0 < η) (hs : 1 ≤ s)
    (hA : IsScale X s A) (hM : 2 + 4 * O ≤ M) (hM' : 12 / η ≤ M)
    (ho : ∀ m : ℕ, 1 ≤ m →
      Integrable (fun ω => Gaussian.oscillation m 0 (fun i => X.score 0 s 0 i ω) ^ 2) X.law ∧
      ∫ ω, Gaussian.oscillation m 0 (fun i => X.score 0 s 0 i ω) ^ 2 ∂X.law ≤ O * m) :
    X.TestAt η 0 s (1/A) (M * allow X s A) := by
  have hs0 : 0 ≤ s := by linarith only [hs]
  obtain ⟨hA1,hAs⟩ := hA
  have hA0 : 0 < A := by linarith only [hA1]
  have hM2 : 2 ≤ M := by linarith only [hM,hO]
  let D := allow X s A
  have hAD : A ≤ D := le_allow X hs0 A
  have hD0 : 0 < D := by linarith only [hAD,hA0]
  have hDM : D ≤ M * D := by nlinarith only [hD0,hM2]
  have hsz {r : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) : size X r ≤ D := by
    linarith only [size_le X hr hrs A,hA0]
  have hl : M * D / (1/A) = M * D * A := by rw [div_div_eq_mul_div,div_one]
  have h1 : 1 ≤ M * D * A := by nlinarith only [hA1,hDM,hAD]
  have hceil : (⌈M * D * A⌉₊ : ℝ) ≤ 2 * (M * D * A) := by
    linarith only [(Nat.ceil_lt_add_one (by linarith only [h1] : 0 ≤ M * D * A)).le,h1]
  have hc1 : 1 ≤ ⌈M * D * A⌉₊ := Nat.one_le_ceil_iff.2 (by linarith only [h1])
  obtain ⟨i,hi⟩ := ho _ hc1
  obtain ⟨j,hj⟩ := rise_two X hs0 (by linarith only [h1]) i hi
  refine ⟨fun p hp => ?_,?_,?_,?_⟩
  · exact (first_le X hp.1).trans ((hsz hp.1 hp.2).trans hDM)
  · change Integrable (fun ω => X.rise 0 s (M * D / (1/A)) ω ^ 2) X.law
    rw [hl]; exact j
  · change ∫ ω, X.rise 0 s (M * D / (1/A)) ω ^ 2 ∂X.law ≤ (M * D) ^ 2
    rw [hl]
    refine hj.trans ?_
    have h₁ : size X s ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (size_nonneg X s) (hsz hs0 le_rfl) 2
    have h₂ : O * (⌈M * D * A⌉₊ : ℝ) ≤ O * (2 * (M * D * D)) :=
      mul_le_mul_of_nonneg_left (hceil.trans (by
        have : M * D * A ≤ M * D * D := mul_le_mul_of_nonneg_left hAD (by positivity)
        linarith only [this])) hO
    have h₃ : (2 + 4 * O * M) * D ^ 2 ≤ M ^ 2 * D ^ 2 :=
      mul_le_mul_of_nonneg_right (by nlinarith only [hM,hM2,hO]) (sq_nonneg D)
    nlinarith only [h₁,h₂,h₃]
  · refine (tilts_three X hs0 (by positivity : 0 < M * D) (D := D) ?_ ?_).trans ?_
    · exact hAs.le.trans hAD
    · exact (first_le X hs0).trans (hsz hs0 le_rfl)
    · rw [div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ hη] at hM'
      nlinarith only [hM',hD0]

end TetrominoDeposition.Mix.Displace
