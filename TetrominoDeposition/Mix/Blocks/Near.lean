/-
Le Chen. First part: the flat heights restricted to near paths, the
estimate for one block, and the age that belongs to a given scale. All constants are common to
all fractions. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.MaximaTarget
public import TetrominoDeposition.Mix.ScaleClosure
public import TetrominoDeposition.Cell.SquareBlocksClosure
public import TetrominoDeposition.Cell.SpatialOscillationSplit

@[expose] public section
noncomputable section

open MeasureTheory Set ProbabilityTheory

namespace TetrominoDeposition.Mix.Blocks

open Graphical (Profile)
open Ages (Diagram)
open Endgame (Cut Moment)
open Cell.BlockCompareProof

universe v

section OneBlock

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- If Z is near F and F is near Y in first norm, and the eighth moments are bounded, then the
squares of Z and Y are near in second norm, and Y has a bounded fourth moment. -/
lemma one_block {Z F Y : Ω → ℝ} {a b K : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hK : 1 ≤ K)
    (mZ : AEMeasurable Z P) (mF : AEMeasurable F P) (mY : AEMeasurable Y P)
    (h1 : Integrable (fun ω => Z ω - F ω) P ∧ ∫ ω, |Z ω - F ω| ∂P ≤ a)
    (h2 : Integrable (fun ω => F ω - Y ω) P ∧ ∫ ω, |F ω - Y ω| ∂P ≤ b)
    (hZ : Integrable (fun ω => |Z ω| ^ 8) P ∧ ∫ ω, |Z ω| ^ 8 ∂P ≤ K)
    (hF : Integrable (fun ω => |F ω| ^ 8) P ∧ ∫ ω, |F ω| ^ 8 ∂P ≤ K)
    (hL : Integrable (fun ω => |F ω - Y ω| ^ 8) P ∧ ∫ ω, |F ω - Y ω| ^ 8 ∂P ≤ K) :
    MemLp (fun ω => Z ω ^ 2 - Y ω ^ 2) 2 P ∧
      (∫ ω, (Z ω ^ 2 - Y ω ^ 2) ^ 2 ∂P) ≤ (a + b) ^ ((2:ℝ)/7) * (256 * (256 * K)) ∧
      Integrable (fun ω => Y ω ^ 4) P ∧ (∫ ω, Y ω ^ 4 ∂P) ≤ 1 + 256 * K := by
  have K0 : 0 < K := by linarith
  have nL : Integrable (fun ω => |-(F ω - Y ω)| ^ 8) P ∧
      ∫ ω, |-(F ω - Y ω)| ^ 8 ∂P ≤ K := by simpa only [abs_neg] using hL
  have hY : Integrable (fun ω => |Y ω| ^ 8) P ∧ ∫ ω, |Y ω| ^ 8 ∂P ≤ 256 * K := by
    have h := eighth_add mF.aestronglyMeasurable (mF.sub mY).neg.aestronglyMeasurable
      hF.1 hF.2 nL.1 nL.2
    have e (ω : Ω) : F ω + (-(F - Y)) ω = Y ω := by simp
    simpa only [e] using h
  have nY : Integrable (fun ω => |-Y ω| ^ 8) P ∧ ∫ ω, |-Y ω| ^ 8 ∂P ≤ 256 * K := by
    simpa only [abs_neg] using hY
  have hZ' : ∫ ω, |Z ω| ^ 8 ∂P ≤ 256 * K := by linarith [hZ.2]
  have hU := eighth_add mZ.aestronglyMeasurable mY.neg.aestronglyMeasurable hZ.1 hZ' nY.1 nY.2
  have hV := eighth_add mZ.aestronglyMeasurable mY.aestronglyMeasurable hZ.1 hZ' hY.1 hY.2
  have iU : Integrable (fun ω => Z ω + (-Y) ω) P :=
    (h1.1.add h2.1).congr (.of_forall fun ω => by simp only [Pi.add_apply, Pi.neg_apply]; ring)
  have bU : ∫ ω, |Z ω + (-Y) ω| ∂P ≤ a + b := by
    refine (integral_mono iU.abs (h1.1.abs.add h2.1.abs) fun ω => ?_).trans
      ((integral_add h1.1.abs h2.1.abs).trans_le (add_le_add h1.2 h2.2))
    change |Z ω + -Y ω| ≤ |Z ω - F ω| + |F ω - Y ω|
    rw [show Z ω + -Y ω = (Z ω - F ω) + (F ω - Y ω) by ring]
    exact abs_add_le _ _
  have h := product_bound (P := P) (U := fun ω => Z ω + (-Y) ω) (V := fun ω => Z ω + Y ω)
    (a := a + b) (K := 256 * (256 * K)) (by linarith) (by linarith)
    (mZ.add mY.neg).aestronglyMeasurable (mZ.add mY).aestronglyMeasurable iU bU hU.1 hU.2 hV.1 hV.2
  have e (ω : Ω) : (Z ω + (-Y) ω) * (Z ω + Y ω) = Z ω ^ 2 - Y ω ^ 2 := by
    rw [Pi.neg_apply]; ring
  simp only [e] at h
  have hle (ω : Ω) : Y ω ^ 4 ≤ 1 + |Y ω| ^ 8 := by
    have : |Y ω| ^ 8 = (Y ω ^ 4) ^ 2 := by
      rw [← abs_pow, abs_of_nonneg (by positivity)]; ring
    rw [this]; nlinarith [sq_nonneg (Y ω ^ 4 - 1)]
  have iR := (integrable_const (μ := P) (1:ℝ)).add hY.1
  have i4 : Integrable (fun ω => Y ω ^ 4) P :=
    iR.mono' (mY.pow_const 4).aestronglyMeasurable (.of_forall fun ω => by
      rw [Real.norm_of_nonneg (by positivity)]; exact hle ω)
  refine ⟨h.1, h.2, i4, (integral_mono i4 iR hle).trans ?_⟩
  refine (integral_add (integrable_const _) hY.1).trans_le ?_
  rw [integral_const, probReal_univ, one_smul]
  linarith [hY.2]

omit [IsProbabilityMeasure P] in
/-- The oscillation bounds the normalized increment over l bonds. -/
lemma increment_eighth {W : Ω → Profile ℝ} (mW : ∀ i, AEMeasurable (fun ω => W ω i) P) {O : ℝ}
    {l : ℕ} (hl : 1 ≤ l) (y : ℤ)
    (h : Integrable (fun ω => Gaussian.oscillation l y (W ω) ^ 8) P ∧
      ∫ ω, Gaussian.oscillation l y (W ω) ^ 8 ∂P ≤ O * (l:ℝ) ^ (((8:ℕ):ℝ) / 2)) :
    Integrable (fun ω => |(W ω (y+l) - W ω y) / Real.sqrt l| ^ 8) P ∧
      ∫ ω, |(W ω (y+l) - W ω y) / Real.sqrt l| ^ 8 ∂P ≤ O := by
  have l0 : (0:ℝ) < l := by exact_mod_cast hl
  have s0 := Real.sqrt_pos.2 l0
  have p : Real.sqrt l ^ 8 = (l:ℝ) ^ (((8:ℕ):ℝ) / 2) := by
    rw [show ((8:ℕ):ℝ) / 2 = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast,
      show Real.sqrt l ^ 8 = (Real.sqrt l ^ 2) ^ 4 by ring, Real.sq_sqrt l0.le]
  have le (ω : Ω) : |(W ω (y+l) - W ω y) / Real.sqrt l| ^ 8 ≤
      Gaussian.oscillation l y (W ω) ^ 8 / Real.sqrt l ^ 8 := by
    rw [abs_div, abs_of_pos s0, div_pow]
    gcongr
    exact Cell.SpatialOscillation.inside _ (by omega) (by omega)
  have i := h.1.div_const (Real.sqrt l ^ 8)
  have j : Integrable (fun ω => |(W ω (y+l) - W ω y) / Real.sqrt l| ^ 8) P :=
    i.mono' ((((mW _).sub (mW _)).div_const _).norm.pow_const 8).aestronglyMeasurable
      (.of_forall fun ω => by rw [Real.norm_of_nonneg (by positivity)]; exact le ω)
  refine ⟨j, (integral_mono j i le).trans ?_⟩
  rw [integral_div, div_le_iff₀ (by positivity), p]
  exact h.2

end OneBlock

variable {S : Type v} [MeasurableSpace S] (X : Diagram S)

/-- Every A ≥ 1 is the scale at one age, since the speed grows strictly from slope zero. -/
lemma age_of_scale {A : ℝ} (hA : 1 ≤ A) : ∃ s : ℝ, 0 < s ∧ IsScale X s A := by
  have A0 : 0 < A := zero_lt_one.trans_le hA
  have g : 0 < X.speed (1/A) - X.speed 0 :=
    sub_pos.2 (Speed.speed_gain X (one_div_pos.2 A0))
  exact ⟨A / (X.speed (1/A) - X.speed 0), div_pos A0 g, hA, div_mul_cancel₀ _ g.ne'⟩

/-- The height from the zero profile, in sticky units, over paths that stay within r of y. -/
def near (s r : ℝ) (y : ℤ) (ω : S) : ℝ :=
  X.d * Endgame.limited .path y r (X.N ω) (X.B ω) (X.physical s) 0

/-- What the restriction costs. -/
def nearLoss (s r : ℝ) (y : ℤ) (ω : S) : ℝ :=
  X.d * Endgame.height (X.N ω) (X.B ω) (X.physical s) y 0 - near X s r y ω

lemma zero_rough : RoughBy (fun _ => 0) (Measure.dirac (0 : Profile ℝ)) := by
  intro q m y hq _
  have z : Gaussian.oscillation m y (0 : Profile ℝ) = 0 := by
    simp [Gaussian.oscillation]
  refine ⟨integrable_dirac (by simp), ?_⟩
  rw [integral_dirac, z, zero_pow (by omega), zero_mul]

/-- G2 for the zero profile: one table of constants bounds every moment of the loss. -/
theorem near_loss (h : UniformRestriction.{v}) : ∃ E : ℝ → ℝ → ℝ → ℝ → ℝ,
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (s A : ℝ), 1 ≤ s → IsScale X s A →
      ∀ (y : ℤ) (q H c ε : ℝ), 1 ≤ q → 0 < H → 0 < c → 0 < ε →
        ∀ m : ℝ, 1 ≤ m → c * s ^ ε ≤ m →
          Moment X.law (nearLoss X s (m * A ^ 2) y) q (E q H c ε) (s ^ (-H)) := by
  obtain ⟨_, _, E, h⟩ := h fun _ => 0
  refine ⟨E, fun S _ X s A hs hA y q H c ε hq hH hc hε m hm hcm => ?_⟩
  obtain ⟨a, b, d⟩ := (h S X s A hs hA (Measure.dirac 0) zero_rough s (by linarith) (by linarith)
    y q hq).2.2 H c ε hH hc hε m hm hcm .path
  have e (ω : S) : restrictLoss X .path s y (m * A ^ 2) (0, ω) = nearLoss X s (m * A ^ 2) y ω := by
    have z : (fun i : ℤ => (0 : Profile ℝ) i / X.d) = 0 := by funext i; simp
    simp only [restrictLoss, nearLoss, near, z]
  have g : Measurable (Prod.mk (0 : Profile ℝ) : S → Profile ℝ × S) := measurable_prodMk_left
  rw [Measure.dirac_prod] at a b d
  rw [integral_map g.aemeasurable b.aestronglyMeasurable] at d
  have a := a.comp_measurable g
  have b := b.comp_measurable g
  simp only [Function.comp_def, e] at a b d
  exact ⟨a, b, d⟩

end TetrominoDeposition.Mix.Blocks
