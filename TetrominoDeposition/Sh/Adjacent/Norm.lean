/-
Le Chen. T:sh-order, SQ3 unit W2. The squares of a normalized increment and of its confined
copy are close when the two losses are small in the first norm and bounded in the eighth.
Book, Chapter 20.
-/
module

public import TetrominoDeposition.Cell.BlockCompareNorm

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory Filter

namespace TetrominoDeposition.Sh.Adjacent

open Cell.BlockCompareProof

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The first and the eighth moment of a loss. -/
def Small (P : Measure Ω) (G : Ω → ℝ) (e K : ℝ) : Prop :=
  AEMeasurable G P ∧ Integrable G P ∧ (∫ ω, |G ω| ∂P) ≤ e ∧
    Integrable (fun ω => |G ω| ^ 8) P ∧ (∫ ω, |G ω| ^ 8 ∂P) ≤ K

lemma near_squares {F G H Y : Ω → ℝ} {w e K : ℝ} (hw : 1 ≤ w) (he : 0 < e) (hK : 1 ≤ K)
    (mF : AEMeasurable F P) (iF : Integrable (fun ω => |F ω| ^ 8) P)
    (hF : (∫ ω, |F ω| ^ 8 ∂P) ≤ K) (hG : Small P G e K) (hH : Small P H e K)
    (hY : ∀ ω, Y ω = F ω - (G ω - H ω) / w) :
    AEMeasurable Y P ∧ MemLp (fun ω => F ω ^ 2 - Y ω ^ 2) 2 P ∧
      (∫ ω, (F ω ^ 2 - Y ω ^ 2) ^ 2 ∂P) ≤ (2 * e) ^ ((2 : ℝ) / 7) * (256 * (256 * (256 * K))) ∧
      Integrable (fun ω => Y ω ^ 4) P ∧ (∫ ω, Y ω ^ 4 ∂P) ≤ 1 + 256 * (256 * K) := by
  obtain ⟨mG, iG, hG1, iG8, hG8⟩ := hG
  obtain ⟨mH, iH, hH1, iH8, hH8⟩ := hH
  have w0 : 0 < w := by linarith
  let U := fun ω => (G ω + -H ω) / w
  have mU : AEMeasurable U P := (mG.add mH.neg).div_const _
  have eY (ω : Ω) : F ω + (-U) ω = Y ω := by rw [Pi.neg_apply, hY]; simp only [U]; ring
  have mY : AEMeasurable Y P := (mF.add mU.neg).congr (.of_forall eY)
  have hdiv (x : ℝ) : |x / w| ≤ |x| := by
    rw [abs_div, abs_of_pos w0]; exact div_le_self (abs_nonneg _) hw
  have iS : Integrable (fun ω => |G ω| + |H ω|) P := iG.abs.add iH.abs
  have hU1 (ω : Ω) : |U ω| ≤ |G ω| + |H ω| :=
    (hdiv _).trans ((abs_add_le _ _).trans_eq (by rw [abs_neg]))
  have iU : Integrable U P := iS.mono' mU.aestronglyMeasurable (.of_forall hU1)
  have hU : (∫ ω, |U ω| ∂P) ≤ 2 * e := by
    refine (integral_mono iU.abs iS hU1).trans ?_
    rw [integral_add iG.abs iH.abs]
    linarith
  have nH : Integrable (fun ω => |-H ω| ^ 8) P ∧ (∫ ω, |-H ω| ^ 8 ∂P) ≤ K := by
    simpa only [abs_neg] using And.intro iH8 hH8
  have hU8 : Integrable (fun ω => |U ω| ^ 8) P ∧ (∫ ω, |U ω| ^ 8 ∂P) ≤ 256 * K := by
    obtain ⟨h1, h2⟩ := eighth_add mG.aestronglyMeasurable mH.neg.aestronglyMeasurable
      iG8 hG8 nH.1 nH.2
    have hle (ω : Ω) : |U ω| ^ 8 ≤ |G ω + -H ω| ^ 8 := pow_le_pow_left₀ (abs_nonneg _) (hdiv _) 8
    have i : Integrable (fun ω => |U ω| ^ 8) P :=
      h1.mono' (mU.norm.pow_const 8).aestronglyMeasurable (.of_forall fun ω => by
        rw [Real.norm_of_nonneg (by positivity)]; exact hle ω)
    exact ⟨i, (integral_mono i h1 hle).trans h2⟩
  have nU : Integrable (fun ω => |(-U) ω| ^ 8) P ∧ (∫ ω, |(-U) ω| ^ 8 ∂P) ≤ 256 * K := by
    simpa only [Pi.neg_apply, abs_neg] using hU8
  have hF8 : (∫ ω, |F ω| ^ 8 ∂P) ≤ 256 * K := by linarith
  have hY8 : Integrable (fun ω => |Y ω| ^ 8) P ∧ (∫ ω, |Y ω| ^ 8 ∂P) ≤ 256 * (256 * K) := by
    simpa only [eY] using eighth_add mF.aestronglyMeasurable mU.neg.aestronglyMeasurable
      iF hF8 nU.1 nU.2
  have hV8 := eighth_add mF.aestronglyMeasurable mY.aestronglyMeasurable
    iF (hF8.trans (by linarith : 256 * K ≤ 256 * (256 * K))) hY8.1 hY8.2
  have h := product_bound (P := P) (U := U) (V := fun ω => F ω + Y ω)
    (a := 2 * e) (K := 256 * (256 * (256 * K))) (by positivity) (by linarith)
    mU.aestronglyMeasurable (mF.add mY).aestronglyMeasurable iU hU
    hU8.1 (hU8.2.trans (by linarith)) hV8.1 hV8.2
  have eD (ω : Ω) : U ω * (F ω + Y ω) = F ω ^ 2 - Y ω ^ 2 := by
    rw [← eY, Pi.neg_apply]; ring
  simp only [eD] at h
  refine ⟨mY, h.1, h.2, ?_⟩
  have hle (ω : Ω) : Y ω ^ 4 ≤ 1 + |Y ω| ^ 8 := by
    have : |Y ω| ^ 8 = (Y ω ^ 4) ^ 2 := by
      rw [← pow_mul, show 4 * 2 = 2 * 4 by norm_num, show 8 = 2 * 4 by norm_num, pow_mul,
        sq_abs, ← pow_mul]
    rw [this]; nlinarith [sq_nonneg (Y ω ^ 4 - 1)]
  have iR := (integrable_const (μ := P) (1 : ℝ)).add hY8.1
  have i : Integrable (fun ω => Y ω ^ 4) P :=
    iR.mono' (mY.pow_const 4).aestronglyMeasurable (.of_forall fun ω => by
      rw [Real.norm_of_nonneg (by positivity)]; exact hle ω)
  refine ⟨i, (integral_mono i iR hle).trans ?_⟩
  refine (integral_add (integrable_const _) hY8.1).trans_le ?_
  rw [integral_const, probReal_univ, one_smul]
  linarith [hY8.2]

end TetrominoDeposition.Sh.Adjacent
