/-
Le Chen. Proof of `LowerScoresSupplyEvery`, second part: the tail of the
reach and of the score over all paths, at any exponential rate and uniformly in the fraction.
It is the input of (E:mix-n-f07-3) of L:mix-n-f07, where the tilt goes up to Θ and the rate
1/2 of `reach_tail` is not enough. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.ScoreEvery

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Mix

open Graphical Cell Ages Ages.Diagram

/-- The growth constant of the paths at the rate L. -/
def pathRate (L : ℝ) : ℝ := 2 * Real.exp L + L + L^2 * Real.exp L

/-- The second order bound of the exponential, for all arguments. -/
lemma exp_second (v : ℝ) : Real.exp v ≤ 1 + v + v^2 * Real.exp |v| := by
  have h : Real.exp v - 1 ≤ v * Real.exp v := by
    have k := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-v)) (Real.exp_pos v).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at k
    linarith
  have g : 1 ≤ Real.exp |v| := Real.one_le_exp (abs_nonneg v)
  have l := Real.add_one_le_exp v
  rcases le_total 0 v with hv | hv
  · rw [abs_of_nonneg hv]
    nlinarith [mul_le_mul_of_nonneg_left h hv]
  · nlinarith [sq_nonneg v, mul_le_mul_of_nonneg_left g (sq_nonneg v)]

variable {Ω : Type*} [MeasurableSpace Ω] {p z : ℝ}

/-- **The tail over all reachable starts at the rate L**, uniformly in the fraction. -/
theorem reach_rate (X : Diagram Ω) (hp : 0 ≤ p) {L : ℝ} (hL : 0 ≤ L) :
    X.law.real {ω | ∃ (x : ℤ) (q : ℝ), X.HasScore 0 p 0 x 0 ω q ∧
      (z < |(x : ℝ)| ∨ z < |q|)} ≤ 3 * Real.exp (pathRate L * p - L * z) := by
  have hd := X.d_pos
  have hα := X.pos
  have hq : X.d ^ 2 = (X.α : ℝ) := Real.sq_sqrt hα.le
  have hd1 : X.d ≤ 1 := by nlinarith [X.α.2.2]
  let T := X.physical p
  have hT : (T : ℝ) = p / X.d ^ 2 := ScoreSupply.clock X hp
  have hdr : X.drift = X.d * ((1 - X.d ^ 2) / X.d ^ 2) := by rw [hq]; rfl
  let S := fun G : Set (List ℤ) =>
    {ω | ∃ l ∈ G, walks (X.N ω) (X.B ω) 0 0 (Ioc 0 T) l}
  let G₁ : Set (List ℤ) := {l | z < sideSteps l}
  let G₂ : Set (List ℤ) := {l | z < X.d * l.count 0 - X.drift * p}
  let G₃ : Set (List ℤ) := {l | z < X.drift * p - X.d * l.count 0}
  have hTn : 0 ≤ (T : ℝ) := T.2
  have e0 : (T : ℝ) * X.d ^ 2 = p := by rw [hT]; field_simp
  have e1 : (T : ℝ) * X.d - X.drift * p = X.d * p := by rw [hT, hdr]; field_simp; ring
  have E0 := Real.exp_pos L
  have l2 : 0 ≤ L^2 * Real.exp L * p := by positivity
  have lp : 0 ≤ L * p := mul_nonneg hL hp
  have ep : 0 ≤ Real.exp L * p := by positivity
  have pe : p ≤ Real.exp L * p := le_mul_of_one_le_left hp (Real.one_le_exp hL)
  have second (v : ℝ) (hv : |v| = L * X.d) :
      (T : ℝ) * (Real.exp v - 1 - v) ≤ L^2 * Real.exp L * p := by
    have a := exp_second v
    have b : Real.exp |v| ≤ Real.exp L := Real.exp_le_exp.mpr (by rw [hv]; nlinarith)
    have c : v^2 = L^2 * X.d^2 := by rw [← sq_abs, hv]; ring
    have e : Real.exp v - 1 - v ≤ L^2 * X.d^2 * Real.exp L := by
      have := mul_le_mul_of_nonneg_left b (sq_nonneg v)
      rw [c] at this a
      linarith
    refine (mul_le_mul_of_nonneg_left e hTn).trans_eq ?_
    linear_combination L^2 * Real.exp L * e0
  have b1 : X.law.real (S G₁) ≤ Real.exp (pathRate L * p - L * z) := by
    have h := every_path X.clocks T 0 G₁ zero_le_one (Real.exp_pos L).le
      (Real.exp_pos (-(L * z))).le fun l hl => by
        rw [one_pow, one_mul, ← Real.exp_natCast_mul, ← Real.exp_add]
        have := mul_le_mul_of_nonneg_left (show z < sideSteps l from hl).le hL
        exact Real.one_le_exp (by linarith)
    refine h.trans ?_
    rw [← Real.exp_add, ← hq]
    refine Real.exp_le_exp.mpr ?_
    have he : (T : ℝ) * (1 + 2 * (X.d ^ 2 * Real.exp L) - 1) = 2 * (Real.exp L * p) := by
      linear_combination 2 * Real.exp L * e0
    rw [he]
    unfold pathRate
    linarith
  have b2 : X.law.real (S G₂) ≤ Real.exp (pathRate L * p - L * z) := by
    have h := every_path X.clocks T 0 G₂ (Real.exp_pos (L * X.d)).le zero_le_one
      (Real.exp_pos (-(L * z) - L * (X.drift * p))).le fun l hl => by
        rw [one_pow, mul_one, ← Real.exp_natCast_mul, ← Real.exp_add]
        have := mul_le_mul_of_nonneg_left
          (show z < X.d * l.count 0 - X.drift * p from hl).le hL
        exact Real.one_le_exp (by linarith)
    refine h.trans ?_
    rw [← Real.exp_add, ← hq]
    refine Real.exp_le_exp.mpr ?_
    have k := second (L * X.d) (abs_of_nonneg (by positivity))
    have m : L * (X.d * p) ≤ L * p := mul_le_mul_of_nonneg_left (by nlinarith) hL
    have e : (T : ℝ) * (L * X.d) = L * (X.drift * p) + L * (X.d * p) := by
      linear_combination L * e1
    unfold pathRate
    linarith [e0]
  have b3 : X.law.real (S G₃) ≤ Real.exp (pathRate L * p - L * z) := by
    have h := every_path X.clocks T 0 G₃ (Real.exp_pos (-(L * X.d))).le zero_le_one
      (Real.exp_pos (-(L * z) + L * (X.drift * p))).le fun l hl => by
        rw [one_pow, mul_one, ← Real.exp_natCast_mul, ← Real.exp_add]
        have := mul_le_mul_of_nonneg_left
          (show z < X.drift * p - X.d * l.count 0 from hl).le hL
        exact Real.one_le_exp (by linarith)
    refine h.trans ?_
    rw [← Real.exp_add, ← hq]
    refine Real.exp_le_exp.mpr ?_
    have k := second (-(L * X.d)) (by rw [abs_neg]; exact abs_of_nonneg (by positivity))
    have m : 0 ≤ L * (X.d * p) := by positivity
    have e : (T : ℝ) * (L * X.d) = L * (X.drift * p) + L * (X.d * p) := by
      linear_combination L * e1
    unfold pathRate
    linarith [e0]
  have hsub : X.law.real {ω | ∃ (x : ℤ) (q : ℝ), X.HasScore 0 p 0 x 0 ω q ∧
      (z < |(x : ℝ)| ∨ z < |q|)} ≤ X.law.real (S G₁ ∪ (S G₂ ∪ S G₃)) := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [search_event X.clocks.1] with ω hω hm
    obtain ⟨x,q,hs,hz⟩ := hm
    obtain ⟨l,hw,hx,rfl⟩ := score_word X hω.1 hs
    rcases hz with hz | hz
    · exact Or.inl ⟨l,hz.trans_le hx,hw⟩
    · rcases lt_abs.mp hz with hz | hz
      · exact Or.inr (Or.inl ⟨l,hz,hw⟩)
      · exact Or.inr (Or.inr ⟨l,by rwa [neg_sub] at hz,hw⟩)
  refine hsub.trans ((measureReal_union_le _ _).trans ?_)
  linarith [measureReal_union_le (μ := X.law) (S G₂) (S G₃)]

end TetrominoDeposition.Mix
