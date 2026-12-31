/-
Le Chen. The square identity of P:mix-c4 for the sticky weights at every
size, the sign of the price weight, and the difference of two price weights (Chapter 19).
-/
module

public import TetrominoDeposition.Mix.WeightsTarget
public import TetrominoDeposition.Mix.SpeedModel
public import TetrominoDeposition.Gaussian.FlatMixed.Experiment

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Mix.Subtract

open Ages (Diagram)
open Exchange
open Gaussian (offered)
open Gaussian.FlatSide (experiment)

universe v

variable {S : Type v} [MeasurableSpace S] (X : Diagram S)

/-- The weights see the size only through the horizon. -/
lemma size_free {hor hor' : ℕ → ℝ} {n m : ℕ} (e : hor n = hor' m) (good : Set S)
    (l : Ordered.Offers) : priceTotal X hor good n l = priceTotal X hor' good m l := by
  simp only [priceTotal, stickyFamily, priceFamilyP, PFamily.ν, PFamily.N, e]

/-- The change of units for a maximum over offers. -/
lemma offered_units {A : Finset ℤ} (hA : A.Nonempty) (f L : ℤ → ℝ) {d : ℝ} (hd : 0 < d) (c : ℝ) :
    offered A hA f (fun i => d * L i - c) = d * offered A hA (fun i => f i / d) L - c := by
  have e (i : ℤ) : d * L i - c + f i = d * (L i + f i / d) - c := by field_simp; ring
  unfold offered
  simp only [e]
  refine le_antisymm (Finset.sup'_le _ _ fun i hi => ?_) ?_
  · have := mul_le_mul_of_nonneg_left (Finset.le_sup' (fun i => L i + f i / d) hi) hd.le
    linarith
  · obtain ⟨i, hi, k⟩ := Finset.exists_mem_eq_sup' hA fun i => L i + f i / d
    rw [k]
    exact Finset.le_sup' (fun i => d * (L i + f i / d) - c) hi

/-- A good clock set at one horizon function is good at each of its values. -/
lemma good_const {hor : ℕ → ℝ} {good : Set S} (h : GoodSetP X.law X.N X.B hor good) (n : ℕ) :
    GoodSetP X.law X.N X.B (fun _ => hor n) good :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, fun ω hω a _ q => h.2.2.2.2.2 ω hω a n q⟩

/-- **P:mix-c4** in sticky units at every size: x = (E Δ_{j+1}² - E Δ_j²)/2 for the sticky scores
and sticky offers. The sites need not lie within n: D1 is used at a larger size with the
horizon of n. -/
theorem square (h : PriceIdentitiesParam.{v}) {hor : ℕ → ℝ} (h0 : ∀ n, 0 ≤ hor n)
    {good : Set S} (hG : GoodSetP X.law X.N X.B hor good) (n : ℕ) (A : Finset ℤ)
    (hA : A.Nonempty) (f : ℤ → ℝ) (j : ℤ) (hs : ∀ i ∈ A, i ≤ 0) (hm : A.max' hA = 0)
    (hj : 0 < j) :
    let G := fun (i : ℤ) ω => X.score 0 (X.α * hor n) 0 i ω
    priceTotal X hor good n (experiment A hA (fun i => f i / X.d) j) =
      (1/2 : ℝ) * ((∫ ω, (offered A hA f (fun i => G i ω) - G (j+1) ω) ^ 2 ∂X.law) -
        ∫ ω, (offered A hA f (fun i => G i ω) - G j ω) ^ 2 ∂X.law) := by
  intro G
  have hα : 0 < (X.α : ℝ) := X.pos
  have hd : 0 < X.d := Real.sqrt_pos.2 hα
  let m : ℕ := (j - A.min' hA).toNat
  have mn := hs _ (A.min'_mem hA)
  have mm : (m:ℤ) = j - A.min' hA := Int.toNat_of_nonneg (by omega)
  have sub : A ⊆ Finset.Icc (-(m:ℤ)) 0 := fun i hi =>
    Finset.mem_Icc.2 ⟨by have := A.min'_le i hi; omega, hs i hi⟩
  have hn : j ≤ m := by omega
  have n1 : (1:ℝ) ≤ m := by exact_mod_cast (show (1:ℤ) ≤ m by omega)
  rw [size_free X (hor := hor) (hor' := fun _ => hor n) (m := m) rfl]
  have al : (experiment A hA (fun i => f i / X.d) j).allowed m 1 1 := by
    refine ⟨Or.inr ?_, fun k => ?_⟩
    · exact ⟨(A.orderIsoOfFin rfl).symm ⟨0, hm ▸ A.max'_mem hA⟩,
        congrArg Subtype.val ((A.orderIsoOfFin rfl).apply_symm_apply _)⟩
    · have hk := Finset.mem_Icc.1 (sub (A.orderIsoOfFin rfl k).2)
      have a : (experiment A hA (fun i => f i / X.d) j).site k = (A.orderIsoOfFin rfl k).1 := rfl
      have b : (experiment A hA (fun i => f i / X.d) j).j = j := rfl
      rw [a, b]
      set z := (A.orderIsoOfFin rfl k).1
      have l1 : (1:ℝ) ≤ (j:ℝ) - z := by exact_mod_cast (show (1:ℤ) ≤ j - z by omega)
      have l2 : (j:ℝ) - z ≤ 2 * m := by exact_mod_cast (show j - z ≤ 2 * (m:ℤ) by omega)
      have l3 : (m:ℝ) ^ (-1:ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos n1 (by norm_num)
      refine ⟨by omega, by linarith, ?_⟩
      rw [Real.rpow_one]; linarith
  have key := (h (fun _ => hor n) (fun _ => 1) 1 (stickySlack X.α fun _ => hor n)
    (stickySites X.α fun _ => hor n) (X.α : ℝ)⁻¹ (inv_pos.2 hα) (fun _ => h0 n) X.α X.pos S X.law
    X.N X.B good X.clocks (good_const X hG n)).2.2.2.1 m A hA (fun i => f i / X.d) j sub hm hj hn al
  have t : X.physical (X.α * hor n) = (hor n).toNNReal := by
    unfold Ages.Diagram.physical; rw [mul_div_cancel_left₀ _ hα.ne']
  have g (i : ℤ) (ω : S) : G i ω = X.d * Cell.lineScore (X.N ω) (Cell.marks (X.B ω)) i
      (Cell.initialWindow (hor n).toNNReal) .output 0 - X.drift * (X.α * hor n) := by
    simp only [G, score_zero, t, zero_div]
    rfl
  have q (i : ℤ) (ω : S) : (offered A hA f (fun i => G i ω) - G i ω) ^ 2 =
      X.α * (offered A hA (fun i => f i / X.d) (fun i => Cell.lineScore (X.N ω)
        (Cell.marks (X.B ω)) i (Cell.initialWindow (hor n).toNNReal) .output 0) -
        Cell.lineScore (X.N ω) (Cell.marks (X.B ω)) i
          (Cell.initialWindow (hor n).toNNReal) .output 0) ^ 2 := by
    simp only [g, offered_units hA f _ hd]
    have : X.d ^ 2 = X.α := Real.sq_sqrt hα.le
    rw [← this]; ring
  simp only [q, integral_const_mul]
  have e : priceTotal X (fun _ => hor n) good m (experiment A hA (fun i => f i / X.d) j) =
    X.α * _ := congrArg (fun x : ℝ => X.α * x) key
  rw [e]; ring

/-- Prices are nonnegative, so the price weight is. -/
lemma price_nonneg (h : PriceIdentitiesParam.{v}) {hor : ℕ → ℝ} (h0 : ∀ n, 0 ≤ hor n)
    {good : Set S} (hG : GoodSetP X.law X.N X.B hor good) (n : ℕ) (l : Ordered.Offers) :
    0 ≤ priceTotal X hor good n l := by
  have hα : 0 < (X.α : ℝ) := X.pos
  have r := ((h hor 0 0 (stickySlack X.α hor) (stickySites X.α hor) (X.α : ℝ)⁻¹ (inv_pos.2 hα) h0
    X.α X.pos S X.law X.N X.B good X.clocks hG).2.2.2.2.2 n l).1
  exact mul_nonneg hα.le (integral_nonneg fun o => integral_nonneg fun ω =>
    (r.capped_nonneg 1 o ω one_pos).trans (r.capped_le 1 o ω one_pos))

/-- The three estimates E:mix-39 give one bound for the difference of the two price weights. -/
lemma weight_diff {x x' y y' E L M : ℝ} (hx : 0 ≤ x) (hx' : 0 ≤ x') (hd : |x * y' - y * x'| ≤ E)
    (hy : y ≤ 1) (hy' : y' ≤ 1) (hl : 1 - y ≤ L) (hl' : 1 - y' ≤ L) (hM : x ≤ M) (hM' : x' ≤ M) :
    |x - x'| ≤ E + 2 * (M * L) := by
  have a : x * (1 - y') ≤ M * L := mul_le_mul hM hl' (by linarith) (hx.trans hM)
  have b : x' * (1 - y) ≤ M * L := mul_le_mul hM' hl (by linarith) (hx.trans hM)
  have a' : 0 ≤ x * (1 - y') := mul_nonneg hx (by linarith)
  have b' : 0 ≤ x' * (1 - y) := mul_nonneg hx' (by linarith)
  obtain ⟨c, d⟩ := abs_le.1 hd
  exact abs_le.2 ⟨by nlinarith, by nlinarith⟩

end TetrominoDeposition.Mix.Subtract
