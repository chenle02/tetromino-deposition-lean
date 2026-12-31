/-
Le Chen. The sum over the cells: for two fixed profiles U and V the tests for the two kernels
differ by at most 8 C Δ² times the sum over the cells of the probability that both tests
nearly reach their extreme values in the cell, up to a small error. Book, Chapter 18.
-/
module

public import TetrominoDeposition.Goe.Jump.Telescope

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal NNReal

namespace TetrominoDeposition.Goe.Jump

variable {κ₁ κ₂ κ' : Measure Ker} {β : Measure Path} [IsProbabilityMeasure κ₁]
  [IsProbabilityMeasure κ₂] [IsProbabilityMeasure κ'] [IsProbabilityMeasure β]
  {w z₀ : ℚ} {M ρ l m₀ ε Δ η : ℝ} {n : ℕ} {ψ : ℝ → ℝ} {m : ℕ} {φ : (Fin m → ℝ) → ℝ} {C : ℝ}

lemma integral_four {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g f' g' : X → ℝ}
    (h1 : Integrable f μ) (h2 : Integrable g μ) (h3 : Integrable f' μ) (h4 : Integrable g' μ) :
    ∫ x, f x ∂μ - ∫ x, g x ∂μ - (∫ x, f' x ∂μ - ∫ x, g' x ∂μ) =
      ∫ x, (f x - g x - (f' x - g' x)) ∂μ := by
  have a : Integrable (fun x => f x - g x) μ := h1.sub h2
  have b : Integrable (fun x => f' x - g' x) μ := h3.sub h4
  rw [integral_sub a b, integral_sub h1 h2, integral_sub h3 h4]

/-- **The comparison for fixed profiles.** The cells not in I do not meet the inner sites. -/
theorem compare (T : Tests ψ φ C) (fr : Frame w z₀ M ρ l m₀ n) (kit : Kit κ₁ κ₂ κ' β w ρ l m₀ ε)
    (cm : Calm κ₁ κ' β w M Δ η) (hε : 0 ≤ ε) (hη : 0 ≤ η) (hΔ : 0 ≤ Δ) {U : Path}
    {V : Fin m → Path} (bU : BddAbove (U '' inner M)) (bV : ∀ i, BddAbove (V i '' outer M))
    (I : Finset (Fin n)) (x : Fin n → ℚ) (y : Fin n → Fin m → ℚ)
    (st : ∀ k ∈ I, Sites w M Δ U V (z₀ + (k : ℕ) * w) (x k) (y k))
    (un : ∀ k ∉ I, ∀ q ∈ inner M,
      q ∉ Icc (z₀ + (k : ℕ) * w - 4 * w) (z₀ + (k : ℕ) * w + 6 * w)) :
    |pairMean ψ φ κ₁ β M U V - pairMean ψ φ κ₂ β M U V| ≤
      8 * C * Δ ^ 2 * ∑ k ∈ I, ∑ i, β.real (both (inner M) (outer M) U (V i) Δ (x k) (y k i)) +
        n * (24 * C * η + 36 * C * ε) := by
  have C0 := T.pos
  have w0 := fr.w0
  have w0' : (0 : ℝ) < w := by exact_mod_cast w0
  have M0 : 0 < M := by linarith [fr.wM]
  have o1 : (0 : ℚ) ∈ inner M := by constructor <;> push_cast <;> linarith
  have o2 : (0 : ℚ) ∈ outer M := by constructor <;> push_cast <;> linarith
  let z : ℕ → ℚ := fun k => z₀ + k * w
  have zs (k : ℕ) : z (k + 1) = z k + w := by simp only [z]; push_cast; ring
  have z1 (k : ℕ) : z₀ ≤ z k := le_add_of_nonneg_right (by positivity)
  have z2 (k : ℕ) (hk : k ≤ n) : (z k : ℝ) ≤ 2 * M + 2 * w := by
    have h1 : (k : ℝ) * w ≤ n * w := by
      have : (k : ℝ) ≤ n := by exact_mod_cast hk
      gcongr
    have h2 := fr.high'
    simp only [z]
    push_cast
    linarith
  let μA := κ'.prod (κ₁.prod β)
  let μB := κ₁.prod (κ₂.prod β)
  let D := fun (X Y : Path) => duo ψ φ (inner M) (outer M) U V X Y
  -- the profiles
  let XA := fun (k : ℕ) (p : Ker × Ker × Path) =>
    fill (z k) (z k + 2 * w) p.2.2 p.2.2 (back p.1 (out p.2.1 p.2.2))
  let XB := fun (k : ℕ) (p : Ker × Ker × Path) => fill (z k) (z k + 2 * w) p.2.2 p.2.2 p.2.2
  let YA := fun (k : ℕ) (p : Ker × Ker × Path) =>
    fill (z k - 3 * w) (z k + 5 * w) (out p.2.1 p.2.2) p.2.2 (out p.2.1 p.2.2)
  let YB := fun (k : ℕ) (p : Ker × Ker × Path) =>
    fill (z k - 3 * w) (z k + 5 * w) (out p.1 p.2.2) p.2.2 (out p.2.1 p.2.2)
  have mXA (k) : Measurable (XA k) := by fun_prop
  have mXB (k) : Measurable (XB k) := by fun_prop
  have mYA (k) : Measurable (YA k) := by fun_prop
  have mYB (k) : Measurable (YB k) := by fun_prop
  have mY : Measurable fun p : Ker × Ker × Path => out p.2.1 p.2.2 := by fun_prop
  have mG : Measurable fun p : Ker × Ker × Path => p.2.2 := by fun_prop
  let a := fun k : ℕ => ∫ p, D (XA k p) (out p.2.1 p.2.2) ∂μA
  let b := fun k : ℕ => ∫ p, D (XA (k + 1) p) (YA k p) ∂μA
  let b' := fun k : ℕ => ∫ p, D (XA k p) (YA k p) ∂μA
  let c := fun k : ℕ => ∫ p, D (XB (k + 1) p) (YB k p) ∂μB
  let c' := fun k : ℕ => ∫ p, D (XB k p) (YB k p) ∂μB
  let d := fun k : ℕ => ∫ p, D p.2.2 (YB k p) ∂μB
  have sw (k : ℕ) (hk : k < n) : |b k - c k| ≤ 18 * C * ε := by
    have := swap T kit hε fr (z1 k) (z2 k hk.le) (Or.inr (zs k)) U V
    exact this
  have sw' (k : ℕ) (hk : k < n) : |b' k - c' k| ≤ 18 * C * ε :=
    swap T kit hε fr (z1 k) (z2 k hk.le) (Or.inl rfl) U V
  let r : Fin n → ℝ := fun k => if k ∈ I then 4 * C * Δ ^ 2 *
    ∑ i, β.real (both (inner M) (outer M) U (V i) Δ (x k) (y k i)) else 0
  have eA (k : ℕ) : a (k + 1) - a k - (b k - b' k) =
      ∫ p, crossed ψ φ (inner M) (outer M) U V (XA (k + 1) p) (XA k p) (out p.2.1 p.2.2) (YA k p)
        ∂μA := by
    simp only [a, b, b', crossed, D]
    have i1 := duo_int T μA (inner M) (outer M) U V (mXA (k + 1)) mY
    have i2 := duo_int T μA (inner M) (outer M) U V (mXA k) mY
    have i3 := duo_int T μA (inner M) (outer M) U V (mXA (k + 1)) (mYA k)
    have i4 := duo_int T μA (inner M) (outer M) U V (mXA k) (mYA k)
    exact integral_four i1 i2 i3 i4
  have eB (k : ℕ) : c k - d k - (c' (k + 1) - d (k + 1)) =
      ∫ p, crossed ψ φ (inner M) (outer M) U V (XB (k + 1) p) p.2.2 (YB k p) (YB (k + 1) p)
        ∂μB := by
    simp only [c, c', d, crossed, D]
    have i1 := duo_int T μB (inner M) (outer M) U V (mXB (k + 1)) (mYB k)
    have i2 := duo_int T μB (inner M) (outer M) U V mG (mYB k)
    have i3 := duo_int T μB (inner M) (outer M) U V (mXB (k + 1)) (mYB (k + 1))
    have i4 := duo_int T μB (inner M) (outer M) U V mG (mYB (k + 1))
    exact integral_four i1 i2 i3 i4
  have e0 : 0 ≤ 12 * C * η := by positivity
  have bA (k : Fin n) : |a (k + 1) - a k - (b k - b' k)| ≤ r k + 12 * C * η := by
    rw [eA]
    by_cases hk : k ∈ I
    · have h := cell_A T fr kit cm hη hΔ (z1 k)
        (by have := z2 (k + 1) k.2; rw [zs] at this; push_cast at this; exact this) bU bV (st k hk)
      simp only [r, if_pos hk, XA, zs]
      exact h
    · have h0 : ∀ p : Ker × Ker × Path, crossed ψ φ (inner M) (outer M) U V
          (XA (k + 1) p) (XA k p) (out p.2.1 p.2.2)
          (YA k p) = 0 := fun p => crossed_unseen o1 U V _ _ fun q hq =>
        (fill_same (un k hk q hq) (by linarith) (by linarith) (by linarith) _ _).symm
      simp only [h0, r, if_neg hk, integral_zero, abs_zero, zero_add]
      exact e0
  have bB (k : Fin n) : |c k - d k - (c' (k + 1) - d (k + 1))| ≤ r k + 12 * C * η := by
    rw [eB]
    by_cases hk : k ∈ I
    · have h := cell_B T fr kit cm hη hΔ (z1 k)
        (by have := z2 (k + 1) k.2; rw [zs] at this; push_cast at this; exact this) bU bV (st k hk)
      simp only [r, if_pos hk, XB, YB, zs]
      exact h
    · have h0 : ∀ p : Ker × Ker × Path, crossed ψ φ (inner M) (outer M) U V
          (XB (k + 1) p) p.2.2 (YB k p)
          (YB (k + 1) p) = 0 := fun p => crossed_unseen o1 U V _ _ fun q hq => by
        simp only [YB, zs]
        exact fill_off (un k hk q hq) (by linarith) (by linarith) (by linarith) (by linarith)
          (by linarith) (by linarith) _ _ _
      simp only [h0, r, if_neg hk, integral_zero, abs_zero, zero_add]
      exact e0
  let t := fun k : ℕ => a k - (c' k - d k)
  have step (k : Fin n) : |t (k + 1) - t k| ≤ 2 * r k + (24 * C * η + 36 * C * ε) := by
    have e : t (k + 1) - t k = (a (k + 1) - a k - (b k - b' k)) + (b k - c k) - (b' k - c' k) +
        (c k - d k - (c' (k + 1) - d (k + 1))) := by simp only [t]; ring
    have h1 := abs_le.1 (bA k)
    have h2 := abs_le.1 (bB k)
    have h3 := abs_le.1 (sw k k.2)
    have h4 := abs_le.1 (sw' k k.2)
    rw [e, abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]
  have tel : |t n - t 0| ≤ ∑ k : Fin n, (2 * r k + (24 * C * η + 36 * C * ε)) := by
    rw [← Finset.sum_range_sub, ← Fin.sum_univ_eq_sum_range (fun k => t (k + 1) - t k)]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => step k)
  -- the two ends
  have zn : 2 * M ≤ (z n : ℝ) := by simp only [z]; push_cast; exact fr.high
  have z0 : z 0 = z₀ := by simp [z]
  have nA (q : ℚ) (hq : q ∈ outer M) : q ≤ z n := by exact_mod_cast hq.2.trans zn
  have zA (q : ℚ) (hq : q ∈ outer M) : z 0 + 2 * w ≤ q := by
    have h := fr.low'.trans_le hq.1
    rw [z0]
    exact_mod_cast h.le
  have a_n : a n = pairMean ψ φ κ₁ β M U V := by
    have h1 : a n = ∫ p, D p.2.2 (out p.2.1 p.2.2) ∂μA := integral_congr_ae (.of_forall fun p =>
      duo_congr o1 o2 U V (fun q hq => fill_left (nA q hq) _ _ _) fun _ _ => rfl)
    rw [h1, pairMean, ← (measurePreserving_snd (μ := κ') (ν := κ₁.prod β)).map_eq,
      integral_map measurable_snd.aemeasurable (duo_comp (U := fun _ => U) (V := fun _ => V)
        T.cψ T.cφ measurable_const (fun _ => measurable_const) measurable_snd
          (by fun_prop)).aestronglyMeasurable]
  have a_0 : a 0 = pairMean ψ φ κ₂ β M U V := by
    rw [← reverse_mean T kit U V]
    exact integral_congr_ae (.of_forall fun p => duo_congr o1 o2 U V
      (fun q hq => fill_right (by linarith [zA q hq]) (zA q hq) _ _ _) fun _ _ => rfl)
  have c_n : c' n = d n := integral_congr_ae (.of_forall fun p =>
    duo_congr o1 o2 U V (fun q hq => fill_left (nA q hq) _ _ _) fun _ _ => rfl)
  have c_0 : c' 0 = d 0 := integral_congr_ae (.of_forall fun p =>
    duo_congr o1 o2 U V (fun q hq => fill_right (by linarith [zA q hq]) (zA q hq) _ _ _)
      fun _ _ => rfl)
  have e : t n - t 0 = pairMean ψ φ κ₁ β M U V - pairMean ψ φ κ₂ β M U V := by
    simp only [t, a_n, a_0, c_n, c_0]; ring
  rw [e] at tel
  refine tel.trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [r, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end TetrominoDeposition.Goe.Jump
