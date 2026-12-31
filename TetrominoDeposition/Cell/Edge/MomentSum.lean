/-
Le Chen. The edge chord, module 12 (moments), part 2: generic sums of moments (Book, Chapter
14, "On expanding the p-th power of the sum all mixed terms tend to zero by independence and
convergence of lower moments"). Nothing here reads a film: every statement is over a
probability space and nonnegative random variables.

(1) The binomial step (`binom_step`): E(S + w)^p = Σ_k C(p,k) E S^{p−k} · E w^k when every
mixed moment factorizes; and its bound (`binom_bound`) when the lower moments of w are at
most δ.
(2) The lower-moment split (`low_split`, `low_moment`):
x^k ≤ λ^k + L^k 1{x ≥ λ} + x^p / L^{p−k}, and (`lower_small`) small lower moments from a
bounded p-th moment and a small tail.
(3) The induction over pieces (`pieces_bound`, `pieces_const`, `pieces_small`):
E(Σ_{i<m} w_i)^p ≤ m B + ε once the tails of the pieces are small, the quantitative form of
limsup E(Σ W_i/M)^p ≤ m · (single-piece bound).
-/
module

public import TetrominoDeposition.Cell.Edge.MomentTools

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter Topology

namespace TetrominoDeposition.Cell.Edge

universe u

/-! ### Pointwise inequalities -/

lemma pow_le_one_add_pow {x : ℝ} (hx : 0 ≤ x) {q p : ℕ} (hqp : q ≤ p) :
    x ^ q ≤ 1 + x ^ p := by
  rcases le_total x 1 with h | h
  · have := pow_le_one₀ (n := q) hx h; linarith [pow_nonneg hx p]
  · have := pow_le_pow_right₀ h hqp; linarith

lemma add_pow_le_two {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (p : ℕ) :
    (x + y) ^ p ≤ 2 ^ p * (x ^ p + y ^ p) := by
  have := abs_add_pow_le x y p
  rwa [abs_of_nonneg (add_nonneg hx hy), abs_of_nonneg hx, abs_of_nonneg hy] at this

lemma mul_pow_le_add {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (q k : ℕ) :
    x ^ q * y ^ k ≤ 2 ^ (q + k) * (x ^ (q + k) + y ^ (q + k)) := by
  have h1 : x ^ q * y ^ k ≤ (x + y) ^ q * (x + y) ^ k := by
    gcongr <;> linarith
  rw [← pow_add] at h1
  exact h1.trans (add_pow_le_two hx hy _)

/-- (2) The lower-moment split. -/
lemma low_split {x lam L : ℝ} (hx : 0 ≤ x) (hlam : 0 < lam) (hL : lam ≤ L) {k p : ℕ}
    (hkp : k ≤ p) :
    x ^ k ≤ lam ^ k + L ^ k * {y : ℝ | lam ≤ y}.indicator 1 x + x ^ p / L ^ (p - k) := by
  have hL0 : 0 < L := hlam.trans_le hL
  have hq : 0 ≤ x ^ p / L ^ (p - k) := by positivity
  by_cases h1 : lam ≤ x
  · rw [Set.indicator_of_mem (show x ∈ {y : ℝ | lam ≤ y} from h1), Pi.one_apply, mul_one]
    rcases le_total x L with h2 | h2
    · have := pow_le_pow_left₀ hx h2 k
      linarith [pow_nonneg hlam.le k]
    · have e : x ^ p = x ^ k * x ^ (p - k) := by rw [← pow_add, Nat.add_sub_cancel' hkp]
      have h3 : x ^ k ≤ x ^ p / L ^ (p - k) := by
        rw [le_div_iff₀ (by positivity), e]
        gcongr
      linarith [pow_nonneg hlam.le k, pow_nonneg hL0.le k]
  · rw [Set.indicator_of_notMem (show x ∉ {y : ℝ | lam ≤ y} from h1), mul_zero, add_zero]
    have := pow_le_pow_left₀ hx (le_of_lt (not_le.mp h1)) k
    linarith

/-! ### Integrability -/

section Integrable

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

lemma int_pow_le [IsFiniteMeasure μ] {f : Ω → ℝ} (hf0 : ∀ ω, 0 ≤ f ω) (hf : Measurable f)
    {p : ℕ} (hfp : Integrable (fun ω => f ω ^ p) μ) {q : ℕ} (hqp : q ≤ p) :
    Integrable (fun ω => f ω ^ q) μ :=
  ((integrable_const (1:ℝ)).add hfp).mono' (hf.pow_const q).aestronglyMeasurable
    (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (pow_nonneg (hf0 ω) q)]
      exact pow_le_one_add_pow (hf0 ω) hqp)

lemma int_pow_mul {f g : Ω → ℝ} (hf0 : ∀ ω, 0 ≤ f ω) (hg0 : ∀ ω, 0 ≤ g ω)
    (hf : Measurable f) (hg : Measurable g) {p : ℕ}
    (hfp : Integrable (fun ω => f ω ^ p) μ) (hgp : Integrable (fun ω => g ω ^ p) μ)
    {q k : ℕ} (hqk : q + k = p) : Integrable (fun ω => f ω ^ q * g ω ^ k) μ :=
  ((hfp.add hgp).const_mul (2 ^ p)).mono'
    ((hf.pow_const q).mul (hg.pow_const k)).aestronglyMeasurable
    (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (hf0 ω) q) (pow_nonneg (hg0 ω) k))]
      have := mul_pow_le_add (hf0 ω) (hg0 ω) q k
      rw [hqk] at this
      exact this)

lemma int_add_pow {f g : Ω → ℝ} (hf0 : ∀ ω, 0 ≤ f ω) (hg0 : ∀ ω, 0 ≤ g ω)
    (hf : Measurable f) (hg : Measurable g) {p : ℕ}
    (hfp : Integrable (fun ω => f ω ^ p) μ) (hgp : Integrable (fun ω => g ω ^ p) μ) :
    Integrable (fun ω => (f ω + g ω) ^ p) μ :=
  ((hfp.add hgp).const_mul (2 ^ p)).mono' ((hf.add hg).pow_const p).aestronglyMeasurable
    (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (pow_nonneg (add_nonneg (hf0 ω) (hg0 ω)) p)]
      exact add_pow_le_two (hf0 ω) (hg0 ω) p)

end Integrable

/-! ### (1) The binomial step -/

section Binomial

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
/-- (1) E(S + w)^p = Σ_k C(p,k) E S^{p−k} · E w^k when every mixed moment factorizes. -/
theorem binom_step {S w : Ω → ℝ} (hS0 : ∀ ω, 0 ≤ S ω) (hw0 : ∀ ω, 0 ≤ w ω)
    (hS : Measurable S) (hw : Measurable w) {p : ℕ}
    (hSp : Integrable (fun ω => S ω ^ p) μ) (hwp : Integrable (fun ω => w ω ^ p) μ)
    (hfac : ∀ k ≤ p, ∫ ω, S ω ^ (p - k) * w ω ^ k ∂μ =
      (∫ ω, S ω ^ (p - k) ∂μ) * ∫ ω, w ω ^ k ∂μ) :
    ∫ ω, (S ω + w ω) ^ p ∂μ =
      ∑ k ∈ range (p + 1), (p.choose k : ℝ) * ((∫ ω, S ω ^ (p - k) ∂μ) * ∫ ω, w ω ^ k ∂μ) := by
  have hpt : (fun ω => (S ω + w ω) ^ p) =
      fun ω => ∑ k ∈ range (p + 1), (p.choose k : ℝ) * (S ω ^ (p - k) * w ω ^ k) := by
    funext ω
    rw [add_comm, add_pow]
    exact sum_congr rfl fun k _ => by ring
  have hi : ∀ k ∈ range (p + 1), Integrable
      (fun ω => (p.choose k : ℝ) * (S ω ^ (p - k) * w ω ^ k)) μ := fun k hk => by
    have hk' : k ≤ p := Nat.lt_succ_iff.mp (mem_range.mp hk)
    exact (int_pow_mul hS0 hw0 hS hw hSp hwp (Nat.sub_add_cancel hk')).const_mul _
  rw [hpt, integral_finsetSum _ hi]
  refine sum_congr rfl fun k hk => ?_
  rw [integral_const_mul, hfac k (Nat.lt_succ_iff.mp (mem_range.mp hk))]

/-- (1) The binomial step as a bound: with E w^p ≤ B and E w^k ≤ δ for 1 ≤ k < p,
E(S + w)^p ≤ E S^p + B + 2^p δ (1 + E S^p). -/
theorem binom_bound {S w : Ω → ℝ} (hS0 : ∀ ω, 0 ≤ S ω) (hw0 : ∀ ω, 0 ≤ w ω)
    (hS : Measurable S) (hw : Measurable w) {p : ℕ} (hp : 1 ≤ p)
    (hSp : Integrable (fun ω => S ω ^ p) μ) (hwp : Integrable (fun ω => w ω ^ p) μ)
    (hfac : ∀ k ≤ p, ∫ ω, S ω ^ (p - k) * w ω ^ k ∂μ =
      (∫ ω, S ω ^ (p - k) ∂μ) * ∫ ω, w ω ^ k ∂μ)
    {B δ : ℝ} (hδ : 0 ≤ δ) (hB : ∫ ω, w ω ^ p ∂μ ≤ B)
    (hlow : ∀ k, 1 ≤ k → k < p → ∫ ω, w ω ^ k ∂μ ≤ δ) :
    ∫ ω, (S ω + w ω) ^ p ∂μ ≤
      ∫ ω, S ω ^ p ∂μ + B + 2 ^ p * δ * (1 + ∫ ω, S ω ^ p ∂μ) := by
  rw [binom_step hS0 hw0 hS hw hSp hwp hfac]
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by omega⟩
  rw [sum_range_succ, sum_range_succ']
  have hSn : 0 ≤ ∫ ω, S ω ^ (n + 1) ∂μ := integral_nonneg fun ω => pow_nonneg (hS0 ω) _
  have hmid : ∀ k ∈ range n, ((n + 1).choose (k + 1) : ℝ) *
      ((∫ ω, S ω ^ (n + 1 - (k + 1)) ∂μ) * ∫ ω, w ω ^ (k + 1) ∂μ) ≤
      ((n + 1).choose (k + 1) : ℝ) * ((1 + ∫ ω, S ω ^ (n + 1) ∂μ) * δ) := fun k hk => by
    have hk : k < n := mem_range.mp hk
    have h1 : ∫ ω, S ω ^ (n + 1 - (k + 1)) ∂μ ≤ 1 + ∫ ω, S ω ^ (n + 1) ∂μ := by
      have hI := int_pow_le hS0 hS hSp (q := n + 1 - (k + 1)) (by omega)
      have hI2 : Integrable (fun ω => 1 + S ω ^ (n + 1)) μ := (integrable_const _).add hSp
      have h := integral_mono hI hI2
        (fun ω => pow_le_one_add_pow (hS0 ω) (show n + 1 - (k + 1) ≤ n + 1 by omega))
      rw [integral_add (integrable_const _) hSp] at h
      simpa using h
    have h2 : ∫ ω, w ω ^ (k + 1) ∂μ ≤ δ := hlow (k + 1) (by omega) (by omega)
    have h3 : 0 ≤ ∫ ω, w ω ^ (k + 1) ∂μ := integral_nonneg fun ω => pow_nonneg (hw0 ω) _
    have h4 : 0 ≤ ∫ ω, S ω ^ (n + 1 - (k + 1)) ∂μ :=
      integral_nonneg fun ω => pow_nonneg (hS0 ω) _
    gcongr
  have hsum := sum_le_sum hmid
  rw [← sum_mul] at hsum
  have hch : (∑ k ∈ range n, ((n + 1).choose (k + 1) : ℝ)) ≤ 2 ^ (n + 1) := by
    have h := Nat.sum_range_choose (n + 1)
    rw [sum_range_succ, sum_range_succ'] at h
    have h' : (∑ k ∈ range n, (n + 1).choose (k + 1)) ≤ 2 ^ (n + 1) := by
      rw [← h]; exact le_add_right (le_add_right le_rfl)
    exact_mod_cast h'
  have hfin : (∑ k ∈ range n, ((n + 1).choose (k + 1) : ℝ)) *
      ((1 + ∫ ω, S ω ^ (n + 1) ∂μ) * δ) ≤ 2 ^ (n + 1) * ((1 + ∫ ω, S ω ^ (n + 1) ∂μ) * δ) :=
    mul_le_mul_of_nonneg_right hch (by positivity)
  have e0 : ((n + 1).choose 0 : ℝ) * ((∫ ω, S ω ^ (n + 1 - 0) ∂μ) * ∫ ω, w ω ^ 0 ∂μ) =
      ∫ ω, S ω ^ (n + 1) ∂μ := by simp
  have e1 : ((n + 1).choose (n + 1) : ℝ) *
      ((∫ ω, S ω ^ (n + 1 - (n + 1)) ∂μ) * ∫ ω, w ω ^ (n + 1) ∂μ) =
      ∫ ω, w ω ^ (n + 1) ∂μ := by simp
  rw [e0, e1]
  nlinarith

end Binomial

/-! ### (2) Lower moments -/

section Lower

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- (2) E w^k ≤ λ^k + L^k P(w ≥ λ) + E w^p / L^{p−k}. -/
lemma low_moment {w : Ω → ℝ} (hw0 : ∀ ω, 0 ≤ w ω) (hw : Measurable w) {p : ℕ}
    (hwp : Integrable (fun ω => w ω ^ p) μ) {lam L : ℝ} (hlam : 0 < lam) (hL : lam ≤ L)
    {k : ℕ} (hkp : k ≤ p) :
    ∫ ω, w ω ^ k ∂μ ≤
      lam ^ k + L ^ k * μ.real {ω | lam ≤ w ω} + (∫ ω, w ω ^ p ∂μ) / L ^ (p - k) := by
  have hA : MeasurableSet {ω | lam ≤ w ω} := measurableSet_le measurable_const hw
  have hind : Integrable ({ω | lam ≤ w ω}.indicator (1 : Ω → ℝ)) μ :=
    (integrable_const (1:ℝ)).indicator hA
  have hg1 : Integrable (fun ω => lam ^ k + L ^ k * {ω | lam ≤ w ω}.indicator 1 ω) μ :=
    (integrable_const _).add (hind.const_mul _)
  have hg2 : Integrable (fun ω => w ω ^ p / L ^ (p - k)) μ := hwp.div_const _
  have hg : Integrable (fun ω => lam ^ k + L ^ k * {ω | lam ≤ w ω}.indicator 1 ω +
      w ω ^ p / L ^ (p - k)) μ := hg1.add hg2
  have hpt : ∀ ω, w ω ^ k ≤ lam ^ k + L ^ k * {ω | lam ≤ w ω}.indicator 1 ω +
      w ω ^ p / L ^ (p - k) := fun ω => by
    have h := low_split (hw0 ω) hlam hL (k := k) hkp
    have e : {y : ℝ | lam ≤ y}.indicator (1 : ℝ → ℝ) (w ω) =
        {ω | lam ≤ w ω}.indicator (1 : Ω → ℝ) ω := by
      by_cases hc : lam ≤ w ω
      · rw [Set.indicator_of_mem (show w ω ∈ {y : ℝ | lam ≤ y} from hc),
          Set.indicator_of_mem (show ω ∈ {ω | lam ≤ w ω} from hc)]; rfl
      · rw [Set.indicator_of_notMem (show w ω ∉ {y : ℝ | lam ≤ y} from hc),
          Set.indicator_of_notMem (show ω ∉ {ω | lam ≤ w ω} from hc)]
    rwa [e] at h
  refine (integral_mono (int_pow_le hw0 hw hwp hkp) hg hpt).trans (le_of_eq ?_)
  rw [integral_add hg1 hg2, integral_add (integrable_const _) (hind.const_mul _),
    integral_const_mul, integral_indicator_one hA, integral_div]
  simp

/-- (2) Small lower moments: a bounded p-th moment and a small tail at λ give E w^k ≤ δ for
1 ≤ k < p. The constants λ, η depend on p, B, δ only. -/
theorem lower_small (p : ℕ) {B δ : ℝ} (hB0 : 0 ≤ B) (hδ : 0 < δ) :
    ∃ lam η : ℝ, 0 < lam ∧ 0 < η ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (w : Ω → ℝ), (∀ ω, 0 ≤ w ω) → Measurable w → Integrable (fun ω => w ω ^ p) μ →
        ∫ ω, w ω ^ p ∂μ ≤ B → μ.real {ω | lam ≤ w ω} ≤ η →
        ∀ k, 1 ≤ k → k < p → ∫ ω, w ω ^ k ∂μ ≤ δ := by
  obtain ⟨L, hLd⟩ : ∃ L : ℝ, L = 1 + 3 * B / δ := ⟨_, rfl⟩
  have hL1 : 1 ≤ L := by rw [hLd]; have : 0 ≤ 3 * B / δ := by positivity
                         linarith
  have hL0 : 0 < L := by linarith
  refine ⟨min 1 (δ / 3), δ / (3 * L ^ p), lt_min one_pos (by positivity), by positivity, ?_⟩
  intro Ω _ μ _ w hw0 hw hwp hB htail k hk1 hkp
  have hlam : 0 < min 1 (δ / 3) := lt_min one_pos (by positivity)
  have hlamL : min 1 (δ / 3) ≤ L := (min_le_left _ _).trans hL1
  have h := low_moment (μ := μ) hw0 hw hwp hlam hlamL hkp.le
  have t1 : min 1 (δ / 3) ^ k ≤ δ / 3 :=
    (pow_le_of_le_one hlam.le (min_le_left _ _) (by omega)).trans (min_le_right _ _)
  have t2 : L ^ k * μ.real {ω | min 1 (δ / 3) ≤ w ω} ≤ δ / 3 := by
    have hLk : L ^ k ≤ L ^ p := pow_le_pow_right₀ hL1 hkp.le
    have e : L ^ p * (δ / (3 * L ^ p)) = δ / 3 := by field_simp
    calc L ^ k * μ.real {ω | min 1 (δ / 3) ≤ w ω} ≤ L ^ p * (δ / (3 * L ^ p)) :=
          mul_le_mul hLk htail measureReal_nonneg (by positivity)
      _ = δ / 3 := e
  have t3 : (∫ ω, w ω ^ p ∂μ) / L ^ (p - k) ≤ δ / 3 := by
    have hLp : L ≤ L ^ (p - k) := le_self_pow₀ hL1 (by omega)
    have hBL : B / L ≤ δ / 3 := by
      rw [div_le_iff₀ hL0, hLd]
      have e : δ / 3 * (1 + 3 * B / δ) = δ / 3 + B := by field_simp
      rw [e]; linarith
    calc (∫ ω, w ω ^ p ∂μ) / L ^ (p - k) ≤ B / L ^ (p - k) := by gcongr
      _ ≤ B / L := by gcongr
      _ ≤ δ / 3 := hBL
  linarith

end Lower

/-! ### (3) The induction over pieces -/

section Pieces

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- (3) E(Σ_{i<m} w_i)^p ≤ (1 + 2^p δ)^m · m (B + 2^p δ), when each piece has E w_i^p ≤ B and
lower moments at most δ, and each piece factorizes against the sum of the earlier ones. -/
theorem pieces_bound {w : ℕ → Ω → ℝ} {m p : ℕ} (hp : 1 ≤ p) {B δ : ℝ} (hB0 : 0 ≤ B)
    (hδ : 0 ≤ δ) (h0 : ∀ i < m, ∀ ω, 0 ≤ w i ω) (hmeas : ∀ i < m, Measurable (w i))
    (hint : ∀ i < m, Integrable (fun ω => w i ω ^ p) μ)
    (hB : ∀ i < m, ∫ ω, w i ω ^ p ∂μ ≤ B)
    (hlow : ∀ i < m, ∀ k, 1 ≤ k → k < p → ∫ ω, w i ω ^ k ∂μ ≤ δ)
    (hfac : ∀ j < m, ∀ k ≤ p, ∫ ω, (∑ i ∈ range j, w i ω) ^ (p - k) * w j ω ^ k ∂μ =
      (∫ ω, (∑ i ∈ range j, w i ω) ^ (p - k) ∂μ) * ∫ ω, w j ω ^ k ∂μ) :
    Integrable (fun ω => (∑ i ∈ range m, w i ω) ^ p) μ ∧
      ∫ ω, (∑ i ∈ range m, w i ω) ^ p ∂μ ≤ (1 + 2 ^ p * δ) ^ m * (m * (B + 2 ^ p * δ)) := by
  suffices H : ∀ j ≤ m, Integrable (fun ω => (∑ i ∈ range j, w i ω) ^ p) μ ∧
      ∫ ω, (∑ i ∈ range j, w i ω) ^ p ∂μ ≤ (1 + 2 ^ p * δ) ^ j * (j * (B + 2 ^ p * δ)) from
    H m le_rfl
  intro j
  induction j with
  | zero =>
    intro _
    have e : (fun ω => (∑ i ∈ range 0, w i ω) ^ p) = fun _ => (0:ℝ) := by
      funext ω; simp [zero_pow (show p ≠ 0 by omega)]
    rw [e]
    simp
  | succ j ih =>
    intro hj
    obtain ⟨hI, ha⟩ := ih (by omega)
    have hjm : j < m := by omega
    have hS0 : ∀ ω, 0 ≤ ∑ i ∈ range j, w i ω := fun ω =>
      sum_nonneg fun i hi => h0 i (by have := mem_range.mp hi; omega) ω
    have hSm : Measurable fun ω => ∑ i ∈ range j, w i ω :=
      Finset.measurable_fun_sum _ fun i hi => hmeas i (by have := mem_range.mp hi; omega)
    have e : (fun ω => (∑ i ∈ range (j + 1), w i ω) ^ p) =
        fun ω => ((∑ i ∈ range j, w i ω) + w j ω) ^ p := by
      funext ω; rw [sum_range_succ]
    rw [e]
    refine ⟨int_add_pow hS0 (h0 j hjm) hSm (hmeas j hjm) hI (hint j hjm), ?_⟩
    have hb := binom_bound hS0 (h0 j hjm) hSm (hmeas j hjm) hp hI (hint j hjm) (hfac j hjm)
      hδ (hB j hjm) (hlow j hjm)
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 2 ^ p * δ := ⟨_, rfl⟩
    have hc0 : 0 ≤ c := by rw [hc]; positivity
    rw [← hc] at hb ha ⊢
    have h1 : (1 + c) * ∫ ω, (∑ i ∈ range j, w i ω) ^ p ∂μ ≤
        (1 + c) * ((1 + c) ^ j * (j * (B + c))) := mul_le_mul_of_nonneg_left ha (by linarith)
    have h2 : B + c ≤ (1 + c) ^ (j + 1) * (B + c) :=
      le_mul_of_one_le_left (by linarith) (one_le_pow₀ (by linarith))
    have e2 : (1 + c) ^ (j + 1) * (((j + 1 : ℕ) : ℝ) * (B + c)) =
        (1 + c) * ((1 + c) ^ j * (j * (B + c))) + (1 + c) ^ (j + 1) * (B + c) := by
      push_cast; ring
    rw [e2]
    nlinarith

/-- (3) The constant: for each m, p, B and ε > 0 some δ > 0 makes
(1 + 2^p δ)^m · m (B + 2^p δ) ≤ m B + ε. -/
lemma pieces_const (m p : ℕ) (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ (1 + 2 ^ p * δ) ^ m * (m * (B + 2 ^ p * δ)) ≤ m * B + ε := by
  have hc : Continuous fun δ : ℝ => (1 + 2 ^ p * δ) ^ m * (m * (B + 2 ^ p * δ)) := by
    fun_prop
  have h0 : (fun δ : ℝ => (1 + 2 ^ p * δ) ^ m * (m * (B + 2 ^ p * δ))) 0 < m * B + ε := by
    simp only [mul_zero, add_zero, one_pow, one_mul]; linarith
  have hev := (hc.tendsto 0).eventually (gt_mem_nhds h0)
  obtain ⟨δ, h1, h2⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and
      (eventually_mem_nhdsWithin (s := Set.Ioi (0:ℝ)) (a := 0))).exists
  exact ⟨δ, h2, h1.le⟩

end Pieces

/-- (3) The quantitative limsup over pieces: for each m, p, B and ε > 0 there are λ, η > 0
(depending on m, p, B, ε only) such that pieces with E w_i^p ≤ B and P(w_i ≥ λ) ≤ η, each
factorizing against the sum of the earlier ones, have E(Σ_{i<m} w_i)^p ≤ m B + ε. -/
theorem pieces_small (m p : ℕ) (hp : 1 ≤ p) {B : ℝ} (hB0 : 0 ≤ B) {ε : ℝ} (hε : 0 < ε) :
    ∃ lam η : ℝ, 0 < lam ∧ 0 < η ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (w : ℕ → Ω → ℝ), (∀ i < m, ∀ ω, 0 ≤ w i ω) → (∀ i < m, Measurable (w i)) →
        (∀ i < m, Integrable (fun ω => w i ω ^ p) μ) →
        (∀ i < m, ∫ ω, w i ω ^ p ∂μ ≤ B) →
        (∀ i < m, μ.real {ω | lam ≤ w i ω} ≤ η) →
        (∀ j < m, ∀ k ≤ p, ∫ ω, (∑ i ∈ range j, w i ω) ^ (p - k) * w j ω ^ k ∂μ =
          (∫ ω, (∑ i ∈ range j, w i ω) ^ (p - k) ∂μ) * ∫ ω, w j ω ^ k ∂μ) →
        ∫ ω, (∑ i ∈ range m, w i ω) ^ p ∂μ ≤ m * B + ε := by
  obtain ⟨δ, hδ, hδc⟩ := pieces_const m p B hε
  obtain ⟨lam, η, hlam, hη, hlow⟩ := lower_small.{u} p hB0 hδ
  refine ⟨lam, η, hlam, hη, ?_⟩
  intro Ω _ μ _ w h0 hmeas hint hB htail hfac
  have hl : ∀ i < m, ∀ k, 1 ≤ k → k < p → ∫ ω, w i ω ^ k ∂μ ≤ δ := fun i hi =>
    hlow μ (w i) (h0 i hi) (hmeas i hi) (hint i hi) (hB i hi) (htail i hi)
  exact (pieces_bound hp hB0 hδ.le h0 hmeas hint hB hl hfac).2.trans hδc

end TetrominoDeposition.Cell.Edge
