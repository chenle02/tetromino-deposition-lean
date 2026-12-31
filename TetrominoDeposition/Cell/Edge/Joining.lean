/-
Le Chen. The edge chord, module 7: joining a prescribed site to the output, E:power-edge-pair.
Book, Chapter 14 (statement).

Main statement (physical units: reach is Poisson(αr), so the book's |x| ≤ r/120 reads
|x| ≤ αr/120; M = M_r = K(T) r^{1/16}; every threshold is uniform in the horizon T ≥ r):

  theorem edge_pair (hc : MarkedClocks α P N B) (hα : 0 < (α:ℝ))
      (hedge : ∀ u, velocity P N (marks ∘ B) u = velocity P N (marks ∘ B) 0 + α * |u|)
      {η : ℝ} (hη : 0 < η) :
      ∃ C r₀ : ℝ, 0 < C ∧ ∀ r : Time, r₀ ≤ r → ∀ T : ℝ, (r:ℝ) ≤ T → ∀ x : ℤ,
        |(x:ℝ)| ≤ α * r / 120 →
        1 - η ≤ P.real {ω | ∃ q : ℤ, passage (N ω) (marks (B ω)) 0 r x 0 = ↑q ∧
          (r:ℝ) * velocity P N (marks ∘ B) 0 -
            C * Mr P N B (velocity P N (marks ∘ B) 0) T r ≤ q}

"for 0 < η < 1 and all sufficiently large r, inf_{|x| ≤ r/120} P{Q_r(x,0) ≥ rv − C_η M_r} ≥ 1
− η." The proof follows: levels l_i = r 2^{−i}/(12J), n_i = J(i+1)², counts of the two choices
fixed at the start of each level, the conditional mean and variance of a level (`blk_var`),
Chebyshev (`blk_cheb`), and a final connection over the time left (here through
`ConnectionBound`).
-/
module

public import TetrominoDeposition.Cell.Edge.JoinFilm
public import TetrominoDeposition.Cell.Edge.JoinLevels
public import TetrominoDeposition.Cell.ConnectionBound

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

namespace TetrominoDeposition.Cell.Edge

open Graphical
open Chord

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}

/-- One of the two choices at a given length, read on films. -/
def ChoiceFacts (ρ : Measure Film) (v0 C M : ℝ) (sgn : Bool) (l : Time) (χ R : Film → ℤ) : Prop :=
  (∀ᵐ f ∂ρ, passage (frames f) f.val.2 0 l (χ (early l f)) 0 = ↑(R (early l f))) ∧
  Integrable (fun f => (χ (early l f) : ℝ)) ρ ∧ Integrable (fun f => (χ (early l f) : ℝ) ^ 2) ρ ∧
  Integrable (fun f => max ((l:ℝ) * v0 - R (early l f)) 0) ρ ∧
  (if sgn then (α:ℝ) * l / 2 ≤ ∫ f, (χ (early l f) : ℝ) ∂ρ ∧ ∫ f, (χ (early l f) : ℝ) ∂ρ ≤ α * l + C
    else ∫ f, (χ (early l f) : ℝ) ∂ρ ≤ -((α:ℝ) * l / 2) ∧
      -((α:ℝ) * l + C) ≤ ∫ f, (χ (early l f) : ℝ) ∂ρ) ∧
  ∫ f, (χ (early l f) : ℝ) ^ 2 ∂ρ ≤ C * (l:ℝ) ^ 2 ∧
  ∫ f, max ((l:ℝ) * v0 - R (early l f)) 0 ∂ρ ≤ C * M

/-- The two choices of module 6, moved to films and made total in the length. -/
theorem choice_family (hc : MarkedClocks α P N B) (hα : 0 < (α:ℝ))
    (hedge : ∀ u, velocity P N (marks ∘ B) u = velocity P N (marks ∘ B) 0 + α * |u|)
    {ρ : Measure Film} [IsProbabilityMeasure ρ] (hcρ : MarkedClocks α ρ frames flags)
    {g : Ω → Film} (hg : MeasurePreserving g P ρ)
    (htape : ∀ᵐ ω ∂P, tape (g ω) = (N ω, marks (B ω))) :
    ∃ C l₀ : ℝ, 0 < C ∧ 1 ≤ l₀ ∧ ∀ T : ℝ, ∃ χ R : Bool → Time → Film → ℤ,
      (∀ b l, Measurable (χ b l)) ∧ (∀ b l, Measurable (R b l)) ∧
      ∀ b (l : Time), l₀ ≤ (l:ℝ) → (l:ℝ) ≤ T → ChoiceFacts (α := α) ρ (velocity P N (marks ∘ B) 0) C
        (Mr P N B (velocity P N (marks ∘ B) 0) T l) b l (χ b l) (R b l) := by
  set v0 := velocity P N (marks ∘ B) 0 with hv0
  obtain ⟨C₁, l₁, hC₁, hR⟩ := two_choices hc hα hedge hcρ hg htape
  obtain ⟨C₂, l₂, hC₂, hL⟩ := two_choices_left hc hα hedge hcρ hg htape
  set C : ℝ := max C₁ C₂ with hCdef
  have hC : 0 < C := lt_max_of_lt_left hC₁
  set l₀ : ℝ := max (max l₁ l₂) 1 with hl₀def
  have hl₀1 : 1 ≤ l₀ := le_max_right _ _
  refine ⟨C, l₀, hC, hl₀1, fun T => ?_⟩
  have to_film : ∀ {Φ : Film → ℝ}, Measurable Φ →
      (Integrable (fun ω => Φ (g ω)) P ↔ Integrable Φ ρ) ∧ ∫ ω, Φ (g ω) ∂P = ∫ f, Φ f ∂ρ :=
    fun hΦ => ⟨hg.integrable_comp hΦ.aestronglyMeasurable, mp_integral hg hΦ⟩
  have hch' : ∀ (sgn : Bool) (l : Time), ∃ χ R : Film → ℤ, Measurable χ ∧ Measurable R ∧
      (l₀ ≤ l → (l:ℝ) ≤ T → ChoiceFacts (α := α) ρ v0 C (Mr P N B v0 T l) sgn l χ R) := by
    intro sgn l
    by_cases h : l₀ ≤ l ∧ (l:ℝ) ≤ T
    · have hl1 : l₁ ≤ l := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h.1
      have hl2 : l₂ ≤ l := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h.1
      cases sgn
      · obtain ⟨χ, R, hχ, hRm, hae, hrest⟩ := hL l hl2 T h.2
        dsimp only at hrest
        obtain ⟨hXi, hX2i, hSi, hlo, hup, hsq, hsh⟩ := hrest
        have mX : Measurable fun f => (χ (early l f) : ℝ) :=
          (measurable_of_countable (fun z : ℤ => (z : ℝ))).comp (hχ.comp (early_meas l))
        have mR : Measurable fun f => max ((l:ℝ) * v0 - R (early l f)) 0 :=
          (measurable_const.sub ((measurable_of_countable (fun z : ℤ => (z : ℝ))).comp
            (hRm.comp (early_meas l)))).max measurable_const
        obtain ⟨i1, e1⟩ := to_film mX
        obtain ⟨i2, e2⟩ := to_film (mX.pow_const 2)
        obtain ⟨i3, e3⟩ := to_film mR
        refine ⟨χ, R, hχ, hRm, fun _ _ => ⟨hae, i1.mp hXi, i2.mp hX2i, i3.mp hSi, ?_, ?_, ?_⟩⟩
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [← e1]
          exact ⟨hlo, le_trans (by gcongr; exact le_max_right _ _) hup⟩
        · rw [← e2]; exact hsq.trans (by gcongr; exact le_max_right _ _)
        · rw [← e3]
          exact hsh.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
            (Mr_pos (lt_of_lt_of_le one_pos (hl₀1.trans h.1))).le)
      · obtain ⟨χ, R, hχ, hRm, hae, hrest⟩ := hR l hl1 T h.2
        dsimp only at hrest
        obtain ⟨hXi, hX2i, hSi, hlo, hup, hsq, hsh⟩ := hrest
        have mX : Measurable fun f => (χ (early l f) : ℝ) :=
          (measurable_of_countable (fun z : ℤ => (z : ℝ))).comp (hχ.comp (early_meas l))
        have mR : Measurable fun f => max ((l:ℝ) * v0 - R (early l f)) 0 :=
          (measurable_const.sub ((measurable_of_countable (fun z : ℤ => (z : ℝ))).comp
            (hRm.comp (early_meas l)))).max measurable_const
        obtain ⟨i1, e1⟩ := to_film mX
        obtain ⟨i2, e2⟩ := to_film (mX.pow_const 2)
        obtain ⟨i3, e3⟩ := to_film mR
        refine ⟨χ, R, hχ, hRm, fun _ _ => ⟨hae, i1.mp hXi, i2.mp hX2i, i3.mp hSi, ?_, ?_, ?_⟩⟩
        · simp only [↓reduceIte]
          rw [← e1]
          exact ⟨hlo, le_trans hup (by gcongr; exact le_max_left _ _)⟩
        · rw [← e2]; exact hsq.trans (by gcongr; exact le_max_left _ _)
        · rw [← e3]
          exact hsh.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
            (Mr_pos (lt_of_lt_of_le one_pos (hl₀1.trans h.1))).le)
    · exact ⟨0, 0, measurable_const, measurable_const, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose χ R hχm hRm hfacts using hch'
  exact ⟨χ, R, hχm, hRm, fun b (l : Time) h1 h2 => hfacts b l h1 h2⟩

/-- The number of levels: the first I with r < 12 J l₀ 2^I. -/
lemma level_count {r a : ℝ} (ha : 0 < a) (hr : a ≤ r) :
    ∃ I' : ℕ, (∀ i < I' + 1, a * 2 ^ i ≤ r) ∧ r < a * 2 ^ (I' + 1) := by
  classical
  have hexI : ∃ i : ℕ, r < a * 2 ^ i := by
    obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt (r / a) one_lt_two
    exact ⟨i, by rwa [div_lt_iff₀ ha, mul_comm] at hi⟩
  have hmin : ∀ i < Nat.find hexI, a * 2 ^ i ≤ r := fun i hi => not_lt.mp (Nat.find_min hexI hi)
  have hpos : 0 < Nat.find hexI := by
    rcases Nat.eq_zero_or_pos (Nat.find hexI) with h | h
    · have := Nat.find_spec hexI; rw [h] at this; simp at this; linarith
    · exact h
  refine ⟨Nat.find hexI - 1, ?_, ?_⟩
  · rw [Nat.sub_add_cancel hpos]; exact hmin
  · rw [Nat.sub_add_cancel hpos]; exact Nat.find_spec hexI

lemma Mr_le_of (K r l : ℝ) (hK : 0 ≤ K) (hr : 0 ≤ r) {i : ℕ} (hl0 : 0 ≤ l)
    (hl : l ≤ r * (1 / 2) ^ i) :
    K * l ^ ae ≤ K * r ^ ae * ((1 / 2 : ℝ) ^ (1 / 16 : ℝ)) ^ i := by
  have hae : (0 : ℝ) ≤ ae := by norm_num [ae]
  have h1 : l ^ ae ≤ (r * (1 / 2) ^ i) ^ ae := Real.rpow_le_rpow hl0 hl hae
  rw [Real.mul_rpow hr (by positivity), ← Real.rpow_pow_comm (by norm_num)] at h1
  have : ae = 1 / 16 := rfl
  rw [this] at h1
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa [this] using h1) hK

lemma centred_sq {μ : Measure Film} [IsProbabilityMeasure μ] {X : Film → ℝ}
    (h1 : Integrable X μ) (h2 : Integrable (fun G => X G ^ 2) μ) :
    Integrable (fun G => (X G - ∫ G, X G ∂μ) ^ 2) μ ∧
      ∫ G, (X G - ∫ G, X G ∂μ) ^ 2 ∂μ ≤ ∫ G, X G ^ 2 ∂μ := by
  set m := ∫ G, X G ∂μ
  have e : (fun G => (X G - m) ^ 2) = fun G => (X G ^ 2 - 2 * m * X G) + m ^ 2 :=
    funext fun G => by ring
  have ia : Integrable (fun G => X G ^ 2 - 2 * m * X G) μ := h2.sub (h1.const_mul (2 * m))
  rw [e]
  refine ⟨ia.add (integrable_const _), ?_⟩
  rw [integral_add ia (integrable_const _), integral_sub h2 (h1.const_mul _), integral_const_mul,
    integral_const]
  simp only [probReal_univ, one_smul]
  nlinarith [sq_nonneg m]

lemma cheb_ratio {A Q n L c θ : ℝ} (hn : 0 < n) (hL : 0 < L) (hc : 0 < c) (hQ : 0 ≤ Q)
    (hA : A ≤ Q * n * L ^ 2) (hθ : c * n * L ≤ θ) : A / θ ^ 2 ≤ Q / (c ^ 2 * n) := by
  have hθ0 : 0 < c * n * L := by positivity
  have hθp : 0 < θ := lt_of_lt_of_le hθ0 hθ
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : (c * n * L) ^ 2 ≤ θ ^ 2 := pow_le_pow_left₀ hθ0.le hθ 2
  calc A * (c ^ 2 * n) ≤ Q * n * L ^ 2 * (c ^ 2 * n) := by gcongr
    _ = Q * (c * n * L) ^ 2 := by ring
    _ ≤ Q * θ ^ 2 := by gcongr

/-- One level: the counts are fixed by the displacement d at the start of the level; the level
moves d by its mean up to m_R + m_L, and Chebyshev bounds the miss. -/
theorem level_step {ρ : Measure Film} [IsProbabilityMeasure ρ]
    (hcρ : MarkedClocks α ρ frames flags) (k : Kit) (v0 : ℝ)
    (hch : ∀ b, Measurable (k.ch b)) (hwt : ∀ b, Measurable (k.wt b))
    {C : ℝ} (hC : 0 < C) (hα : 0 < (α:ℝ)) (hL1 : 1 ≤ (k.l:ℝ))
    (m : Bool → ℝ) (hm : ∀ b, ∫ G, (k.ch b (early k.l G) : ℝ) ∂ρ = m b)
    (hi : ∀ b, Integrable (fun G => (k.ch b (early k.l G) : ℝ)) ρ)
    (hi2 : ∀ b, Integrable (fun G => (k.ch b (early k.l G) : ℝ) ^ 2) ρ)
    (hsq : ∀ b, ∫ G, (k.ch b (early k.l G) : ℝ) ^ 2 ∂ρ ≤ C * (k.l:ℝ) ^ 2)
    (hT1 : (α:ℝ) * k.l / 2 ≤ m true) (hT2 : m true ≤ α * k.l + C)
    (hF1 : m false ≤ -((α:ℝ) * k.l / 2)) (hF2 : -((α:ℝ) * k.l + C) ≤ m false)
    (n : ℕ) (hn : 1 ≤ n) {θ θ' c : ℝ} (hc : 0 < c)
    (hθ : θ ≤ α * n * k.l / 2) (hθ' : c * n * k.l ≤ θ') (d : ℤ) (hd : |(d:ℝ)| ≤ θ) :
    ρ {g | θ' < |(d : ℝ) - (k.blk v0 (fun j => decide (j <
      ⌊((d:ℝ) + n * -m false) / (m true + -m false)⌋₊)) n 0 0 g).1|} ≤
      ENNReal.ofReal ((8 * (1 + C) ^ 2 + 2 * C) / (c ^ 2 * n)) := by
  have hα1 : (α:ℝ) ≤ 1 := α.2.2
  set L : ℝ := (k.l : ℝ) with hL
  set mR := m true
  set mL := -m false
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hLp : 0 < L := by linarith
  have hcs := fun b => centred_sq (μ := ρ) (hi b) (hi2 b)
  have hV : ∀ b, ∫ G, ((k.ch b (early k.l G) : ℝ) - m b) ^ 2 ∂ρ ≤ C * L ^ 2 := fun b => by
    rw [← hm b]; exact (hcs b).2.trans (hsq b)
  have hi2' : ∀ b, Integrable (fun G => ((k.ch b (early k.l G) : ℝ) - m b) ^ 2) ρ := fun b => by
    rw [← hm b]; exact (hcs b).1
  have hθ'p : 0 < θ' := lt_of_lt_of_le (by positivity) hθ'
  have hcheb := blk_cheb k v0 (fun j => decide (j <
      ⌊((d:ℝ) + n * -m false) / (m true + -m false)⌋₊)) hcρ hch hwt m hi hi2' hm hV n d hθ'p
  refine hcheb.trans (ENNReal.ofReal_le_ofReal ?_)
  have hαL : 0 < (α:ℝ) * L / 2 := by positivity
  have hpos : 0 < mR := lt_of_lt_of_le hαL hT1
  have hposL : 0 < mL := by simp only [mL]; linarith
  have hnL : (0:ℝ) ≤ (α:ℝ) * n * L := by positivity
  have hθR : θ ≤ n * mR := by
    have : (α:ℝ) * n * L / 2 = n * ((α:ℝ) * L / 2) := by ring
    rw [this] at hθ
    exact hθ.trans (mul_le_mul_of_nonneg_left hT1 (by positivity))
  have hθL : θ ≤ n * mL := by
    have : (α:ℝ) * n * L / 2 = n * ((α:ℝ) * L / 2) := by ring
    rw [this] at hθ
    exact hθ.trans (mul_le_mul_of_nonneg_left (by simp only [mL]; linarith) (by positivity))
  have hd1 : -((n : ℝ) * mL) ≤ d := by
    have := neg_abs_le (d : ℝ); linarith
  have hd2 : (d : ℝ) ≤ n * mR := by
    have := le_abs_self (d : ℝ); linarith
  obtain ⟨ha, hD0, hD1⟩ := count_mean hpos hposL hd1 hd2
  set a := ⌊((d:ℝ) + n * mL) / (mR + mL)⌋₊ with hadef
  have hsum : ∑ j ∈ range n, m (decide (j < a)) = (a : ℝ) * mR - ((n - a : ℕ) : ℝ) * mL := by
    have e1 : ∀ j, m (decide (j < a)) = if j < a then m true else m false := by
      intro j
      by_cases h : j < a <;> simp [h]
    rw [sum_congr rfl fun j _ => e1 j, sum_ite_range, min_eq_left ha]
    simp only [mR, mL]; ring
  rw [hsum]
  set D := (d : ℝ) - ((a : ℝ) * mR - ((n - a : ℕ) : ℝ) * mL) with hD
  have h1 : mR + mL ≤ 2 * ((1 + C) * L) := by
    have : (α:ℝ) * L ≤ L := by nlinarith
    have : C ≤ C * L := by nlinarith
    simp only [mR, mL]; linarith
  have hDb : D ^ 2 ≤ (2 * ((1 + C) * L)) ^ 2 := pow_le_pow_left₀ hD0 (hD1.trans h1) 2
  have hA : 2 * D ^ 2 + 2 * ((n : ℝ) * (C * L ^ 2)) ≤ (8 * (1 + C) ^ 2 + 2 * C) * n * L ^ 2 := by
    have hL2 : (0:ℝ) ≤ L ^ 2 := sq_nonneg _
    have h8 : 8 * (1 + C) ^ 2 * L ^ 2 ≤ 8 * (1 + C) ^ 2 * n * L ^ 2 := by
      have : (0:ℝ) ≤ 8 * (1 + C) ^ 2 * L ^ 2 := by positivity
      nlinarith
    have : 2 * D ^ 2 ≤ 8 * (1 + C) ^ 2 * L ^ 2 := by nlinarith
    nlinarith
  exact cheb_ratio (by linarith) hLp hc (by positivity) hA hθ'

/-! ### The levels of the chain -/

/-- The level length l_i = r 2^{−i}/(12J). -/
def lev (r : Time) (J i : ℕ) : Time := r / (12 * (J : ℝ≥0) * 2 ^ i)

lemma lev_coe (r : Time) (J i : ℕ) : ((lev r J i : Time) : ℝ) = r / (12 * J * 2 ^ i) := by
  simp only [lev, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_natCast]
  norm_num

/-- The number of windows n_i = J(i+1)² at level i. -/
def nnJ (J i : ℕ) : ℕ := J * (i + 1) ^ 2

/-- The kit of level i. -/
def jkit (χ R : Bool → Time → Film → ℤ) (r : Time) (J i : ℕ) : Kit :=
  ⟨lev r J i, fun b => χ b (lev r J i), fun b => R b (lev r J i)⟩

/-- The mean displacement of a window of level i. -/
def jm (ρ : Measure Film) (χ : Bool → Time → Film → ℤ) (r : Time) (J i : ℕ) (b : Bool) : ℝ :=
  ∫ f, (χ b (lev r J i) (early (lev r J i) f) : ℝ) ∂ρ

/-- The plan: levels i = 0, 1, …, with the count rule of `count_mean`. -/
def jplan (ρ : Measure Film) (χ R : Bool → Time → Film → ℤ) (r : Time) (J : ℕ) (x : ℤ)
    (v0 : ℝ) : Plan :=
  ⟨jkit χ R r J, nnJ J, fun i d => ⌊((d : ℝ) + nnJ J i * -jm ρ χ r J i false) /
    (jm ρ χ r J i true + -jm ρ χ r J i false)⌋₊, x, v0⟩

/-- The test after level j − 1: θ_j = α n_j l_j/10 before the last level, and d₀(τ − 1)/2 for
the final connection. -/
def jθ (a d₀ : ℝ) (r : Time) (J I : ℕ) (τ : ℝ) (j : ℕ) : ℝ :=
  if j < I then a * nnJ J j * lev r J j / 10 else d₀ * (τ - 1) / 2

/-- The Chebyshev scale of level i. -/
def jc (a d₀ : ℝ) (I i : ℕ) : ℝ := if i + 1 < I then a / 20 else d₀ / 4

lemma nnJ_ge (J i : ℕ) : (J : ℝ) ≤ (nnJ J i : ℝ) := by
  simp only [nnJ]; push_cast
  have : (1:ℝ) ≤ ((i:ℝ) + 1) ^ 2 := by
    have : (0:ℝ) ≤ i := Nat.cast_nonneg i; nlinarith
  have : (0:ℝ) ≤ J := Nat.cast_nonneg J
  nlinarith

lemma nn_lev (r : Time) {J : ℕ} (hJ : 0 < J) (i : ℕ) :
    (nnJ J i : ℝ) * lev r J i = r * ((i:ℝ) + 1) ^ 2 / (12 * 2 ^ i) := by
  have : (J:ℝ) ≠ 0 := by positivity
  rw [lev_coe]; simp only [nnJ]; push_cast
  field_simp

lemma jdur (ρ : Measure Film) (χ R : Bool → Time → Film → ℤ) (r : Time) {J : ℕ} (hJ : 0 < J)
    (x : ℤ) (v0 : ℝ) (i : ℕ) :
    (((jplan ρ χ R r J x v0).dur i : Time) : ℝ) = r * ((i:ℝ) + 1) ^ 2 / (12 * 2 ^ i) := by
  rw [← nn_lev r hJ i]
  simp only [Plan.dur, jplan, jkit, nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast]

lemma jtot (ρ : Measure Film) (χ R : Bool → Time → Film → ℤ) (r : Time) {J : ℕ} (hJ : 0 < J)
    (x : ℤ) (v0 : ℝ) (k : ℕ) :
    (((jplan ρ χ R r J x v0).tot k : Time) : ℝ) =
      r - r * ((k:ℝ) ^ 2 + 4 * k + 6) / (6 * 2 ^ k) := by
  simp only [Plan.tot, NNReal.coe_sum, jdur ρ χ R r hJ x v0]
  have hs : ∑ i ∈ range k, (r:ℝ) * ((i:ℝ) + 1) ^ 2 / (12 * 2 ^ i) =
      (r:ℝ) / 12 * ∑ i ∈ range k, ((i:ℝ) + 1) ^ 2 / 2 ^ i := by
    rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
  rw [hs, sum_sq_div_pow k]
  field_simp
  ring

lemma tau_bounds {r J l₀ : ℝ} {I' : ℕ}
    (h1 : 12 * J * l₀ * 2 ^ I' ≤ r) (h2 : r < 12 * J * l₀ * 2 ^ (I' + 1)) :
    J * l₀ * (((I' + 1 : ℕ) : ℝ) ^ 2 + 4 * (I' + 1 : ℕ) + 6) ≤
        r * (((I' + 1 : ℕ) : ℝ) ^ 2 + 4 * (I' + 1 : ℕ) + 6) / (6 * 2 ^ (I' + 1)) ∧
      r * (((I' + 1 : ℕ) : ℝ) ^ 2 + 4 * (I' + 1 : ℕ) + 6) / (6 * 2 ^ (I' + 1)) ≤
        2 * J * l₀ * (((I' + 1 : ℕ) : ℝ) ^ 2 + 4 * (I' + 1 : ℕ) + 6) := by
  set p : ℝ := ((I' + 1 : ℕ) : ℝ) ^ 2 + 4 * (I' + 1 : ℕ) + 6
  have hp : 0 ≤ p := by positivity
  have h2' : (2:ℝ) ^ (I' + 1) = 2 * 2 ^ I' := by rw [pow_succ]; ring
  rw [h2'] at h2 ⊢
  have hq : (0:ℝ) < 2 ^ I' := by positivity
  constructor
  · rw [le_div_iff₀ (by positivity)]
    have : J * l₀ * p * (6 * (2 * 2 ^ I')) = 12 * J * l₀ * 2 ^ I' * p := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right h1 hp |>.trans_eq (by ring)
  · rw [div_le_iff₀ (by positivity)]
    have : 2 * J * l₀ * p * (6 * (2 * 2 ^ I')) = 12 * J * l₀ * (2 * 2 ^ I') * p := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right h2.le hp

lemma theta_next {a d₀ : ℝ} {r : Time} {J I' i : ℕ} (ha : 0 < a) (hd₀ : 0 < d₀) (hJ : 0 < J)
    (hr : 0 < (r:ℝ)) (hi : i < I' + 1) {τ : ℝ}
    (hτ : τ = r * (((I' + 1 : ℕ) : ℝ) ^ 2 + 4 * (I' + 1 : ℕ) + 6) / (6 * 2 ^ (I' + 1)))
    (hτ2 : 2 ≤ τ) :
    0 < jθ a d₀ r J (I' + 1) τ (i + 1) ∧
      jc a d₀ (I' + 1) i * nnJ J i * lev r J i ≤ jθ a d₀ r J (I' + 1) τ (i + 1) := by
  have hn : (1:ℝ) ≤ nnJ J i := le_trans (by exact_mod_cast hJ) (nnJ_ge J i)
  have hl : (0:ℝ) < lev r J i := by rw [lev_coe]; positivity
  by_cases h : i + 1 < I' + 1
  · simp only [jθ, jc, h, ↓reduceIte]
    have hl2 : (lev r J (i + 1) : ℝ) = lev r J i / 2 := by
      rw [lev_coe, lev_coe, pow_succ]; field_simp
    have hnn2 : (nnJ J i : ℝ) ≤ nnJ J (i + 1) := by
      simp only [nnJ]; push_cast
      have : (0:ℝ) ≤ i := Nat.cast_nonneg i
      have : (0:ℝ) ≤ J := Nat.cast_nonneg J
      nlinarith
    rw [hl2]
    constructor
    · have : (0:ℝ) < nnJ J (i + 1) := by linarith
      positivity
    · have : a * nnJ J i * lev r J i ≤ a * nnJ J (i + 1) * lev r J i := by gcongr
      linarith
  · have hI1 : i = I' := by omega
    have hnot : ¬ (I' + 1 < I' + 1) := lt_irrefl _
    simp only [jθ, jc, ↓reduceIte, hI1, hnot]
    constructor
    · have : (0:ℝ) < τ - 1 := by linarith
      positivity
    · have hnl : (nnJ J I' : ℝ) * lev r J I' ≤ τ := by
        rw [nn_lev r hJ, hτ, show (6:ℝ) * 2 ^ (I' + 1) = 12 * 2 ^ I' by ring]
        push_cast
        apply div_le_div_of_nonneg_right _ (by positivity)
        have : (0:ℝ) ≤ I' := Nat.cast_nonneg I'
        exact mul_le_mul_of_nonneg_left (by nlinarith) hr.le
      have : d₀ / 4 * nnJ J I' * lev r J I' = d₀ / 4 * (nnJ J I' * lev r J I') := by ring
      rw [this]
      nlinarith

/-- The final connection (book, here through `ConnectionBound`): stay at d on [0, τ − ⌊τ⌋], then
connect d to 0 in ⌊τ⌋ steps. -/
lemma final_conn {ρ : Measure Film} [IsProbabilityMeasure ρ]
    (hcρ : MarkedClocks α ρ frames flags) {d₀ : ℝ} (hd₀ : 0 < d₀)
    (hcon : ∀ (a : Time) (m : ℕ) (x y : ℤ),
      ρ.real {f | passage (frames f) ((marks ∘ flags) f) a (a + m) x y < 0} ≤
        Real.exp (|((x - y : ℤ) : ℝ)| - d₀ * m))
    (τ : Time) (d : ℤ) :
    ρ {f | ¬ probe (initialWindow τ) d 0 0 (tape (early τ f))} ≤
      ENNReal.ofReal (Real.exp (|(d:ℝ)| - d₀ * ((τ:ℝ) - 1))) := by
  set m : ℕ := ⌊τ⌋₊ with hmdef
  have hmτ : (m : Time) ≤ τ := Nat.floor_le (bot_le : (0 : Time) ≤ τ)
  set s : Time := τ - m with hsdef
  have hsm : s + m = τ := tsub_add_cancel_of_le hmτ
  have hsub : {f | ¬ probe (initialWindow τ) d 0 0 (tape (early τ f))} ⊆
      {f | ¬ readyFilm f} ∪
        {f | passage (frames f) ((marks ∘ flags) f) s (s + m) d 0 < 0} := by
    intro f hf
    by_contra hc'
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, not_lt] at hc'
    obtain ⟨hr', hp⟩ := hc'
    apply hf
    show probe (initialWindow τ) d 0 0 (tape (early τ f))
    rw [probe_early_iff hr']
    have hst := passage_stay (s := 0) (t := s) (b := f.val.2) (y := d) hr'.1 bot_le
    have hj := join_bound (s := 0) (r := s) (t := τ) (b := f.val.2) (x := d) (z := d) (y := 0)
      hr'.1 bot_le (by rw [← hsm]; exact le_self_add)
    have hp' : (0 : WithBot ℤ) ≤ passage (frames f) f.val.2 s τ d 0 := by
      rw [flags_marks f, ← hsm]; exact hp
    calc ((0 : ℤ) : WithBot ℤ) = 0 + 0 := by simp
      _ ≤ _ := add_le_add hst hp'
      _ ≤ _ := hj
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [ae_iff.mp (film_ready hcρ), zero_add, ← ENNReal.ofReal_toReal (measure_ne_top ρ _)]
  refine ENNReal.ofReal_le_ofReal ((hcon s m d 0).trans ?_)
  apply Real.exp_le_exp.mpr
  have hm1 : (τ:ℝ) - 1 ≤ m := by
    have h0 : τ < (m : Time) + 1 := Nat.lt_floor_add_one τ
    have : (τ:ℝ) < m + 1 := by exact_mod_cast h0
    linarith
  simp only [sub_zero]
  have := mul_le_mul_of_nonneg_left hm1 hd₀.le
  linarith

lemma sum_e_bound {Q a d₀ η : ℝ} {J I' : ℕ} (hQ : 0 < Q) (ha : 0 < a) (hd₀ : 0 < d₀)
    (hη : 0 < η) (hJ1 : (1:ℝ) ≤ J) (hJa : (3200 * Q / a ^ 2 + 64 * Q / d₀ ^ 2) / η ≤ J) :
    ∑ i ∈ range (I' + 1), Q / (jc a d₀ (I' + 1) i ^ 2 * (nnJ J i : ℝ)) ≤ η / 2 := by
  rw [sum_range_succ]
  have hJ0 : (0:ℝ) < J := by linarith
  have hlast : Q / (jc a d₀ (I' + 1) I' ^ 2 * (nnJ J I' : ℝ)) ≤ 16 * Q / (d₀ ^ 2 * J) := by
    have hn : ¬ (I' + 1 < I' + 1) := lt_irrefl _
    simp only [jc, hn, ↓reduceIte]
    have := nnJ_ge J I'
    rw [div_le_div_iff₀ (mul_pos (by positivity) (by linarith)) (by positivity)]
    have h2 : 0 ≤ Q * d₀ ^ 2 := by positivity
    nlinarith
  have hfront : ∑ i ∈ range I', Q / (jc a d₀ (I' + 1) i ^ 2 * (nnJ J i : ℝ)) ≤
      800 * Q / (a ^ 2 * J) := by
    have e1 : ∀ i ∈ range I', Q / (jc a d₀ (I' + 1) i ^ 2 * (nnJ J i : ℝ)) =
        400 * Q / (a ^ 2 * J) * (1 / ((i:ℝ) + 1) ^ 2) := by
      intro i hi'
      have hi2 : i + 1 < I' + 1 := by have := Finset.mem_range.mp hi'; omega
      simp only [jc, hi2, ↓reduceIte, nnJ]
      push_cast
      field_simp
      ring
    rw [sum_congr rfl e1, ← mul_sum]
    have h2 := sum_inv_sq I'
    have : ∑ i ∈ range I', 1 / ((i:ℝ) + 1) ^ 2 ≤ 2 := by
      have : (0:ℝ) ≤ 2 / ((I':ℝ) + 1) := by positivity
      linarith
    calc 400 * Q / (a ^ 2 * J) * ∑ i ∈ range I', 1 / ((i:ℝ) + 1) ^ 2
        ≤ 400 * Q / (a ^ 2 * J) * 2 := by gcongr
      _ = 800 * Q / (a ^ 2 * J) := by ring
  rw [div_le_iff₀ hη] at hJa
  have h1 : 800 * Q / (a ^ 2 * J) ≤ η / 4 := by
    rw [div_le_iff₀ (by positivity)]
    have : 3200 * Q / a ^ 2 ≤ J * η := by
      have : 0 ≤ 64 * Q / d₀ ^ 2 := by positivity
      linarith
    rw [div_le_iff₀ (by positivity)] at this
    nlinarith
  have h2 : 16 * Q / (d₀ ^ 2 * J) ≤ η / 4 := by
    rw [div_le_iff₀ (by positivity)]
    have : 64 * Q / d₀ ^ 2 ≤ J * η := by
      have : 0 ≤ 3200 * Q / a ^ 2 := by positivity
      linarith
    rw [div_le_iff₀ (by positivity)] at this
    nlinarith
  linarith

omit [IsProbabilityMeasure P] in
lemma shortfall_sum {C : ℝ} (hC : 0 ≤ C) (v T : ℝ) {r : Time} (hr : 0 < (r:ℝ)) {J : ℕ}
    (hJ : (1:ℝ) ≤ J) (I : ℕ) {Sg : ℝ}
    (hSb : ∑ i ∈ range I, ((i:ℝ) + 1) ^ 2 * ((1 / 2 : ℝ) ^ (1 / 16 : ℝ)) ^ i ≤ Sg) :
    ∑ i ∈ range I, (nnJ J i : ℝ) * (C * Mr P N B v T (lev r J i)) ≤
      C * J * Mr P N B v T r * Sg := by
  have hKh : 1 ≤ Kh P N B v T := le_max_left _ _
  have hM : 0 ≤ Mr P N B v T r := (Mr_pos hr).le
  have hterm : ∀ i ∈ range I, (nnJ J i : ℝ) * (C * Mr P N B v T (lev r J i)) ≤
      C * J * Mr P N B v T r * (((i:ℝ) + 1) ^ 2 * ((1 / 2 : ℝ) ^ (1 / 16 : ℝ)) ^ i) := by
    intro i _
    have hl : (lev r J i : ℝ) ≤ r * (1 / 2) ^ i := by
      rw [lev_coe, one_div_pow, ← div_eq_mul_one_div, div_le_div_iff₀ (by positivity)
        (by positivity)]
      have : (0:ℝ) < (r:ℝ) * 2 ^ i := by positivity
      nlinarith
    have hb := Mr_le_of (Kh P N B v T) r (lev r J i) (by linarith) hr.le
      (NNReal.coe_nonneg _) hl
    have e2 : Mr P N B v T (lev r J i) = Kh P N B v T * (lev r J i : ℝ) ^ ae := rfl
    have e3 : Mr P N B v T r = Kh P N B v T * (r : ℝ) ^ ae := rfl
    rw [e2, e3]
    simp only [nnJ]; push_cast
    have hJ0' : (0:ℝ) ≤ J * ((i:ℝ) + 1) ^ 2 * C := by positivity
    calc (J:ℝ) * ((i:ℝ) + 1) ^ 2 * (C * (Kh P N B v T * (lev r J i : ℝ) ^ ae))
        = J * ((i:ℝ) + 1) ^ 2 * C * (Kh P N B v T * (lev r J i : ℝ) ^ ae) := by ring
      _ ≤ J * ((i:ℝ) + 1) ^ 2 * C *
          (Kh P N B v T * (r:ℝ) ^ ae * ((1 / 2 : ℝ) ^ (1 / 16 : ℝ)) ^ i) :=
          mul_le_mul_of_nonneg_left hb hJ0'
      _ = _ := by ring
  refine (sum_le_sum hterm).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left hSb (by positivity)

lemma cost_real {τ v0 J l₀ A K r : ℝ} {I : ℕ} (hJ : 0 ≤ J) (hl₀ : 0 ≤ l₀) (hA : 0 < A)
    (hK : 1 ≤ K) (hτ0 : 0 ≤ τ) (hτ : τ ≤ 2 * J * l₀ * ((I:ℝ) ^ 2 + 4 * I + 6))
    (h2I : (2:ℝ) ^ I ≤ r) (hAb : ((I:ℝ) + 3) ^ 2 ≤ A * ((2:ℝ) ^ (1 / 16 : ℝ)) ^ I) :
    τ * v0 ≤ 2 * J * l₀ * A * |v0| * (K * r ^ ae) := by
  have hpoly : (I:ℝ) ^ 2 + 4 * I + 6 ≤ A * ((2:ℝ) ^ (1 / 16 : ℝ)) ^ I := by
    have : (0:ℝ) ≤ I := Nat.cast_nonneg I
    nlinarith
  have hpow : ((2:ℝ) ^ (1 / 16 : ℝ)) ^ I ≤ r ^ ae := by
    rw [Real.rpow_pow_comm (by norm_num)]
    exact Real.rpow_le_rpow (by positivity) h2I (by norm_num [ae])
  have hr0 : 0 ≤ r := le_trans (by positivity) h2I
  have hra : (0:ℝ) ≤ r ^ ae := Real.rpow_nonneg hr0 _
  have h1 : τ * v0 ≤ τ * |v0| := mul_le_mul_of_nonneg_left (le_abs_self v0) hτ0
  have h2 : τ * |v0| ≤ 2 * J * l₀ * ((I:ℝ) ^ 2 + 4 * I + 6) * |v0| :=
    mul_le_mul_of_nonneg_right hτ (abs_nonneg _)
  have h3 : (I:ℝ) ^ 2 + 4 * I + 6 ≤ A * r ^ ae :=
    hpoly.trans (mul_le_mul_of_nonneg_left hpow hA.le)
  have h4 : 2 * J * l₀ * ((I:ℝ) ^ 2 + 4 * I + 6) * |v0| ≤ 2 * J * l₀ * (A * r ^ ae) * |v0| := by
    gcongr
  have h5 : 2 * J * l₀ * (A * r ^ ae) * |v0| ≤ 2 * J * l₀ * A * |v0| * (K * r ^ ae) := by
    have : (0:ℝ) ≤ 2 * J * l₀ * A * |v0| * r ^ ae := by positivity
    nlinarith
  linarith

/-- From films back to Ω: the bad film set has mass at most η. -/
lemma film_transfer {ρ : Measure Film} [IsProbabilityMeasure ρ]
    (hcρ : MarkedClocks α ρ frames flags) {g : Ω → Film} (hg : MeasurePreserving g P ρ)
    (htape : ∀ᵐ ω ∂P, tape (g ω) = (N ω, marks (B ω))) {Bad : Set Film} {η : ℝ} (hη : 0 < η)
    (hBad : ρ Bad ≤ ENNReal.ofReal η) (Φ : Counts → Marks → Prop)
    (hpath : ∀ f, readyFilm f → f ∉ Bad → Φ (frames f) f.val.2) :
    1 - η ≤ P.real {ω | Φ (N ω) (marks (B ω))} := by
  set E := {ω | Φ (N ω) (marks (B ω))}
  have hsubE : Eᶜ ⊆ g ⁻¹' (toMeasurable ρ ({f | ¬ readyFilm f} ∪ Bad)) ∪
      {ω | ¬ tape (g ω) = (N ω, marks (B ω))} := by
    intro ω hω
    by_contra hc'
    simp only [Set.mem_union, Set.mem_preimage, not_or, Set.mem_ofPred_eq, not_not] at hc'
    obtain ⟨h1, h2⟩ := hc'
    have h1' : g ω ∉ {f | ¬ readyFilm f} ∪ Bad := fun h => h1 (subset_toMeasurable _ _ h)
    simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_not] at h1'
    have hp := hpath (g ω) h1'.1 h1'.2
    have hfr : frames (g ω) = N ω := congrArg Prod.fst h2
    have hm2 : (g ω).val.2 = marks (B ω) := congrArg Prod.snd h2
    rw [hfr, hm2] at hp
    exact hω hp
  have hEc : P Eᶜ ≤ ENNReal.ofReal η := by
    refine (measure_mono hsubE).trans ((measure_union_le _ _).trans ?_)
    rw [ae_iff.mp htape, add_zero,
      hg.measure_preimage (measurableSet_toMeasurable _ _).nullMeasurableSet,
      measure_toMeasurable]
    refine (measure_union_le _ _).trans ?_
    rw [ae_iff.mp (film_ready hcρ), zero_add]
    exact hBad
  have h1 : (1 : ℝ≥0∞) ≤ P E + ENNReal.ofReal η := by
    calc (1 : ℝ≥0∞) = P (E ∪ Eᶜ) := by rw [Set.union_compl_self, measure_univ]
      _ ≤ P E + P Eᶜ := measure_union_le _ _
      _ ≤ _ := by gcongr
  have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,
    ENNReal.ofReal_ne_top⟩) h1
  rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hη.le, ENNReal.toReal_one] at h2
  rw [measureReal_def]
  linarith

omit [IsProbabilityMeasure P] in
/-- The joining argument on films, for a fixed r ≥ 12 J l₀ and horizon T ≥ r: outside a film set
of mass at most η, a ready film carries a path from x at time 0 to 0 at time r whose weight is
at least (r − τ) v0 − Cs0 M_r. -/
theorem join_films {ρ : Measure Film} [IsProbabilityMeasure ρ]
    (hcρ : MarkedClocks α ρ frames flags) (χ R : Bool → Time → Film → ℤ)
    (hχm : ∀ b l, Measurable (χ b l)) (hRm : ∀ b l, Measurable (R b l))
    {v0 C l₀ T : ℝ} (hC : 0 < C) (hl₀1 : 1 ≤ l₀) (hα : 0 < (α:ℝ))
    (hfacts : ∀ b (l : Time), l₀ ≤ (l:ℝ) → (l:ℝ) ≤ T →
      ChoiceFacts (α := α) ρ v0 C (Mr P N B v0 T l) b l (χ b l) (R b l))
    {d₀ : ℝ} (hd₀ : 0 < d₀)
    (hcon : ∀ (a : Time) (m : ℕ) (x y : ℤ),
      ρ.real {f | passage (frames f) ((marks ∘ flags) f) a (a + m) x y < 0} ≤
        Real.exp (|((x - y : ℤ) : ℝ)| - d₀ * m))
    {η : ℝ} (hη : 0 < η) {J : ℕ} (hJ1 : (1:ℝ) ≤ J)
    (hJa : (3200 * (8 * (1 + C) ^ 2 + 2 * C) / (α:ℝ) ^ 2 +
      64 * (8 * (1 + C) ^ 2 + 2 * C) / d₀ ^ 2) / η ≤ J)
    (hJb : |Real.log (4 / η)| / d₀ ≤ J) {Sg : ℝ}
    (hSb : ∀ k : ℕ, ∑ i ∈ range k, ((i:ℝ) + 1) ^ 2 * ((1 / 2 : ℝ) ^ (1 / 16 : ℝ)) ^ i ≤ Sg)
    {r : Time} {I' : ℕ} (hImin : ∀ i < I' + 1, 12 * J * l₀ * 2 ^ i ≤ (r:ℝ))
    (hIs : (r:ℝ) < 12 * J * l₀ * 2 ^ (I' + 1)) (hT : (r:ℝ) ≤ T) (x : ℤ)
    (hx : |(x:ℝ)| ≤ α * r / 120) :
    ∃ τ : Time, (τ:ℝ) = r * (((I' + 1 : ℕ) : ℝ) ^ 2 + 4 * (I' + 1 : ℕ) + 6) / (6 * 2 ^ (I' + 1)) ∧
      ∃ Bad : Set Film, ρ Bad ≤ ENNReal.ofReal η ∧ ∀ f, readyFilm f → f ∉ Bad → ∃ q : ℤ,
        (q : WithBot ℤ) ≤ passage (frames f) f.val.2 0 r x 0 ∧
        ((r:ℝ) - τ) * v0 - (4 * C * J * Sg / η + 1) * Mr P N B v0 T r ≤ q := by
  set I := I' + 1 with hIdef
  set Q : ℝ := 8 * (1 + C) ^ 2 + 2 * C with hQdef
  have hQ : 0 < Q := by positivity
  have hJ : 0 < J := by exact_mod_cast (zero_lt_one.trans_le hJ1)
  have hJ0 : (0:ℝ) < J := by linarith
  have hr12 : 12 * J * l₀ ≤ (r:ℝ) := by
    have := hImin 0 (by omega); simpa using this
  have hr0 : (0:ℝ) < r := lt_of_lt_of_le (by positivity) hr12
  set pl := jplan ρ χ R r J x v0 with hpl
  have hlevge : ∀ i < I, l₀ ≤ (lev r J i : ℝ) := fun i hi => by
    rw [lev_coe, le_div_iff₀ (by positivity)]; have := hImin i hi; linarith
  have hlevle : ∀ i, (lev r J i : ℝ) ≤ r := fun i => by
    rw [lev_coe, div_le_iff₀ (by positivity)]
    have h1 : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
    have h2 : (1:ℝ) ≤ 12 * J * 2 ^ i := by nlinarith
    nlinarith
  have hfa : ∀ i < I, ∀ b, ChoiceFacts (α := α) ρ v0 C (Mr P N B v0 T (lev r J i)) b
      (lev r J i) (χ b (lev r J i)) (R b (lev r J i)) := fun i hi b =>
    hfacts b (lev r J i) (hlevge i hi) ((hlevle i).trans hT)
  -- time
  have htot := jtot ρ χ R r hJ x v0 I
  have htotle : pl.tot I ≤ r := by
    rw [← NNReal.coe_le_coe, htot]
    have : 0 ≤ (r:ℝ) * ((I:ℝ) ^ 2 + 4 * I + 6) / (6 * 2 ^ I) := by positivity
    linarith
  set τ : Time := r - pl.tot I with hτdef
  have hτr : τ + pl.tot I = r := tsub_add_cancel_of_le htotle
  have hτ : (τ : ℝ) = r * (((I' + 1 : ℕ) : ℝ) ^ 2 + 4 * (I' + 1 : ℕ) + 6) / (6 * 2 ^ (I' + 1)) := by
    rw [hτdef, NNReal.coe_sub htotle, htot]; ring
  obtain ⟨hτlo, -⟩ := tau_bounds (hImin I' (by omega)) hIs
  have hτ6 : 6 * (J:ℝ) ≤ τ := by
    rw [hτ]; refine le_trans ?_ hτlo
    push_cast
    have : (0:ℝ) ≤ I' := Nat.cast_nonneg _
    have h6 : (6:ℝ) ≤ ((I':ℝ) + 1) ^ 2 + 4 * ((I':ℝ) + 1) + 6 := by nlinarith
    have hJl : (J:ℝ) ≤ J * l₀ := le_mul_of_one_le_right hJ0.le hl₀1
    have : (J:ℝ) * l₀ * 6 ≤ J * l₀ * (((I':ℝ) + 1) ^ 2 + 4 * ((I':ℝ) + 1) + 6) :=
      mul_le_mul_of_nonneg_left h6 (by positivity)
    linarith
  have hτ2 : (2:ℝ) ≤ τ := by linarith
  -- the kits
  have hchm : ∀ i b, Measurable ((pl.kit i).ch b) := fun i b => hχm b (lev r J i)
  have hwtm : ∀ i b, Measurable ((pl.kit i).wt b) := fun i b => hRm b (lev r J i)
  have hG : ∀ i < I, ∀ b, pastLaw ρ (pl.kit i).l ((pl.kit i).goodSet b)ᶜ = 0 := by
    intro i hi b
    have hae := (hfa i hi b).1
    have hready := film_ready hcρ
    show pastLaw ρ (lev r J i) ((jkit χ R r J i).goodSet b)ᶜ = 0
    rw [pastLaw, Measure.map_apply (early_meas _)
      (kit_goodSet_meas (jkit χ R r J i) (hchm i) (hwtm i) b).compl,
      measure_eq_zero_iff_ae_notMem]
    filter_upwards [hae, hready] with f h1 h2
    simp only [Set.mem_preimage, Set.mem_compl_iff, not_not]
    show probe (initialWindow (lev r J i)) (χ b (lev r J i) (early (lev r J i) f)) 0
      (R b (lev r J i) (early (lev r J i) f)) (tape (early (lev r J i) f))
    rw [probe_early_iff h2, h1]
  set c : ℕ → ℝ≥0∞ := fun i => ENNReal.ofReal (C * Mr P N B v0 T (lev r J i)) with hcdef
  have hS : ∀ i < I, ∀ b,
      ∫⁻ G, ENNReal.ofReal ((pl.kit i).sf pl.v0 b (early (pl.kit i).l G)) ∂ρ ≤ c i := by
    intro i hi b
    have hf := hfa i hi b
    show ∫⁻ G, ENNReal.ofReal (max ((lev r J i : ℝ) * v0 - R b (lev r J i)
      (early (lev r J i) G)) 0) ∂ρ ≤ _
    rw [← ofReal_integral_eq_lintegral_ofReal hf.2.2.2.1
      (Filter.Eventually.of_forall fun G => le_max_right _ _)]
    exact ENNReal.ofReal_le_ofReal hf.2.2.2.2.2.2
  -- the levels
  set θ := jθ α d₀ r J I τ with hθdef
  have hstep : ∀ i < I, ∀ d : ℤ, |(d : ℝ)| ≤ θ i →
      ρ {g | θ (i + 1) < |(d : ℝ) - ((pl.kit i).blk pl.v0 (pl.typ i d) (pl.nn i) 0 0 g).1|} ≤
        ENNReal.ofReal (Q / (jc α d₀ I i ^ 2 * nnJ J i)) := by
    intro i hi d hd
    have hT' := (hfa i hi true).2.2.2.2.1
    have hF' := (hfa i hi false).2.2.2.2.1
    simp only [↓reduceIte] at hT'
    simp only [Bool.false_eq_true, ↓reduceIte] at hF'
    have hn : 1 ≤ nnJ J i := by exact_mod_cast hJ1.trans (nnJ_ge J i)
    have hcpos : 0 < jc α d₀ I i := by simp only [jc]; split_ifs <;> positivity
    have hθle : θ i ≤ α * (nnJ J i : ℝ) * (lev r J i : ℝ) / 2 := by
      simp only [hθdef, jθ, hi, ↓reduceIte]
      have : (0:ℝ) ≤ α * nnJ J i * lev r J i := by positivity
      linarith
    obtain ⟨-, hnext⟩ := theta_next (a := α) (I' := I') hα hd₀ hJ hr0 hi hτ hτ2
    exact level_step hcρ (jkit χ R r J i) v0 (hchm i) (hwtm i) hC hα
      (hl₀1.trans (hlevge i hi)) (jm ρ χ r J i) (fun b => rfl) (fun b => (hfa i hi b).2.1)
      (fun b => (hfa i hi b).2.2.1) (fun b => (hfa i hi b).2.2.2.2.2.1) hT'.1 hT'.2 hF'.1 hF'.2
      (nnJ J i) hn hcpos hθle hnext d hd
  have hx0 : |(pl.x : ℝ)| ≤ θ 0 := by
    have : θ 0 = (α:ℝ) * r / 120 := by
      simp only [hθdef, jθ, show 0 < I by omega, ↓reduceIte, nnJ, lev_coe]
      push_cast
      field_simp
      ring
    rw [this]; exact hx
  -- the final connection
  set εF : ℝ := Real.exp (-(d₀ * ((τ:ℝ) - 1) / 2)) with hεF
  have hfin : ∀ d : ℤ, |(d : ℝ)| ≤ θ I →
      ρ {f | ¬ probe (initialWindow τ) d 0 0 (tape (early τ f))} ≤ ENNReal.ofReal εF := by
    intro d hd
    have hθI : θ I = d₀ * ((τ:ℝ) - 1) / 2 := by simp [hθdef, jθ]
    rw [hθI] at hd
    refine (final_conn hcρ hd₀ hcon τ d).trans
      (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
    linarith
  -- Markov's threshold
  set M : ℝ := Mr P N B v0 T r with hMdef
  have hM : 0 < M := Mr_pos hr0
  have hSg : 0 ≤ Sg := by simpa using hSb 0
  set Cs0 : ℝ := 4 * C * J * Sg / η + 1 with hCs0
  have hCs0p : 0 < Cs0 := by positivity
  set Cs : ℝ≥0∞ := ENNReal.ofReal (Cs0 * M) with hCsdef
  have hCs : Cs ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hCs' : Cs ≠ ⊤ := ENNReal.ofReal_ne_top
  obtain ⟨Bad, hBad, hpath⟩ := film_join hcρ pl hchm hwtm I hG hS θ
    (fun i => ENNReal.ofReal (Q / (jc α d₀ I i ^ 2 * nnJ J i))) hstep hx0 τ hfin hCs hCs'
  -- the mass of the bad set
  have hsumE := sum_e_bound (a := α) (I' := I') hQ hα hd₀ hη hJ1 hJa
  have hεFb : εF ≤ η / 4 := by
    have hl : Real.log (4 / η) ≤ d₀ * ((τ:ℝ) - 1) / 2 := by
      have h1 := le_abs_self (Real.log (4 / η))
      have h2 : |Real.log (4 / η)| ≤ d₀ * J := by rw [div_le_iff₀ hd₀] at hJb; linarith
      have h3 : d₀ * J ≤ d₀ * ((τ:ℝ) - 1) / 2 := by
        have h4 : (J:ℝ) ≤ ((τ:ℝ) - 1) / 2 := by linarith
        have := mul_le_mul_of_nonneg_left h4 hd₀.le
        linarith
      linarith
    calc εF ≤ Real.exp (-Real.log (4 / η)) := Real.exp_le_exp.mpr (by linarith)
      _ = η / 4 := by
        rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp
  have hMarkov : (∑ i ∈ range I, (pl.nn i : ℝ≥0∞) * c i) / Cs ≤ ENNReal.ofReal (η / 4) := by
    have hKh : 1 ≤ Kh P N B v0 T := le_max_left _ _
    have e1 : ∑ i ∈ range I, (pl.nn i : ℝ≥0∞) * c i =
        ENNReal.ofReal (∑ i ∈ range I, (nnJ J i : ℝ) * (C * Mr P N B v0 T (lev r J i))) := by
      have hnn : ∀ i ∈ range I, 0 ≤ (nnJ J i : ℝ) * (C * Mr P N B v0 T (lev r J i)) := by
        intro i _
        have : 0 ≤ Mr P N B v0 T (lev r J i) :=
          mul_nonneg (by linarith [hKh]) (Real.rpow_nonneg (NNReal.coe_nonneg _) _)
        positivity
      rw [ENNReal.ofReal_sum_of_nonneg hnn]
      refine sum_congr rfl fun i _ => ?_
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      rfl
    rw [e1, hCsdef, ← ENNReal.ofReal_div_of_pos (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsum := shortfall_sum (P := P) (N := N) (B := B) hC.le v0 T hr0 hJ1 I (hSb I)
    rw [div_le_iff₀ (by positivity)]
    have hCs4 : 4 * C * J * Sg / η ≤ Cs0 := by simp only [hCs0]; linarith
    rw [div_le_iff₀ hη] at hCs4
    have := mul_le_mul_of_nonneg_right hCs4 hM.le
    linarith
  have hBadη : ρ Bad ≤ ENNReal.ofReal η := by
    have hs : ∑ i ∈ range I, ENNReal.ofReal (Q / (jc α d₀ I i ^ 2 * nnJ J i)) ≤
        ENNReal.ofReal (η / 2) := by
      rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => div_nonneg hQ.le (by positivity)]
      exact ENNReal.ofReal_le_ofReal hsumE
    calc ρ Bad ≤ _ := hBad
      _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 4) + ENNReal.ofReal (η / 4) :=
          add_le_add (add_le_add hs (ENNReal.ofReal_le_ofReal hεFb)) hMarkov
      _ = ENNReal.ofReal η := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          ring_nf
  -- the path
  refine ⟨τ, hτ, Bad, hBadη, fun f hf hb => ?_⟩
  obtain ⟨q, hq, hqv⟩ := hpath f hf hb
  rw [hτr] at hq
  refine ⟨q, hq, ?_⟩
  have hCsr : Cs.toReal = Cs0 * M := ENNReal.toReal_ofReal (by positivity)
  rw [hCsr] at hqv
  have hrr : (τ:ℝ) + (pl.tot I : ℝ) = r := by rw [← NNReal.coe_add, hτr]
  have hqv' : (pl.tot I : ℝ) * v0 - Cs0 * M ≤ q := hqv
  have e : (pl.tot I : ℝ) = r - τ := by linarith
  rw [e] at hqv'
  exact hqv'

/-- E:power-edge-pair: under the edge profile, for every η > 0 there are C and r₀ such that for r
≥ r₀, every horizon T ≥ r and every |x| ≤ αr/120, a path from x at time 0 to 0 at time r earns
at least r v0 − C M_r with probability at least 1 − η. -/
theorem edge_pair (hc : MarkedClocks α P N B) (hα : 0 < (α:ℝ))
    (hedge : ∀ u, velocity P N (marks ∘ B) u = velocity P N (marks ∘ B) 0 + α * |u|)
    {η : ℝ} (hη : 0 < η) :
    ∃ C r₀ : ℝ, 0 < C ∧ ∀ r : Time, r₀ ≤ r → ∀ T : ℝ, (r:ℝ) ≤ T → ∀ x : ℤ,
      |(x:ℝ)| ≤ α * r / 120 →
      1 - η ≤ P.real {ω | ∃ q : ℤ, passage (N ω) (marks (B ω)) 0 r x 0 = ↑q ∧
        (r:ℝ) * velocity P N (marks ∘ B) 0 -
          C * Mr P N B (velocity P N (marks ∘ B) 0) T r ≤ q} := by
  obtain ⟨ρ, hρ, hcρ, g, hg, htape⟩ := build_model hc
  set v0 := velocity P N (marks ∘ B) 0 with hv0
  obtain ⟨C, l₀, hC, hl₀1, hfam⟩ := choice_family hc hα hedge hcρ hg htape
  obtain ⟨d₀, hd₀, hcon⟩ := connection_bound (cell_inputs hcρ) (cell_interacts hα)
  obtain ⟨A, hA, hAb⟩ := poly_le_exp
  obtain ⟨Sg, hSg, hSb⟩ := geom_sq_bound
  set Q : ℝ := 8 * (1 + C) ^ 2 + 2 * C with hQdef
  have hQ : 0 < Q := by positivity
  set J0 : ℝ := (3200 * Q / (α:ℝ) ^ 2 + 64 * Q / d₀ ^ 2) / η + |Real.log (4 / η)| / d₀ + 1
  set J : ℕ := ⌈J0⌉₊ with hJdef
  have hJ0 : J0 ≤ J := Nat.le_ceil J0
  have hA1 : 0 ≤ (3200 * Q / (α:ℝ) ^ 2 + 64 * Q / d₀ ^ 2) / η := by positivity
  have hA2 : 0 ≤ |Real.log (4 / η)| / d₀ := by positivity
  have hJ1 : (1 : ℝ) ≤ J := by linarith
  have hJa : (3200 * Q / (α:ℝ) ^ 2 + 64 * Q / d₀ ^ 2) / η ≤ J := by linarith
  have hJb : |Real.log (4 / η)| / d₀ ≤ J := by linarith
  set Cs0 : ℝ := 4 * C * J * Sg / η + 1 with hCs0
  set CF : ℝ := 2 * J * l₀ * A * |v0| with hCF
  refine ⟨Cs0 + CF, 12 * J * l₀, by positivity, fun r hr T hT x hx => ?_⟩
  obtain ⟨χ, R, hχm, hRm, hfacts⟩ := hfam T
  obtain ⟨I', hImin, hIs⟩ := level_count (r := (r:ℝ)) (a := 12 * J * l₀) (by positivity) hr
  obtain ⟨τ, hτ, Bad, hBad, hpath⟩ := join_films hcρ χ R hχm hRm hC hl₀1 hα hfacts hd₀ hcon hη
    hJ1 hJa hJb hSb hImin hIs hT x hx
  obtain ⟨-, hτhi⟩ := tau_bounds (hImin I' (by omega)) hIs
  have h2I : (2:ℝ) ^ (I' + 1) ≤ r := by
    have h1 := hImin I' (by omega)
    have h2 : (2:ℝ) ≤ 12 * J * l₀ := by nlinarith
    have h3 : (0:ℝ) < 2 ^ I' := by positivity
    rw [pow_succ]
    nlinarith
  have hcost : (τ:ℝ) * v0 ≤ CF * Mr P N B v0 T r :=
    cost_real (τ := τ) (v0 := v0) (I := I' + 1) (K := Kh P N B v0 T) (r := r)
      (by positivity) (by linarith) hA (le_max_left _ _) (NNReal.coe_nonneg _)
      ((le_of_eq hτ).trans hτhi) h2I (by exact_mod_cast hAb (I' + 1))
  refine film_transfer hcρ hg htape hη hBad
    (fun n b => ∃ q : ℤ, passage n b 0 r x 0 = ↑q ∧
      (r:ℝ) * v0 - (Cs0 + CF) * Mr P N B v0 T r ≤ q) (fun f hf hb => ?_)
  obtain ⟨q, hq, hqv⟩ := hpath f hf hb
  have hne : passage (frames f) f.val.2 0 r x 0 ≠ ⊥ :=
    ne_bot_of_le_ne_bot WithBot.coe_ne_bot hq
  obtain ⟨q', hq'⟩ := WithBot.ne_bot_iff_exists.mp hne
  refine ⟨q', hq'.symm, ?_⟩
  have hqq : (q:ℝ) ≤ q' := by
    rw [← hq'] at hq; exact_mod_cast hq
  have e1 : ((r:ℝ) - τ) * v0 = r * v0 - τ * v0 := by ring
  have e2 : (Cs0 + CF) * Mr P N B v0 T r = Cs0 * Mr P N B v0 T r + CF * Mr P N B v0 T r := by ring
  rw [e1] at hqv
  rw [e2]
  linarith

end TetrominoDeposition.Cell.Edge
