/-
Le Chen. The edge chord, module 2: the sizes X_r, Y_r, K(T), M_r of E:power-edge-size, in
physical units, and finiteness of K(T). Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.Edge.Reduction
public import TetrominoDeposition.Cell.ConcentrationClosure
public import TetrominoDeposition.Cell.DeficitClosure
public import TetrominoDeposition.Cell.DurationChange
public import TetrominoDeposition.Cell.BiasScale

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Finset
open scoped NNReal Nat

namespace TetrominoDeposition.Cell.Edge

open Graphical

/-- The moment exponent p = 80 and the growth exponent a = 1/16 of E:power-edge-size. -/
def pe : ℕ := 80
def ae : ℝ := 1 / 16

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}

/-- The flat score f_t(y) = G_t(0,y) at output y over duration t. -/
def flat (N : Ω → Counts) (B : Ω → Bits) (t : Time) (y : ℤ) : Ω → ℝ :=
  scoreFromZero N (marks ∘ B) .output 0 y t

/-- The sites |y| ≤ ⌊t⌋. The outward reaches are Poisson with mean αt ≤ t, so a path can
leave this window; the proof pays for that event (`reach_tail`, `reachBad_le` in MomentTools). -/
def sites (t : Time) : Finset ℤ := Finset.Icc (-(⌊(t:ℝ)⌋₊ : ℤ)) (⌊(t:ℝ)⌋₊ : ℤ)

lemma zero_mem_sites (t : Time) : (0 : ℤ) ∈ sites t := by
  simp [sites]

lemma card_sites (t : Time) : ((sites t).card : ℝ) ≤ 2 * (t:ℝ) + 1 := by
  have hf : (⌊(t:ℝ)⌋₊ : ℝ) ≤ t := Nat.floor_le t.2
  simp only [sites, Int.card_Icc]
  have : (⌊(t:ℝ)⌋₊ : ℤ) + 1 - -(⌊(t:ℝ)⌋₊ : ℤ) = 2 * (⌊(t:ℝ)⌋₊ : ℤ) + 1 := by ring
  have h2 : (2 * (⌊(t:ℝ)⌋₊ : ℤ) + 1).toNat = 2 * ⌊(t:ℝ)⌋₊ + 1 := by omega
  rw [this, h2]; push_cast; linarith

/-- X_t = max over |y| ≤ ⌊t⌋ of (f_t(y) − t v)₊. -/
def Xr (N : Ω → Counts) (B : Ω → Bits) (v : ℝ) (t : Time) (ω : Ω) : ℝ :=
  (sites t).sup' ⟨0, zero_mem_sites t⟩ fun y => max (flat N B t y ω - t * v) 0

/-- Y_t = (t v − f_t(0))₊. -/
def Yr (N : Ω → Counts) (B : Ω → Bits) (v : ℝ) (t : Time) (ω : Ω) : ℝ :=
  max (t * v - flat N B t 0 ω) 0

/-- The p-norm with p = 80. -/
def pnorm (P : Measure Ω) (X : Ω → ℝ) : ℝ := (∫ ω, |X ω| ^ pe ∂P) ^ (1 / (pe:ℝ))

/-- The profile l ↦ l^{−a} max(‖X_l‖_p, ‖Y_l‖_p). -/
def sizeAt (P : Measure Ω) (N : Ω → Counts) (B : Ω → Bits) (v l : ℝ) : ℝ :=
  l ^ (-ae) * max (pnorm P (Xr N B v l.toNNReal)) (pnorm P (Yr N B v l.toNNReal))

/-- K(T) = 1 ∨ sup over 1 ≤ l ≤ T of the profile. -/
def Kh (P : Measure Ω) (N : Ω → Counts) (B : Ω → Bits) (v T : ℝ) : ℝ :=
  max 1 (sSup (sizeAt P N B v '' Icc 1 T))

/-- M_r = K(T) r^a. -/
def Mr (P : Measure Ω) (N : Ω → Counts) (B : Ω → Bits) (v T r : ℝ) : ℝ :=
  Kh P N B v T * r ^ ae

omit [MeasurableSpace Ω] in
lemma Xr_nonneg (v : ℝ) (t : Time) (ω : Ω) : 0 ≤ Xr N B v t ω :=
  le_trans (le_max_right _ _) (Finset.le_sup' (fun y => max (flat N B t y ω - t * v) 0)
    (zero_mem_sites t))

omit [MeasurableSpace Ω] in
lemma Yr_nonneg (v : ℝ) (t : Time) (ω : Ω) : 0 ≤ Yr N B v t ω := le_max_right _ _

/-- A real power p bounded by the two exponentials. -/
lemma abs_pow_le_exp {θ x : ℝ} (hθ : 0 < θ) (n : ℕ) :
    |x| ^ n ≤ n ! / θ ^ n * (Real.exp (θ * x) + Real.exp (-θ * x)) := by
  have h1 := Real.pow_div_factorial_le_exp _ (mul_nonneg hθ.le (abs_nonneg x)) n
  have h2 : Real.exp (θ * |x|) ≤ Real.exp (θ * x) + Real.exp (-θ * x) := by
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h]; linarith [Real.exp_pos (-θ * x)]
    · rw [abs_of_nonpos h]; have : θ * -x = -θ * x := by ring
      rw [this]; linarith [Real.exp_pos (θ * x)]
  have hf : (0:ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
  have hθn : 0 < θ ^ n := pow_pos hθ n
  rw [mul_pow] at h1
  calc |x| ^ n = n ! / θ ^ n * (θ ^ n * |x| ^ n / n !) := by field_simp
    _ ≤ n ! / θ ^ n * Real.exp (θ * |x|) := by gcongr
    _ ≤ _ := by gcongr

/-- |a + b|^n ≤ 2^n (|a|^n + |b|^n). -/
lemma abs_add_pow_le (a b : ℝ) (n : ℕ) :
    |a + b| ^ n ≤ 2 ^ n * (|a| ^ n + |b| ^ n) := by
  have hm : |a + b| ≤ 2 * max |a| |b| := by
    have := abs_add_le a b; linarith [le_max_left |a| |b|, le_max_right |a| |b|]
  have hmax : max |a| |b| ^ n ≤ |a| ^ n + |b| ^ n := by
    rcases le_total |a| |b| with h | h
    · rw [max_eq_right h]; linarith [pow_nonneg (abs_nonneg a) n]
    · rw [max_eq_left h]; linarith [pow_nonneg (abs_nonneg b) n]
  calc |a + b| ^ n ≤ (2 * max |a| |b|) ^ n := by gcongr
    _ = 2 ^ n * max |a| |b| ^ n := by rw [mul_pow]
    _ ≤ _ := by gcongr

/-- A dominating integrable function for |f_t(y) − t v|^p, uniform in t ≤ T
and y: the exponential moments of E:power-score-mgf and the bias bound. -/
lemma flat_moment (hc : MarkedClocks α P N B) (hα : 0 < (α:ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, ∃ Cb : ℝ, ∀ (t : Time), (t:ℝ) ≤ T → ∀ y : ℤ,
      ∃ g : Ω → ℝ, Integrable g P ∧ (∫ ω, g ω ∂P) ≤ Cb ∧
        ∀ ω, |flat N B t y ω - t * velocity P N (marks ∘ B) 0| ^ pe ≤ g ω := by
  obtain ⟨C₁, hC₁, hdef'⟩ := scoreDeficit α hα 0 le_rfl
  have hdef := hdef' Ω P N B hc
  set D := gainBound α 0
  have hD : 1 ≤ D := gainBound_ge α le_rfl
  set θ : ℝ := 1 / (2 * D)
  have hθ : 0 < θ := by positivity
  refine ⟨C₁, hC₁.le, fun T => ?_⟩
  set c := C₁ * (1 + |T|)
  refine ⟨2 ^ pe * (pe ! / θ ^ pe * (2 * Real.exp (D ^ 2 * θ ^ 2 * |T|)) + c ^ pe),
    fun t ht y => ?_⟩
  have hconc := scoreConcentration α hα 0 le_rfl Ω P N B hc 0 (by simp) y t
  have hd := hdef 0 (by simp) y t
  dsimp only at hconc hd
  set m := ∫ ω, scoreFromZero N (marks ∘ B) .output 0 y t ω ∂P
  set V := velocity P N (marks ∘ B) 0
  obtain ⟨-, hd2, hd3⟩ := hd
  have hθle : |θ| ≤ 1 / (2 * D) := by rw [abs_of_pos hθ]
  have hθle' : |-θ| ≤ 1 / (2 * D) := by rw [abs_neg, abs_of_pos hθ]
  obtain ⟨-, -, hi₁, hb₁⟩ := hconc.1 θ hθle
  obtain ⟨-, -, hi₂, hb₂⟩ := hconc.1 (-θ) hθle'
  set Y := fun ω => scoreFromZero N (marks ∘ B) .output 0 y t ω - m
  -- the bias
  have hbias : |m - (t:ℝ) * V| ≤ c := by
    rw [abs_sub_comm, abs_of_nonneg hd2]
    calc (t:ℝ) * V - m ≤ C₁ * biasScale t := hd3
      _ ≤ C₁ * (1 + (t:ℝ)) := by gcongr; exact biasScale_le t
      _ ≤ c := by
        show C₁ * (1 + (t:ℝ)) ≤ C₁ * (1 + |T|)
        gcongr; exact ht.trans (le_abs_self T)
  set g := fun ω => 2 ^ pe * (pe ! / θ ^ pe *
    (Real.exp (θ * Y ω) + Real.exp (-θ * Y ω)) + c ^ pe)
  refine ⟨g, ?_, ?_, fun ω => ?_⟩
  · exact ((hi₁.add hi₂).const_mul _ |>.add (integrable_const _)).const_mul _
  · have he : ∀ s : ℝ, |s| ≤ |T| → Real.exp (D ^ 2 * θ ^ 2 * s) ≤
        Real.exp (D ^ 2 * θ ^ 2 * |T|) := fun s hs => by
      gcongr; exact (le_abs_self s).trans hs
    have hts : |(t:ℝ)| ≤ |T| := by
      rw [abs_of_nonneg t.coe_nonneg]; exact ht.trans (le_abs_self T)
    have hb₂' : (∫ ω, Real.exp (-θ * Y ω) ∂P) ≤ Real.exp (D ^ 2 * θ ^ 2 * |T|) := by
      rw [neg_sq] at hb₂; exact hb₂.trans (he _ hts)
    have hb₁' : (∫ ω, Real.exp (θ * Y ω) ∂P) ≤ Real.exp (D ^ 2 * θ ^ 2 * |T|) :=
      hb₁.trans (he _ hts)
    have hI : Integrable (fun ω => Real.exp (θ * Y ω) + Real.exp (-θ * Y ω)) P := hi₁.add hi₂
    have hI' : Integrable (fun ω => pe ! / θ ^ pe *
        (Real.exp (θ * Y ω) + Real.exp (-θ * Y ω))) P := hI.const_mul _
    simp only [g]
    rw [integral_const_mul, integral_add hI' (integrable_const _),
      integral_const_mul, integral_add hi₁ hi₂]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    gcongr
    linarith
  · have hsplit : flat N B t y ω - t * V = Y ω + (m - t * V) := by
      simp only [Y, flat]; ring
    rw [hsplit]
    refine (abs_add_pow_le _ _ _).trans ?_
    simp only [g]
    gcongr
    exact abs_pow_le_exp hθ pe

/-- Uniform p-th moments of X_t and Y_t for t ≤ T. -/
lemma size_moments (hc : MarkedClocks α P N B) (hα : 0 < (α:ℝ)) (T : ℝ) :
    ∃ Cx : ℝ, 0 ≤ Cx ∧ ∀ t : Time, (t:ℝ) ≤ T →
      (∫ ω, |Xr N B (velocity P N (marks ∘ B) 0) t ω| ^ pe ∂P) ≤ Cx ∧
      (∫ ω, |Yr N B (velocity P N (marks ∘ B) 0) t ω| ^ pe ∂P) ≤ Cx := by
  obtain ⟨-, -, hm⟩ := flat_moment hc hα
  obtain ⟨Cb, hCb⟩ := hm T
  set V := velocity P N (marks ∘ B) 0
  refine ⟨(2 * |T| + 1) * |Cb|, by positivity, fun t ht => ?_⟩
  choose g hgi hgb hgd using hCb t ht
  have hg0 : ∀ y ω, 0 ≤ g y ω := fun y ω => (pow_nonneg (abs_nonneg _) _).trans (hgd y ω)
  have hcard : ((sites t).card : ℝ) ≤ 2 * |T| + 1 := by
    have := card_sites t; have : (t:ℝ) ≤ |T| := ht.trans (le_abs_self T); linarith
  have hsum : (∫ ω, ∑ y ∈ sites t, g y ω ∂P) ≤ (2 * |T| + 1) * |Cb| := by
    rw [integral_finsetSum _ fun y _ => hgi y]
    calc ∑ y ∈ sites t, ∫ ω, g y ω ∂P ≤ ∑ _y ∈ sites t, |Cb| :=
          Finset.sum_le_sum fun y _ => (hgb y).trans (le_abs_self _)
      _ = (sites t).card * |Cb| := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by gcongr
  have hint : Integrable (fun ω => ∑ y ∈ sites t, g y ω) P := integrable_finsetSum _ fun y _ => hgi y
  constructor
  · refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => by positivity) hint
      (Filter.Eventually.of_forall fun ω => ?_)).trans hsum
    obtain ⟨y, hy, he⟩ := Finset.exists_mem_eq_sup' ⟨0, zero_mem_sites t⟩
      (fun y => max (flat N B t y ω - t * V) 0)
    have hx : |Xr N B V t ω| ≤ |flat N B t y ω - t * V| := by
      rw [abs_of_nonneg (Xr_nonneg V t ω)]
      simp only [Xr, he]
      exact max_le (le_abs_self _) (abs_nonneg _)
    calc |Xr N B V t ω| ^ pe ≤ |flat N B t y ω - t * V| ^ pe := by gcongr
      _ ≤ g y ω := hgd y ω
      _ ≤ _ := Finset.single_le_sum (fun y _ => hg0 y ω) hy
  · refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => by positivity) hint
      (Filter.Eventually.of_forall fun ω => ?_)).trans hsum
    have hy : |Yr N B V t ω| ≤ |flat N B t 0 ω - t * V| := by
      rw [abs_of_nonneg (Yr_nonneg V t ω), abs_sub_comm]
      exact max_le (le_abs_self _) (abs_nonneg _)
    calc |Yr N B V t ω| ^ pe ≤ |flat N B t 0 ω - t * V| ^ pe := by gcongr
      _ ≤ g 0 ω := hgd 0 ω
      _ ≤ _ := Finset.single_le_sum (fun y _ => hg0 y ω) (zero_mem_sites t)

/-- K(T) is finite: the profile is bounded on [1, T] (E:power-path-exp). -/
lemma size_bdd (hc : MarkedClocks α P N B) (hα : 0 < (α:ℝ)) (T : ℝ) :
    BddAbove (sizeAt P N B (velocity P N (marks ∘ B) 0) '' Icc 1 T) := by
  obtain ⟨Cx, hCx, h⟩ := size_moments hc hα T
  refine ⟨Cx ^ (1 / (pe:ℝ)), ?_⟩
  rintro _ ⟨l, ⟨hl1, hlT⟩, rfl⟩
  have hl0 : (0:ℝ) ≤ l := by linarith
  have ht : ((l.toNNReal : Time) : ℝ) ≤ T := by rw [Real.coe_toNNReal _ hl0]; exact hlT
  obtain ⟨hX, hY⟩ := h _ ht
  have hpow : l ^ (-ae) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hl1 (by norm_num [ae])
  have hn : ∀ X : Ω → ℝ, (∫ ω, |X ω| ^ pe ∂P) ≤ Cx → pnorm P X ≤ Cx ^ (1 / (pe:ℝ)) :=
    fun X hX => Real.rpow_le_rpow (integral_nonneg fun ω => by positivity) hX (by norm_num [pe])
  have hm : max (pnorm P (Xr N B _ l.toNNReal)) (pnorm P (Yr N B _ l.toNNReal)) ≤
      Cx ^ (1 / (pe:ℝ)) := max_le (hn _ hX) (hn _ hY)
  have hm0 : 0 ≤ max (pnorm P (Xr N B (velocity P N (marks ∘ B) 0) l.toNNReal))
      (pnorm P (Yr N B (velocity P N (marks ∘ B) 0) l.toNNReal)) :=
    le_max_of_le_left (Real.rpow_nonneg (integral_nonneg fun ω => by positivity) _)
  calc sizeAt P N B _ l = l ^ (-ae) * _ := rfl
    _ ≤ 1 * Cx ^ (1 / (pe:ℝ)) := mul_le_mul hpow hm hm0 zero_le_one
    _ = _ := one_mul _

end TetrominoDeposition.Cell.Edge
