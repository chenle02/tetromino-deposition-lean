/-
Le Chen. Two slopes for one mean displacement, for L:mix-bins, upper bound. The book takes the
extreme best paths at the slope that minimizes a(p) - p w. Here p is the best point of a
finite grid and the two best paths are those at the neighbours of p, so no derivative of the
mean is needed. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Bins.Tilts
public import TetrominoDeposition.Mix.Bins.Picks
public import TetrominoDeposition.Mix.TiltedTarget
public import TetrominoDeposition.Cell.DirectionExp

@[expose] public section

open MeasureTheory ProbabilityTheory Set

noncomputable section

namespace TetrominoDeposition.Mix.Bins

open Ages Graphical Cell PathMotion
open Ages (Diagram)
open Shells.Dual (phi)
open PathCost (pieceRecord pieceRecord_meas)

universe v

section Moment

variable {S : Type*} [MeasurableSpace S]

/-- The pick of the first piece at the output 0. -/
def first (X : Diagram S) (h u : ℝ) (ω : S) : ℝ × ℤ := tiltPick X h u 0 (pieceRecord X 0 h ω)

/-- Its displacement and its cost, in units of A² and A. -/
def disp (X : Diagram S) (h A u : ℝ) (ω : S) : ℝ := ((first X h u ω).2 : ℝ) / A ^ 2
def fee (X : Diagram S) (h A u : ℝ) (ω : S) : ℝ := pickCost X h u (first X h u ω) / A

lemma first_meas (X : Diagram S) (h u : ℝ) : Measurable (first X h u) :=
  (tiltPick_meas X h u 0).comp (pieceRecord_meas 0 h)

lemma offset_meas (B : ℝ) : Measurable fun p : ℝ × ℤ => (p.2 : ℝ) / B :=
  ((measurable_of_countable fun i : ℤ => (i:ℝ)).comp measurable_snd).div_const B

lemma disp_meas (X : Diagram S) (h A u : ℝ) : Measurable (disp X h A u) :=
  (offset_meas (A ^ 2)).comp (first_meas X h u)

lemma fee_meas (X : Diagram S) (h A u : ℝ) : Measurable (fee X h A u) :=
  ((pickCost_meas X h u).comp (first_meas X h u)).div_const A

variable {X : Diagram S} {h A : ℝ}

/-- The pick at the slope u, valued at the slope u'. -/
lemma first_best (hh : 0 ≤ h) (hA : 0 < A) (p p' : ℝ) : ∀ᵐ ω ∂X.law,
    p' * disp X h A (p / A) ω - fee X h A (p / A) ω ≤
      p' * disp X h A (p' / A) ω - fee X h A (p' / A) ω := by
  filter_upwards [search_event X.clocks.1] with ω hω
  obtain ⟨cs, q, hr, hc⟩ := tiltPick_runs hω.1 hω.2 le_rfl hh (p / A) 0
  have h1 := tiltPick_best hω.1 hω.2 le_rfl hh (p' / A) hr
  rw [hc] at h1
  have h2 := div_le_div_of_nonneg_right h1 hA.le
  have e (u : ℝ) (P : ℝ × ℤ) (c : ℝ) : (p' / A * (P.2 : ℝ) - c) / A =
      p' * ((P.2 : ℝ) / A ^ 2) - c / A := by
    field_simp
  simp only [Int.cast_zero, zero_add, sub_zero] at h2
  rw [e (p / A), e (p' / A)] at h2
  exact h2

/-- The tilted value of the pick is the centred score. -/
lemma first_score (hA : 0 < A) (p : ℝ) : ∀ᵐ ω ∂X.law,
    p * disp X h A (p / A) ω - fee X h A (p / A) ω =
      (X.score 0 h (p / A) 0 ω - h * X.speed 0) / A := by
  filter_upwards [search_event X.clocks.1] with ω hω
  have h1 : first X h (p / A) ω =
      scores (X.N ω) (marks (X.B ω)) 0 (X.slab 0 h) .output (p / A / X.d) :=
    tiltPick_piece hω.1 hω.2 0 h (p / A) 0
  have h2 : X.score 0 h (p / A) 0 ω = X.d * (first X h (p / A) ω).1 - X.drift * h := by
    rw [h1]
    rfl
  rw [h2]
  unfold disp fee pickCost
  field_simp
  ring

end Moment

/-- Exponential moments of the picks, for all slopes |p| ≤ P at once. -/
theorem pick_moment (HT : UniformCostTilted.{v}) {P : ℝ} (hP : 0 ≤ P) {m : ℕ} (hm : 1 ≤ m) :
    ∃ θ A₀ t₁ : ℝ, 0 < θ ∧ 0 < A₀ ∧ 1 ≤ t₁ ∧
      ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (r A p : ℝ), t₁ ≤ r → IsScale X r A →
        |p| ≤ P →
          let Y := fun ω => |disp X (m * r) A (p / A) ω| + |fee X (m * r) A (p / A) ω|
          Integrable (fun ω => Real.exp (θ * Y ω)) X.law ∧
            ∫ ω, Real.exp (θ * Y ω) ∂X.law ≤ A₀ := by
  obtain ⟨U, V, t₁, hU, hV, ht₁, H⟩ := HT P hP
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  set L := (P + 2) * (U + V) * (m + 1) with hL
  have hL0 : 0 < L := by positivity
  refine ⟨1 / 2 / L, 2 + Real.exp 1 + 1, t₁, by positivity, by positivity, ht₁, ?_⟩
  intro S _ X r A p hr hA hp Y
  have hA0 : 0 < A := one_pos.trans_le hA.1
  have hr0 : 0 < r := by linarith
  have hh : 0 ≤ (m:ℝ) * r := by positivity
  have mY : Measurable Y := (continuous_abs.measurable.comp (disp_meas X _ A _)).add
    (continuous_abs.measurable.comp (fee_meas X _ A _))
  have hY (ω : S) : 0 ≤ Y ω := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have tail : ∀ z : ℝ, 1 ≤ z → X.law.real {ω | z < Y ω / L} ≤ 2 * Real.exp (-(1 * z)) := by
    intro z hz
    obtain ⟨h1, h2⟩ := H S X r A 0 z m hr hA le_rfl hz hm1
    have h1 := h1 1 0 le_rfl
    have h2 := h2 0
    refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae
      (t := (paysTilted X 0 r A 0 1 P (U * (1 + Real.log 1)) z m)ᶜ ∪
        (reachesTilted X 0 r A P V z m 0)ᶜ) ?_)).trans
      ((measureReal_union_le _ _).trans (by rw [one_mul]; linarith))
    filter_upwards [search_event X.clocks.1] with ω hω hlt
    by_contra hbad
    rw [mem_union, not_or, notMem_compl_iff, notMem_compl_iff] at hbad
    refine absurd hlt (not_lt.2 ?_)
    obtain ⟨cs, q, hrun, hc⟩ := tiltPick_runs hω.1 hω.2 le_rfl hh (p / A) 0
    have h3 := (hbad.1 cs _ 0 q hrun (by simp; positivity) p hp).1
    obtain ⟨cs', x', q', hrun', h4⟩ := hbad.2 p hp
    have h5 := tiltPick_best hω.1 hω.2 le_rfl hh (p / A) hrun'
    rw [hc] at h3
    set D := ((tiltPick X (m * r) (p / A) 0 (pieceRecord X 0 (m * r) ω)).2 : ℝ) with hD
    set c := pickCost X (m * r) (p / A) (tiltPick X (m * r) (p / A) 0
      (pieceRecord X 0 (m * r) ω)) with hcdef
    simp only [Int.cast_zero, zero_add, sub_zero, Real.log_one, add_zero, mul_one] at h3 h4 h5
    rw [← hD] at h3
    have h6 := div_le_div_of_nonneg_right h5 hA0.le
    have e1 (x k : ℝ) : (p / A * x - k) / A = p * x / A ^ 2 - k / A := by field_simp
    rw [e1, e1] at h6
    set B := (U + V) * (m + z) with hB
    have hz0 : 0 ≤ (m:ℝ) + z := by positivity
    have hBU : U * (m + z) + V * (m + z) = B := by rw [hB]; ring
    have hUz : 0 ≤ U * (m + z) := by positivity
    have hVz : 0 ≤ V * (m + z) := by positivity
    have a1 : |D| / A ^ 2 ≤ B := by linarith
    have a2 : |p * D / A ^ 2| ≤ P * B := by
      rw [abs_div, abs_mul, abs_of_pos (show 0 < A ^ 2 by positivity), mul_div_assoc]
      exact mul_le_mul hp a1 (by positivity) hP
    have a3 : |c / A| ≤ P * B + B := by
      have h7 := abs_le.1 a2
      have h8 : 0 ≤ |D| / A ^ 2 := by positivity
      rw [abs_le]
      constructor <;> linarith
    have a4 : Y ω ≤ (P + 2) * B := by
      have h9 : Y ω = |D / A ^ 2| + |c / A| := rfl
      rw [h9, abs_div D, abs_of_pos (show 0 < A ^ 2 by positivity)]
      linarith
    rw [div_le_iff₀ hL0]
    refine a4.trans ?_
    have a5 : (m:ℝ) + z ≤ (m + 1) * z := by nlinarith
    have a6 := mul_le_mul_of_nonneg_left a5 (show 0 ≤ (P + 2) * (U + V) by positivity)
    rw [hB, hL]
    linarith
  obtain ⟨i₁, i₂⟩ := Cell.Direction.exp_moment two_pos one_pos (mY.div_const L).aemeasurable
    (fun ω => div_nonneg (hY ω) hL0.le) tail
  have e : (fun ω => Real.exp (1 / 2 * (Y ω / L))) = fun ω => Real.exp (1 / 2 / L * Y ω) := by
    funext ω
    congr 1
    ring
  rw [e] at i₁ i₂
  exact ⟨i₁, i₂⟩

/-- A mixture of the two sides has the mean x. -/
lemma mixture {a b x : ℝ} (h₁ : a ≤ x) (h₂ : x ≤ b) :
    ∃ l : ℝ, 0 ≤ l ∧ l ≤ 1 ∧ l * b + (1 - l) * a = x := by
  rcases h₁.eq_or_lt with rfl | h
  · exact ⟨0, le_rfl, zero_le_one, by ring⟩
  · have h3 : 0 < b - a := by linarith
    refine ⟨(x - a) / (b - a), div_nonneg (by linarith) h3.le,
      (div_le_one h3).2 (by linarith), ?_⟩
    field_simp
    ring

/-- The grid point that minimizes G is inside, when G is larger at the two ends than at 0. -/
lemma grid_min {n : ℕ} (G : ℤ → ℝ) (h₁ : G 0 < G n) (h₂ : G 0 < G (-n)) :
    ∃ k : ℤ, -(n:ℤ) < k ∧ k < n ∧ G k ≤ G (k+1) ∧ G k ≤ G (k-1) := by
  obtain ⟨k, hk, hmin⟩ := Finset.exists_min_image (Finset.Icc (-(n:ℤ)) n) G
    ⟨0, Finset.mem_Icc.2 ⟨by simp, by simp⟩⟩
  have h0 := hmin 0 (Finset.mem_Icc.2 ⟨by simp, by simp⟩)
  rw [Finset.mem_Icc] at hk
  have a1 : k ≠ n := fun h => by rw [h] at h0; linarith
  have a2 : k ≠ -n := fun h => by rw [h] at h0; linarith
  have a3 : k < n := lt_of_le_of_ne hk.2 a1
  have a4 : -(n:ℤ) < k := lt_of_le_of_ne hk.1 a2.symm
  exact ⟨k, a4, a3, hmin _ (Finset.mem_Icc.2 ⟨by omega, by omega⟩),
    hmin _ (Finset.mem_Icc.2 ⟨by omega, by omega⟩)⟩

/-- **Two slopes for one mean.** The number m of intervals of the block, the exponential moment and
the first length come before the diagram. The displacement w is in units of A² per interval. The
mixture of the two mean costs exceeds the dual cost by at most ξ A per interval. -/
theorem two_slopes (HS : UniformScale.{v}) (HP : UniformPowerRatio.{v})
    (HT : UniformCostTilted.{v}) (HM : UniformTiltedMean.{v}) {Q ξ : ℝ} (hQ : 1 ≤ Q)
    (hξ : 0 < ξ) : ∃ (m : ℕ) (θ A₀ r₀ : ℝ), 1 ≤ m ∧ 0 < θ ∧ 0 < A₀ ∧ 1 ≤ r₀ ∧
      ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (r A w : ℝ), r₀ ≤ r → IsScale X r A →
        |w| ≤ Q → ∃ (l : ℝ) (p : Bool → ℝ), 0 ≤ l ∧ l ≤ 1 ∧
          (∀ i, let Y := fun ω => |disp X (m * r) A (p i / A) ω| + |fee X (m * r) A (p i / A) ω|
            Integrable (fun ω => Real.exp (θ * Y ω)) X.law ∧
              ∫ ω, Real.exp (θ * Y ω) ∂X.law ≤ A₀) ∧
          l * (∫ ω, disp X (m * r) A (p true / A) ω ∂X.law) +
            (1 - l) * (∫ ω, disp X (m * r) A (p false / A) ω ∂X.law) = m * w ∧
          l * (∫ ω, fee X (m * r) A (p true / A) ω ∂X.law) +
            (1 - l) * (∫ ω, fee X (m * r) A (p false / A) ω ∂X.law) ≤
              m * (r * phi X.speed (w * A ^ 2 / r) / A) + ξ * m := by
  obtain ⟨P₀, r₁, hP₀, hr₁, hgrow⟩ := growth HS HP (Q := Q + 1) (by linarith)
  set ε := min (ξ / 2) (1 / 2) with hε
  have hε0 : 0 < ε := lt_min (half_pos hξ) (by norm_num)
  have hε1 : ε ≤ 1 / 2 := min_le_right _ _
  have hε2 : ε ≤ ξ / 2 := min_le_left _ _
  obtain ⟨_, _, m, r₂, -, -, -, hm, -, hr₂, hmean⟩ := HM P₀ ε hP₀ hε0 (by linarith)
  obtain ⟨θ, A₀, r₃, hθ, hA₀, hr₃, hmom⟩ := pick_moment HT (zero_le_one.trans hP₀) hm
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0:ℝ) < m := by linarith
  -- the step of the grid
  set M₁ := A₀ / θ with hM₁
  have hM0 : 0 < M₁ := by positivity
  obtain ⟨n, hn⟩ := exists_nat_ge (max 1 (P₀ * (6 * M₁) / ξ))
  have hn1 : (1:ℝ) ≤ n := (le_max_left _ _).trans hn
  have hn0 : (0:ℝ) < n := by linarith
  set δ := P₀ / n with hδ
  have hδ0 : 0 < δ := by positivity
  have hnδ : (n:ℝ) * δ = P₀ := by rw [hδ]; field_simp
  have hδM : 3 * δ * M₁ ≤ ξ / 2 := by
    have h1 := (div_le_iff₀ hξ).1 ((le_max_right _ _).trans hn)
    have h2 : 3 * δ * M₁ = P₀ * (6 * M₁) / (2 * n) := by
      rw [hδ]
      ring
    rw [h2, div_le_iff₀ (by positivity)]
    linarith
  refine ⟨m, θ, A₀, max r₁ (max (r₂ m) r₃), hm, hθ, hA₀, hr₁.trans (le_max_left _ _), ?_⟩
  intro S _ X r A w hr hA hw
  have b₁ : r₁ ≤ r := (le_max_left _ _).trans hr
  have b₂ : r₂ m ≤ r := ((le_max_left _ _).trans (le_max_right _ _)).trans hr
  have b₃ : r₃ ≤ r := ((le_max_right _ _).trans (le_max_right _ _)).trans hr
  have hsl := hgrow S X r A b₁ hA
  have hA0 := hsl.A_pos
  have hr0 := hsl.r_pos
  have hh : 0 ≤ (m:ℝ) * r := by positivity
  let D : ℝ → S → ℝ := fun p => disp X (m * r) A (p / A)
  let C : ℝ → S → ℝ := fun p => fee X (m * r) A (p / A)
  -- moments at the slopes of the grid
  have hint : ∀ p, |p| ≤ P₀ → Integrable (D p) X.law ∧ Integrable (C p) X.law ∧
      ∫ ω, |D p ω| ∂X.law ≤ M₁ := by
    intro p hp
    obtain ⟨i₁, i₂⟩ := hmom S X r A p b₃ hA hp
    have key (Z : S → ℝ) (hZ : Measurable Z) (h : ∀ ω, |Z ω| ≤ |D p ω| + |C p ω|) :
        Integrable Z X.law ∧ ∫ ω, |Z ω| ∂X.law ≤ M₁ := by
      have h1 (ω : S) : |Z ω| ≤ 1 / θ * Real.exp (θ * (|D p ω| + |C p ω|)) := by
        rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hθ]
        have h2 := Real.add_one_le_exp (θ * (|D p ω| + |C p ω|))
        have h3 := mul_le_mul_of_nonneg_left (h ω) hθ.le
        linarith
      have h4 : Integrable Z X.law := (i₁.const_mul (1 / θ)).mono' hZ.aestronglyMeasurable
        (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact h1 ω)
      refine ⟨h4, (integral_mono h4.abs (i₁.const_mul (1 / θ)) h1).trans ?_⟩
      rw [integral_const_mul]
      refine (mul_le_mul_of_nonneg_left i₂ (by positivity)).trans (le_of_eq ?_)
      rw [hM₁]
      ring
    have k₁ := key (D p) (disp_meas X _ A _) fun ω => le_add_of_nonneg_right (abs_nonneg _)
    have k₂ := key (C p) (fee_meas X _ A _) fun ω => le_add_of_nonneg_left (abs_nonneg _)
    exact ⟨k₁.1, k₂.1, k₁.2⟩
  -- the mean of the tilted value
  let a : ℝ → ℝ := fun p => (p * ∫ ω, D p ω ∂X.law) - ∫ ω, C p ω ∂X.law
  have hval : ∀ p, |p| ≤ P₀ → m * (gainOf X r A p - ε) ≤ a p ∧ a p ≤ m * gainOf X r A p := by
    intro p hp
    obtain ⟨⟨_, h1, h2, _⟩, -⟩ := hmean S X m r A p le_rfl b₂ hA hp
    obtain ⟨iD, iC, _⟩ := hint p hp
    have h3 : a p = m * ((∫ ω, (X.score 0 (m * r) (p / A) 0 ω - m * r * X.speed 0) ∂X.law) /
        (m * A)) := by
      have h4 : a p = ∫ ω, (p * D p ω - C p ω) ∂X.law := by
        rw [integral_sub (iD.const_mul p) iC, integral_const_mul]
      rw [h4, integral_congr_ae (first_score hA0 p), integral_div]
      field_simp
    rw [h3]
    change 0 ≤ gainOf X r A p - _ at h1
    change gainOf X r A p - _ ≤ ε at h2
    exact ⟨mul_le_mul_of_nonneg_left (by linarith) hm0.le,
      mul_le_mul_of_nonneg_left (by linarith) hm0.le⟩
  -- the pick at p, valued at p'
  have hbest : ∀ p p', |p| ≤ P₀ → |p'| ≤ P₀ →
      (p' * ∫ ω, D p ω ∂X.law) - ∫ ω, C p ω ∂X.law ≤ a p' := by
    intro p p' hp hp'
    obtain ⟨i₁, i₂, _⟩ := hint p hp
    obtain ⟨i₃, i₄, _⟩ := hint p' hp'
    have h1 := integral_mono_ae ((i₁.const_mul p').sub i₂) ((i₃.const_mul p').sub i₄)
      (first_best (X := X) hh hA0 p p')
    simp only [Pi.sub_apply] at h1
    rwa [integral_sub (i₁.const_mul p') i₂, integral_sub (i₃.const_mul p') i₄,
      integral_const_mul, integral_const_mul] at h1
  -- the best point of the grid
  let G : ℤ → ℝ := fun k => a (k * δ) - k * δ * (m * w)
  have hG0 : G 0 ≤ 0 := by
    have h1 := (hval 0 (by rw [abs_zero]; linarith)).2
    rw [gain_zero, mul_zero] at h1
    simpa [G] using h1
  have hw' := abs_le.1 hw
  have hend : ∀ s : ℝ, |s| = P₀ → 0 < a s - s * (m * w) := by
    intro s hs
    have h1 := (hval s hs.le).1
    have h2 := hsl.grow.trans (hsl.mono P₀ s (by rw [hs, abs_of_pos (by linarith)]))
    have h3 : s * w ≤ P₀ * Q := (le_abs_self _).trans <| by
      rw [abs_mul, hs]
      exact mul_le_mul_of_nonneg_left hw (by linarith)
    have h4 : 0 < m * (gainOf X r A s - ε - s * w) := mul_pos hm0 (by linarith)
    linarith
  obtain ⟨k, hk₁, hk₂, hk₃, hk₄⟩ := grid_min (n := n) G
    (hG0.trans_lt (by
      have := hend ((n:ℤ) * δ) (by rw [Int.cast_natCast, hnδ, abs_of_pos (by linarith)])
      exact this))
    (hG0.trans_lt (by
      have := hend (((-n : ℤ):ℝ) * δ) (by
        rw [Int.cast_neg, Int.cast_natCast, neg_mul, hnδ, abs_neg, abs_of_pos (by linarith)])
      exact this))
  have hrange : ∀ j : ℤ, |j| ≤ n → |(j:ℝ) * δ| ≤ P₀ := by
    intro j hj
    have h1 : |(j:ℝ)| ≤ n := by exact_mod_cast hj
    rw [abs_mul, abs_of_pos hδ0, ← hnδ]
    exact mul_le_mul_of_nonneg_right h1 hδ0.le
  set p := (k:ℝ) * δ with hp
  have q₀ : |p| ≤ P₀ := hrange k (abs_le.2 ⟨by omega, by omega⟩)
  have e₁ : ((k+1 : ℤ):ℝ) * δ = p + δ := by rw [hp]; push_cast; ring
  have e₂ : ((k-1 : ℤ):ℝ) * δ = p - δ := by rw [hp]; push_cast; ring
  have q₁ : |p + δ| ≤ P₀ := by rw [← e₁]; exact hrange _ (abs_le.2 ⟨by omega, by omega⟩)
  have q₂ : |p - δ| ≤ P₀ := by rw [← e₂]; exact hrange _ (abs_le.2 ⟨by omega, by omega⟩)
  simp only [G, e₁, e₂, ← hp] at hk₃ hk₄
  set D₁ := ∫ ω, D (p + δ) ω ∂X.law with hD₁
  set D₂ := ∫ ω, D (p - δ) ω ∂X.law with hD₂
  set D₀ := ∫ ω, D p ω ∂X.law with hD₀
  set C₁ := ∫ ω, C (p + δ) ω ∂X.law with hC₁
  set C₂ := ∫ ω, C (p - δ) ω ∂X.law with hC₂
  have v₁ : a (p + δ) = (p + δ) * D₁ - C₁ := rfl
  have v₂ : a (p - δ) = (p - δ) * D₂ - C₂ := rfl
  have v₀ : a p = p * D₀ - ∫ ω, C p ω ∂X.law := rfl
  have big : m * w ≤ D₁ := by
    have h1 := hbest (p + δ) p q₁ q₀
    change p * D₁ - C₁ ≤ a p at h1
    have h2 : δ * (m * w) ≤ δ * D₁ := by linarith
    exact le_of_mul_le_mul_left h2 hδ0
  have small : D₂ ≤ m * w := by
    have h1 := hbest (p - δ) p q₂ q₀
    change p * D₂ - C₂ ≤ a p at h1
    have h2 : δ * D₂ ≤ δ * (m * w) := by linarith
    exact le_of_mul_le_mul_left h2 hδ0
  obtain ⟨l, hl₀, hl₁, hl⟩ := mixture small big
  have absD : ∀ s, |s| ≤ P₀ → |∫ ω, D s ω ∂X.law| ≤ M₁ := fun s hs =>
    abs_integral_le_integral_abs.trans (hint s hs).2.2
  have m₀ := abs_le.1 (absD p q₀)
  have m₁ := abs_le.1 (absD _ q₁)
  have m₂ := abs_le.1 (absD _ q₂)
  refine ⟨l, fun i => if i then p + δ else p - δ, hl₀, hl₁, fun i => ?_, hl, ?_⟩
  · cases i
    · exact hmom S X r A _ b₃ hA q₂
    · exact hmom S X r A _ b₃ hA q₁
  change l * C₁ + (1 - l) * C₂ ≤ _
  -- the two costs against the value at p
  have c₁ : C₁ ≤ (p + δ) * D₁ - a p - δ * D₀ := by
    have h1 := hbest p (p + δ) q₀ q₁
    change (p + δ) * D₀ - _ ≤ _ at h1
    linarith
  have c₂ : C₂ ≤ (p - δ) * D₂ - a p + δ * D₀ := by
    have h1 := hbest p (p - δ) q₀ q₂
    change (p - δ) * D₀ - _ ≤ _ at h1
    linarith
  have hl2 : 0 ≤ 1 - l := by linarith
  have c₁' : C₁ ≤ p * D₁ - a p + δ * (2 * M₁) := by
    have := mul_le_mul_of_nonneg_left (show D₁ - D₀ ≤ 2 * M₁ by linarith) hδ0.le
    linarith
  have c₂' : C₂ ≤ p * D₂ - a p + δ * (2 * M₁) := by
    have := mul_le_mul_of_nonneg_left (show D₀ - D₂ ≤ 2 * M₁ by linarith) hδ0.le
    linarith
  have s₁ := mul_le_mul_of_nonneg_left c₁' hl₀
  have s₂ := mul_le_mul_of_nonneg_left c₂' hl2
  have s₃ : l * C₁ + (1 - l) * C₂ ≤ p * (m * w) - a p + δ * (2 * M₁) := by
    rw [← hl]
    linarith
  have s₄ := (hval p q₀).1
  have s₅ : p * w - gainOf X r A p ≤ r * phi X.speed (w * A ^ 2 / r) / A :=
    (le_div_iff₀ hA0).2 (hsl.le_phi (hw.trans (by linarith)) p)
  have s₆ := mul_le_mul_of_nonneg_left s₅ hm0.le
  have s₇ := mul_le_mul_of_nonneg_left hε2 hm0.le
  have s₈ : ξ / 2 ≤ m * (ξ / 2) := le_mul_of_one_le_left (half_pos hξ).le hm1
  have s₉ : 0 ≤ δ * M₁ := by positivity
  linarith

end TetrominoDeposition.Mix.Bins
