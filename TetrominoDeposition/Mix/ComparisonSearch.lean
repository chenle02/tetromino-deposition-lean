/-
Le Chen. The search for a common start with two scales: W for the
displacement and b for the loss. At a fixed fraction W = b² (`Cell/TwoProfiles/Search/`, from
which the proofs are taken); in sticky units the loss of a physical path is measured by A/√α
and its displacement by A². Book, Chapter 19.
-/
module

public import TetrominoDeposition.Cell.TwoProfiles.Search.Search

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Real

namespace TetrominoDeposition.Mix.Comparison

open Graphical Cell Endgame Cell.TwoProfiles

universe u

/-- As `Cell.TwoProfiles.StepFacts`, with one scale W for the displacement and one scale b for
the loss. In sticky units W = A² and b = A/√α. -/
def WideFacts {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (N : Ω → Counts) (M : Ω → Bits)
    (F : Bool → Catalogue × ℝ → ℤ × ℤ) (s : Time) (v W b c C : ℝ) : Prop :=
  (∀ τ, Measurable (F τ)) ∧
  (∀ τ x x' θ, atCut s x = atCut s x' → F τ (x, θ) = F τ (x', θ)) ∧
  (∀ᵐ p ∂(P.prod coins), ∀ τ, (F τ (readStep N M 0 p)).2 ∈
    weightsAt (N p.1) (marks (M p.1)) 0 s (F τ (readStep N M 0 p)).1 0) ∧
  ∀ τ, Integrable (fun p => ((F τ (readStep N M 0 p)).1 : ℝ)) (P.prod coins) ∧
    c * W ≤ side τ * ∫ p, ((F τ (readStep N M 0 p)).1 : ℝ) ∂(P.prod coins) ∧
    Integrable (fun p => exp (c * (|((F τ (readStep N M 0 p)).1 : ℝ)| / W +
      max 0 ((s:ℝ) * v - (F τ (readStep N M 0 p)).2) / b))) (P.prod coins) ∧
    (∫ p, exp (c * (|((F τ (readStep N M 0 p)).1 : ℝ)| / W +
      max 0 ((s:ℝ) * v - (F τ (readStep N M 0 p)).2) / b)) ∂(P.prod coins)) ≤ C

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval}
  {F : Bool → Catalogue × ℝ → ℤ × ℤ} {s : Time} {v W b c C : ℝ}

/-- The displacement of a path in its own direction exceeds m/2 except at an
exponentially small cost, for m at most (c/2) j W. -/
lemma wide_displacement_tail (hm : MarkedClocks α P N M) (hc : 0 < c) (hC : 0 < C) (hW : 0 < W) (hb : 0 < b)
    (hF : WideFacts P N M F s v W b c C) {l : ℝ} (hl : 0 < l) (hla : l ≤ c / 2)
    (hlc : l ≤ c * c ^ 2 / (52 * C)) (g : ℤ × ℤ → ℝ) (τ : Bool) (j : ℕ) (y : ℤ) {m : ℝ}
    (hmj : m ≤ c / 2 * j * W) :
    (P.prod coins).real {p | side τ * ((onSpace (F τ) s g N M j y p).1 - y) ≤ m / 2} ≤
      exp (-(l * c / 4 * j)) := by
  obtain ⟨hFm, hloc, hr, hf⟩ := hF
  obtain ⟨hZ, hmean, hE, hEC⟩ := hf τ
  have hb2 : 0 < W := hW
  have hsq : side τ * side τ = 1 := by cases τ <;> simp [side]
  have habs : |side τ| = 1 := by cases τ <;> simp [side]
  let Y : Ω × (ℕ → ℝ) → ℝ := fun p => side τ / W * ((F τ (readStep N M 0 p)).1 : ℝ)
  have hYi : Integrable Y (P.prod coins) := hZ.const_mul _
  have hYa : ∀ p, |Y p| = |((F τ (readStep N M 0 p)).1 : ℝ)| / W := fun p => by
    simp only [Y]
    rw [abs_mul, abs_div, habs, abs_of_pos hb2]
    ring
  have hYm : c ≤ ∫ p, Y p ∂(P.prod coins) := by
    simp only [Y]
    rw [integral_const_mul, div_mul_eq_mul_div, le_div_iff₀ hb2]
    exact hmean
  have hle : ∀ p, exp (c * |Y p|) ≤ exp (c * (|((F τ (readStep N M 0 p)).1 : ℝ)| / W +
      max 0 ((s:ℝ) * v - (F τ (readStep N M 0 p)).2) / b)) := fun p => by
    rw [hYa]
    have : 0 ≤ max 0 ((s:ℝ) * v - (F τ (readStep N M 0 p)).2) / b := by positivity
    gcongr
    linarith
  have hYE : Integrable (fun p => exp (c * |Y p|)) (P.prod coins) :=
    hE.mono' ((hYi.abs.aemeasurable.const_mul c).exp.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]; exact hle p)
  obtain ⟨n1, n2⟩ := neg_exp_moment hc hc hC hYi hYm hYE
    ((integral_mono hYE hE hle).trans hEC) hl hla hlc
  set a : ℝ := -(l * (side τ / W)) with ha
  have hfun : (fun p => exp (-(l * Y p))) =
      fun p => exp ((fun zq : ℤ × ℤ => a * zq.1) (F τ (readStep N M 0 p))) := by
    funext p; simp only [Y, ha]; congr 1; ring
  have hr1 : 1 - l * c / 2 ≤ exp (-(l * c / 2)) := by
    linarith [add_one_le_exp (-(l * c / 2))]
  rw [hfun] at n1 n2
  have ht := path_tail (g := fun zq : ℤ × ℤ => a * zq.1) hm (hFm τ) (hloc τ)
    (hr.mono fun p h => h τ) n1 (n2.trans hr1) j y (-(l * m / (2 * W)))
  refine (measureReal_mono fun p hp => ?_).trans (ht.trans ?_)
  · have hp' : side τ * ((onSpace (F τ) s g N M j y p).1 - y) ≤ m / 2 := hp
    show -(l * m / (2 * W)) ≤ (onSpace (F τ) s (fun zq => a * zq.1) N M j y p).2
    have e1 : (onSpace (F τ) s (fun zq => a * zq.1) N M j y p).2 =
        a * ((onSpace (F τ) s (fun zq => a * zq.1) N M j y p).1 - y) := path_displacement ..
    have e2 : (onSpace (F τ) s (fun zq => a * zq.1) N M j y p).1 =
        (onSpace (F τ) s g N M j y p).1 := path_fst ..
    rw [e1, e2, ha]
    have h1 := mul_le_mul_of_nonneg_left hp' (show 0 ≤ l / W by positivity)
    have h2 : l / W * (m / 2) = l * m / (2 * W) := by field_simp
    have h3 : -(l * (side τ / W)) * ((onSpace (F τ) s g N M j y p).1 - y) =
      -(l / W * (side τ * ((onSpace (F τ) s g N M j y p).1 - y))) := by ring
    rw [h3]
    linarith
  · rw [neg_neg, ← exp_natCast_mul, ← exp_add]
    apply exp_le_exp.mpr
    have h1 : l * m / (2 * W) ≤ l * c / 4 * j := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hmj hl.le]
    linarith

/-- The accumulated shortfall exceeds (C+1)j with probability at most e^{-j}. -/
lemma wide_shortfall_tail (hm : MarkedClocks α P N M) (hc : 0 < c) (hC : 0 < C) (hW : 0 < W)
    (hF : WideFacts P N M F s v W b c C) (τ : Bool) (j : ℕ) (y : ℤ) :
    (P.prod coins).real
      {p | (C + 1) * j ≤ (onSpace (F τ) s (shortfall c b (s * v)) N M j y p).2} ≤
      exp (-(j:ℝ)) := by
  obtain ⟨hFm, hloc, hr, hf⟩ := hF
  obtain ⟨-, -, hE, hEC⟩ := hf τ
  have hle : ∀ p, exp (shortfall c b (s * v) (F τ (readStep N M 0 p))) ≤
      exp (c * (|((F τ (readStep N M 0 p)).1 : ℝ)| / W +
        max 0 ((s:ℝ) * v - (F τ (readStep N M 0 p)).2) / b)) := fun p => by
    unfold shortfall
    have : 0 ≤ |((F τ (readStep N M 0 p)).1 : ℝ)| / W := by positivity
    gcongr
    linarith
  have hmeas : Measurable (fun p : Ω × (ℕ → ℝ) =>
      exp (shortfall c b (s * v) (F τ (readStep N M 0 p)))) :=
    measurable_exp.comp ((measurable_of_countable (shortfall c b (s * v))).comp
      ((hFm τ).comp (cat_coin_preserving hm 0).measurable))
  have hi := hE.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun p => by
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]; exact hle p)
  refine (path_tail hm (hFm τ) (hloc τ) (hr.mono fun p h => h τ) hi
    ((integral_mono hi hE hle).trans hEC) j y ((C + 1) * j)).trans ?_
  have h1 : C ^ j ≤ exp (j * C) := by
    rw [exp_natCast_mul]
    exact pow_le_pow_left₀ hC.le (by linarith [add_one_le_exp C]) j
  calc exp (-((C + 1) * j)) * C ^ j ≤ exp (-((C + 1) * j)) * exp (j * C) := by gcongr
    _ = exp (-(j:ℝ)) := by rw [← exp_add]; congr 1; ring

/-- The rate depends only on the two constants of the choices. -/
lemma wide_attempt (hc : 0 < c) (hC : 0 < C) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval}
      {F : Bool → Catalogue × ℝ → ℤ × ℤ} {s : Time} {v W b : ℝ},
      MarkedClocks α P N M → 0 < W → 0 < b → WideFacts P N M F s v W b c C →
      ∀ m j : ℕ, (m:ℝ) ≤ c / 2 * j * W →
        (P.prod coins).real (hit F s v b c C N M m j)ᶜ ≤ 4 * exp (-(κ * j)) := by
  set l := min (c / 2) (c * c ^ 2 / (52 * C)) with hl
  have hl0 : 0 < l := lt_min (by positivity) (by positivity)
  refine ⟨min (l * c / 4) 1, lt_min (by positivity) one_pos, ?_⟩
  intro Ω _ P _ N M α F s v W b hm hW hb hF m j hmj
  set g := shortfall c b (s * v) with hg
  have hj : (0:ℝ) ≤ j := Nat.cast_nonneg j
  have d (τ : Bool) (y : ℤ) := (wide_displacement_tail hm hc hC hW hb hF hl0 (min_le_left _ _)
    (min_le_right _ _) g τ j y hmj).trans
    (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left (l * c / 4) 1) hj)))
  have q (τ : Bool) (y : ℤ) := (wide_shortfall_tail hm hc hC hW hF τ j y).trans
    (exp_le_exp.mpr (show -(j:ℝ) ≤ -(min (l * c / 4) 1 * j) by
      nlinarith [min_le_right (l * c / 4) 1]))
  have hsub : (hit F s v b c C N M m j)ᶜ ⊆
      (({p | side true * ((onSpace (F true) s g N M j 0 p).1 - (0:ℤ)) ≤ (m:ℝ) / 2} ∪
        {p | side false * ((onSpace (F false) s g N M j m p).1 - (m:ℤ)) ≤ (m:ℝ) / 2}) ∪
        {p | (C + 1) * j ≤ (onSpace (F true) s g N M j 0 p).2}) ∪
        {p | (C + 1) * j ≤ (onSpace (F false) s g N M j m p).2} := by
    intro p hp
    by_contra hn
    simp only [mem_union, not_or] at hn
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hn
    have h1' : (m:ℝ) / 2 < side true * ((onSpace (F true) s g N M j 0 p).1 - (0:ℤ)) :=
      lt_of_not_ge h1
    have h2' : (m:ℝ) / 2 < side false * ((onSpace (F false) s g N M j m p).1 - (m:ℤ)) :=
      lt_of_not_ge h2
    have h3' : (onSpace (F true) s g N M j 0 p).2 < (C + 1) * j := lt_of_not_ge h3
    have h4' : (onSpace (F false) s g N M j m p).2 < (C + 1) * j := lt_of_not_ge h4
    simp only [side, ite_true, Bool.false_eq_true, ite_false] at h1' h2'
    push_cast at h1' h2'
    refine hp ⟨?_, h3'.le, h4'.le⟩
    have : ((onSpace (F false) s g N M j m p).1 : ℝ) ≤ (onSpace (F true) s g N M j 0 p).1 := by
      linarith
    exact_mod_cast this
  have u1 := measureReal_union_le (μ := P.prod coins)
    (({p | side true * ((onSpace (F true) s g N M j 0 p).1 - (0:ℤ)) ≤ (m:ℝ) / 2} ∪
        {p | side false * ((onSpace (F false) s g N M j m p).1 - (m:ℤ)) ≤ (m:ℝ) / 2}) ∪
        {p | (C + 1) * j ≤ (onSpace (F true) s g N M j 0 p).2})
    {p | (C + 1) * j ≤ (onSpace (F false) s g N M j m p).2}
  have u2 := measureReal_union_le (μ := P.prod coins)
    ({p | side true * ((onSpace (F true) s g N M j 0 p).1 - (0:ℤ)) ≤ (m:ℝ) / 2} ∪
        {p | side false * ((onSpace (F false) s g N M j m p).1 - (m:ℤ)) ≤ (m:ℝ) / 2})
    {p | (C + 1) * j ≤ (onSpace (F true) s g N M j 0 p).2}
  have u3 := measureReal_union_le (μ := P.prod coins)
    {p | side true * ((onSpace (F true) s g N M j 0 p).1 - (0:ℤ)) ≤ (m:ℝ) / 2}
    {p | side false * ((onSpace (F false) s g N M j m p).1 - (m:ℤ)) ≤ (m:ℝ) / 2}
  have h0 := measureReal_mono (μ := P.prod coins) hsub
  linarith [d true 0, d false m, q true 0, q false m]

/-- The rate κ depends only on the constants c, C of the two choices. Given
the choices at durations t/2ᵏ for k ≤ n, with loss scales β k ≤ b, displacement scales w k and
m ≤ (c/2) 2ᵏ w k, there are an event A, a size 2ᵏ of bounded mean and a
start x, all measurable, such that A fails with probability at most
4 e^{-κ 2ⁿ} and on A, for good clocks, x reaches 0 and m with flat losses at
most the cost at that size. -/
theorem wide_search {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval}
      {F : ℕ → Bool → Catalogue × ℝ → ℤ × ℤ} {t : Time} {v b : ℝ} {w β : ℕ → ℝ} {m n : ℕ},
      MarkedClocks α P N M → 0 < m →
      (∀ k ≤ n, 0 < w k ∧ 0 < β k ∧ β k ≤ b ∧
        WideFacts P N M (F k) (t / (2 ^ k : ℕ)) v (w k) (β k) c C ∧
        (m:ℝ) ≤ c / 2 * (2 ^ k : ℕ) * w k) →
      ∃ (A : Set (Ω × (ℕ → ℝ))) (k : Ω × (ℕ → ℝ) → ℕ) (x : Ω × (ℕ → ℝ) → ℤ),
        MeasurableSet A ∧ Measurable k ∧ Measurable x ∧
        (P.prod coins).real Aᶜ ≤ 4 * exp (-(κ * 2 ^ n)) ∧
        Integrable (fun p => (2:ℝ) ^ k p) (P.prod coins) ∧
        (∫ p, (2:ℝ) ^ k p ∂(P.prod coins)) ≤ 1 + 32 / κ ^ 2 ∧
        ∀ p ∈ A, good (N p.1) →
          passage (N p.1) (marks (M p.1)) 0 t (x p) 0 ≠ ⊥ ∧
          passage (N p.1) (marks (M p.1)) 0 t (x p) m ≠ ⊥ ∧
          height (N p.1) (M p.1) t 0 0 - fromStart (N p.1) (marks (M p.1)) t (x p) 0 ≤
            endCost N M t m v (b / c * ((C + 1) * 2 ^ k p)) p.1 ∧
          height (N p.1) (M p.1) t m 0 - fromStart (N p.1) (marks (M p.1)) t (x p) m ≤
            endCost N M t m v (b / c * ((C + 1) * 2 ^ k p)) p.1 := by
  obtain ⟨κ, hκ, hatt⟩ := wide_attempt.{u} hc hC
  refine ⟨κ, hκ, ?_⟩
  intro Ω _ P _ N M α F t v b w β m n hm hm0 hall
  classical
  let S : ℕ → Set (Ω × (ℕ → ℝ)) := fun k =>
    if k ≤ n then hit (F k) (t / (2 ^ k : ℕ)) v (β k) c C N M m (2 ^ k) else ∅
  have hSk : ∀ k ≤ n, S k = hit (F k) (t / (2 ^ k : ℕ)) v (β k) c C N M m (2 ^ k) :=
    fun k hk => by simp only [S, hk, ite_true]
  have hS : ∀ k, MeasurableSet (S k) := fun k => by
    by_cases hk : k ≤ n
    · rw [hSk k hk]; exact hit_meas hm (hall k hk).2.2.2.1.1 m _
    · simp only [S, hk, ite_false]; exact MeasurableSet.empty
  have hf : ∀ k ≤ n, (P.prod coins).real (S k)ᶜ ≤ 4 * exp (-(κ * 2 ^ k)) := fun k hk => by
    obtain ⟨h0, h1, -, h3, h4⟩ := hall k hk
    rw [hSk k hk]
    have := hatt hm h0 h1 h3 m (2 ^ k) h4
    simpa using this
  obtain ⟨A, k, hA, hk, hle, hs, hfail, hi, hmean⟩ :=
    first_success (P := P.prod coins) hS (by norm_num : (0:ℝ) ≤ 4) hκ n hf
  let X : ℕ → Ω × (ℕ → ℝ) → ℤ := fun i p => if i ≤ n then
    (onSpace (F i false) (t / (2 ^ i : ℕ))
      (shortfall c (β i) ((t / (2 ^ i : ℕ) : Time) * v)) N M (2 ^ i) m p).1 else 0
  have hX : ∀ i, Measurable (X i) := fun i => by
    by_cases hin : i ≤ n
    · simp only [X, hin, ite_true]
      exact (onSpace_meas hm ((hall i hin).2.2.2.1.1 false) _ _).fst
    · simp only [X, hin, ite_false]; exact measurable_const
  have hXj : Measurable (fun q : ℕ × (Ω × (ℕ → ℝ)) => X q.1 q.2) :=
    measurable_from_prod_countable_right hX
  refine ⟨A, k, fun p => X (k p) p, hA, hk, hXj.comp (hk.prodMk measurable_id), hfail, hi,
    hmean.trans (le_of_eq (by ring)), fun p hp hn => ?_⟩
  have hkn := hle p
  obtain ⟨-, h1, h2, -, -⟩ := hall (k p) hkn
  have hpS := hs p hp
  rw [hSk _ hkn] at hpS
  obtain ⟨e1, e2, e3, e4⟩ := hit_ends hc hC h1 hm0 (by positivity) hn hpS
  have hx : X (k p) p = (onSpace (F (k p) false) (t / (2 ^ k p : ℕ))
      (shortfall c (β (k p)) ((t / (2 ^ k p : ℕ) : Time) * v)) N M (2 ^ k p) m p).1 := by
    simp only [X, hkn, ite_true]
  have hcost : endCost N M t m v (β (k p) / c * ((C + 1) * (2 ^ k p : ℕ))) p.1 ≤
      endCost N M t m v (b / c * ((C + 1) * 2 ^ k p)) p.1 := by
    unfold endCost
    push_cast
    gcongr
  simp only [hx]
  exact ⟨e1, e2, e3.trans hcost, e4.trans hcost⟩

end TetrominoDeposition.Mix.Comparison
