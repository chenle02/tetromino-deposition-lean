/-
Le Chen. The inputs for one copy on the bulk, with constants common to
all fractions, from the bounds for the total mass, the early and late cuts and the truncation.
Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Determinant.Masses
public import TetrominoDeposition.Mix.Determinant.Spaces

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace TetrominoDeposition.Mix.Determinant

open Ages (Diagram)
open Exchange

/-! ### The gap exponent -/

lemma gap_bounds.{v} {a b R t₀ ζ ρ : ℝ} (hp : PowerRatioWith.{v} a b R t₀) (hζ : 0 < ζ)
    (hρ : 0 < ρ) (hζ' : ζ ≤ 1/2) : 0 < exchangeGap a b ζ ρ ∧
      exchangeGap a b ζ ρ ≤ gapPower a b / 4 ∧
      exchangeGap a b ζ ρ ≤ gapPower a b * (ρ/8) / 2 ∧
      exchangeGap a b ζ ρ ≤ gapPower a b * ζ / 8 ∧ exchangeGap a b ζ ρ ≤ ζ/2 := by
  have h0 : 0 < gapPower a b := lt_min hp.1 (by linarith [hp.2.2.1])
  have h1 : gapPower a b ≤ 1 := (min_le_left _ _).trans (by linarith [hp.2.1, hp.2.2.1])
  have m1 := min_le_left (ρ/16) (ζ/8)
  have m2 := min_le_right (ρ/16) (ζ/8)
  have k1 := mul_le_mul_of_nonneg_left m1 h0.le
  have k2 := mul_le_mul_of_nonneg_left m2 h0.le
  unfold exchangeGap
  refine ⟨mul_pos h0 (lt_min (by linarith) (by linarith)), ?_, by linarith, by linarith, ?_⟩
  · nlinarith
  · nlinarith

lemma to_cut {l : Ordered.Offers} {n W g : ℝ} (h : l.allowed n W g) :
    CutLists 4 (1/4) n W g l :=
  ⟨h.1, fun i => ⟨(h.2 i).1, by linarith [(h.2 i).2.1], (h.2 i).2.2⟩⟩

/-! ### The bounds for one list -/

/-- The five bounds for one sample on the bulk, all sizes in one place. -/
structure ListBounds {S : Type*} [MeasurableSpace S] (X : Diagram S) (s : Sample S)
    (ζ ρ β c δ M₁ M₂ M₃ M₄ : ℝ) (n : ℕ) : Prop where
  total : ∫⁻ ω, s.mass (cuts X.α (stickyHor X ζ n)) univ ω ∂X.law ≤
    ENNReal.ofReal (M₁ * (n:ℝ) ^ β)
  square : ∫⁻ ω, s.mass (cuts X.α (stickyHor X ζ n)) univ ω ^ (2*1 : ℝ) ∂X.law ≤
    ENNReal.ofReal (M₂ * (n:ℝ) ^ (c/2))
  outside : ∫⁻ ω, s.mass (cuts X.α (stickyHor X ζ n)) (exchangeBulk X ζ ρ n)ᶜ ω ∂X.law ≤
    ENNReal.ofReal (1 * (n:ℝ) ^ (-1:ℝ) + M₄ * (n:ℝ) ^ (-δ) + M₃ * (n:ℝ) ^ (-1:ℝ))
  lost : ∫⁻ ω, ∫⁻ o, ENNReal.ofReal (s.price o ω - s.capped (Real.log (2+n) ^ 4) o ω)
    ∂cuts X.α (stickyHor X ζ n) ∂X.law ≤ ENNReal.ofReal (1 * (n:ℝ) ^ (-1:ℝ))

/-- The complement of the bulk has three parts. -/
lemma outside_parts {S : Type*} [MeasurableSpace S] (X : Diagram S) (ζ ρ : ℝ) (n : ℕ) :
    (exchangeBulk X ζ ρ n)ᶜ ⊆
      ({o | X.α * o.1 ≤ (n:ℝ) ^ (1-ρ/8)} ∪ {o | stickyHor X ζ n / 2 ≤ o.1}) ∪
        {o | (n:ℝ) ^ (4:ℝ) < |(o.2:ℝ)|} := by
  intro o ho
  by_contra hx
  simp only [mem_union, mem_ofPred_eq, not_or, not_le, not_lt] at hx
  refine ho ⟨hx.1.1.le, ?_, hx.2⟩
  have := mul_le_mul_of_nonneg_left hx.1.2.le X.pos.le
  change X.α * o.1 ≤ (n:ℝ) ^ (1+ζ) / 2
  rw [← alpha_hor X ζ n]
  linarith

/-- The total for a first power β. Its constant is chosen after β; the others do not see it. -/
lemma total_bound.{v} (hw : UniformCutWeights.{v}) {a b R t₀ ζ ρ : ℝ}
    (hp : PowerRatioWith.{v} a b R t₀) (hζ : 0 < ζ) (hρ : 0 < ρ) (hζ' : ζ < 1/2) {p β : ℝ}
    (h1 : 1 ≤ p) (hβ : 0 < β) : ∃ (M : ℝ) (n₀ : ℕ), 1 ≤ M ∧ 1 ≤ n₀ ∧
      ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (good : Set S),
        GoodSetP X.law X.N X.B (stickyHor X ζ) good → ∀ (n : ℕ) (A : ℝ), n₀ ≤ n → IsScale X n A →
        ∀ l : Ordered.Offers, l.allowed n (A ^ 2) (exchangeGap a b ζ ρ) →
          lpSize X.law p ((scaled X ((stickyFamily X (stickyHor X ζ) good).sample n l)).mass
            (cuts X.α (stickyHor X ζ n)) univ) ≤ ENNReal.ofReal (M * (n:ℝ) ^ β) := by
  obtain ⟨M, hM, h⟩ := (hw a b R t₀ hp 4 (by norm_num)).1 p β h1 hβ
  obtain ⟨n₀, hn₀, h⟩ := h (1/4) (by norm_num)
  refine ⟨M, n₀, hM, hn₀, fun S _ X good hG n A hn hA l hl => ?_⟩
  have g := gap_bounds hp hζ hρ hζ'.le
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn₀.trans hn
  refine h S X (stickyHor X ζ) good hG n hn ?_ ?_ A hA _ ⟨g.1.le, g.2.1⟩ l (to_cut hl)
  · rw [alpha_hor]
    conv_lhs => rw [← Real.rpow_one (n:ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le n1 (by linarith)
  · rw [alpha_hor]
    exact Real.rpow_le_rpow_of_exponent_le n1 (by linarith)

/-- All bounds for one list, for every fraction. Only M₁ and the first size depend on β. -/
lemma list_bounds.{v} (hs : UniformScale.{v}) (hw : UniformCutWeights.{v})
    (hl : UniformLateCuts.{v}) {a b R t₀ ζ ρ c : ℝ} (hp : PowerRatioWith.{v} a b R t₀)
    (hζ : 0 < ζ) (hρ : 0 < ρ) (hζ' : ζ < 1/2) (hc : 0 < c) :
    ∃ δ M₂ M₃ M₄ : ℝ, 0 < δ ∧ 0 < M₂ ∧ 0 < M₃ ∧ 0 < M₄ ∧ ∀ β : ℝ, 0 < β →
      ∃ (M₁ : ℝ) (n₀ : ℕ), 0 < M₁ ∧ 1 ≤ n₀ ∧
      ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (good : Set S),
        GoodSetP X.law X.N X.B (stickyHor X ζ) good → ∀ (n : ℕ) (A : ℝ), n₀ ≤ n → IsScale X n A →
        ∀ l : Ordered.Offers, l.allowed n (A ^ 2) (exchangeGap a b ζ ρ) →
          ListBounds X (scaled X ((stickyFamily X (stickyHor X ζ) good).sample n l))
            ζ ρ β c δ M₁ M₂ M₃ M₄ n := by
  have g := gap_bounds hp hζ hρ hζ'.le
  obtain ⟨M₂, n₂, hM₂, hn₂, h₂⟩ := total_bound hw hp hζ hρ hζ' (p := 2) (β := c/4) (by norm_num)
    (by linarith)
  obtain ⟨M₃, n₃, hM₃, hn₃, h₃⟩ := total_bound hw hp hζ hρ hζ' (p := 2) (β := 1) (by norm_num)
    one_pos
  obtain ⟨-, early, lost⟩ := hw a b R t₀ hp 4 (by norm_num)
  obtain ⟨n₄, hn₄, early⟩ := early 1 (ρ/8) 1 (1/4) le_rfl (by linarith) one_pos (by norm_num)
  obtain ⟨n₅, hn₅, lost⟩ := lost 1 1 (1/4) le_rfl one_pos (by norm_num)
  obtain ⟨δ, hδ, late⟩ := hl ζ ⟨hζ, hζ'⟩
  obtain ⟨M₄, hM₄, late⟩ := (late a b R t₀ hp 4 (by norm_num)).2 1 le_rfl
  obtain ⟨n₆, hn₆, late⟩ := late (1/4) (by norm_num)
  obtain ⟨n₇, hn₇, far⟩ := far_sites.{v} hζ.le hζ'.le
  obtain ⟨_, _, s₀, _, _, hs₀, hs⟩ := hs
  have big : ∀ᶠ n : ℕ in atTop, (4:ℝ) ≤ (n:ℝ) ^ (ζ/2) ∧ s₀ ≤ n :=
    (((tendsto_rpow_atTop (half_pos hζ)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
      4).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop s₀)
  obtain ⟨n₈, big⟩ := eventually_atTop.1 big
  refine ⟨δ, M₂^2, (300 * M₃^2) ^ (1/2 : ℝ), M₄, hδ, by positivity, by positivity, by positivity,
    fun β hβ => ?_⟩
  obtain ⟨M₁, n₁, hM₁, hn₁, h₁⟩ := total_bound hw hp hζ hρ hζ' (p := 1) (β := β) le_rfl hβ
  refine ⟨M₁, n₁ + n₂ + n₃ + n₄ + n₅ + n₆ + n₇ + n₈, by linarith, by omega, ?_⟩
  intro S _ X good hG n A hn hA l hl
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have n0 : (0:ℝ) < n := by linarith
  set s := scaled X ((stickyFamily X (stickyHor X ζ) good).sample n l) with hsdef
  have reg : s.Regular := scaled_regular X (regular X ζ hG n l)
  have lo : (n:ℝ) ≤ X.α * stickyHor X ζ n := by
    rw [alpha_hor]
    conv_lhs => rw [← Real.rpow_one (n:ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le n1 (by linarith)
  have hi : X.α * stickyHor X ζ n ≤ (n:ℝ) ^ (4:ℝ) := by
    rw [alpha_hor]
    exact Real.rpow_le_rpow_of_exponent_le n1 (by linarith)
  have sq {M γ : ℝ} (hM : 1 ≤ M) (h : lpSize X.law 2
      (s.mass (cuts X.α (stickyHor X ζ n)) univ) ≤ ENNReal.ofReal (M * (n:ℝ) ^ γ)) :
      ∫⁻ ω, s.mass (cuts X.α (stickyHor X ζ n)) univ ω ^ (2*1 : ℝ) ∂X.law ≤
        ENNReal.ofReal (M^2 * (n:ℝ) ^ (γ*2)) := by
    have k := lp_two (by positivity) h
    rwa [mul_pow, ← Real.rpow_natCast ((n:ℝ) ^ γ), ← Real.rpow_mul n0.le] at k
  have total := lp_one (h₁ S X good hG n A (by omega) hA l hl)
  have square := sq hM₂ (h₂ S X good hG n A (by omega) hA l hl)
  have square' := sq hM₃ (h₃ S X good hG n A (by omega) hA l hl)
  rw [show c/4*2 = c/2 by ring] at square
  rw [one_mul] at square'
  have early := lp_one (early S X (stickyHor X ζ) good hG n (by omega) lo hi A hA _
    ⟨g.1.le, le_min g.2.1 g.2.2.1⟩ l (to_cut hl))
  have late := lp_one (late S X (stickyHor X ζ) good hG n (by omega) lo hi A hA _
    ⟨g.1.le, g.2.2.2.1⟩ l (to_cut hl) (alpha_hor X ζ n))
  rw [div_one] at late
  have lost := lp_one (lost S X (stickyHor X ζ) good hG n (by omega) lo hi A hA _
    ⟨g.1.le, g.2.1⟩ l (to_cut hl) _ le_rfl)
  obtain ⟨b4, bs⟩ := big n (by omega)
  have hA' := ((hs S X n bs).2 A hA).2
  have A0 : 0 ≤ A := zero_le_one.trans hA.1
  have A2 : A ^ 2 ≤ n := (Real.le_sqrt A0 n0.le).1 hA'
  have st : StartsIn ((n:ℝ) ^ (1+ζ)) l := starts_in hl (by
    calc 4 * (n:ℝ) ^ exchangeGap a b ζ ρ * A ^ 2
        ≤ (n:ℝ) ^ (ζ/2) * (n:ℝ) ^ (ζ/2) * n := by
          have := Real.rpow_le_rpow_of_exponent_le n1 g.2.2.2.2
          gcongr
      _ = (n:ℝ) ^ (1+ζ) := by
          rw [← Real.rpow_add n0, Real.rpow_add n0 1 ζ, Real.rpow_one, mul_comm]
          congr 2; ring)
  have far := far S X good hG n (by omega) l st reg (M₃^2) (by positivity) square'
  refine ⟨total, square, ?_, ?_⟩
  · have hm (E : Set Cut) : Measurable (s.mass (cuts X.α (stickyHor X ζ n)) E) :=
      reg.mass_meas X.α (stickyHor X ζ n) E
    refine (lintegral_mono fun ω => (lintegral_mono_set (outside_parts X ζ ρ n)).trans
      ((lintegral_union_le _ _ _).trans (add_le_add_left (lintegral_union_le _ _ _) _))).trans ?_
    change ∫⁻ ω, ((s.mass (cuts X.α (stickyHor X ζ n)) {o | X.α * o.1 ≤ (n:ℝ) ^ (1-ρ/8)} ω +
        s.mass (cuts X.α (stickyHor X ζ n)) {o | stickyHor X ζ n / 2 ≤ o.1} ω) +
      s.mass (cuts X.α (stickyHor X ζ n)) {o | (n:ℝ) ^ (4:ℝ) < |(o.2:ℝ)|} ω) ∂X.law ≤ _
    have hm2 : Measurable fun ω =>
        s.mass (cuts X.α (stickyHor X ζ n)) {o | X.α * o.1 ≤ (n:ℝ) ^ (1-ρ/8)} ω +
          s.mass (cuts X.α (stickyHor X ζ n)) {o | stickyHor X ζ n / 2 ≤ o.1} ω :=
      (hm _).add (hm _)
    rw [lintegral_add_left hm2, lintegral_add_left (hm _)]
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity), one_mul]
    exact add_le_add (add_le_add early late) far
  · rw [one_mul]
    refine le_trans (le_of_eq ?_) lost
    refine lintegral_congr fun ω => lintegral_congr fun o => ?_
    rw [mul_sub]
    rfl

end TetrominoDeposition.Mix.Determinant
