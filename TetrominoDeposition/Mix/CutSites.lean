/-
Le Chen. Proof of D9 of plan (c), for L:mix-options: the starts of the two lists lie within
the sticky horizon, and off an event of small probability no cut with weight is farther than
n^4 from zero. This is the part of the complement of 𝓑 that the early and the late cuts do not
cover. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.CutOptionsTarget
import TetrominoDeposition.Mix.CutDiscard
import TetrominoDeposition.Mix.CutWitness.Price
import TetrominoDeposition.Mix.CutWitness.Sizes
import TetrominoDeposition.Exchange.PriceIdentitiesParam.SampleFacts
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

universe v

namespace TetrominoDeposition.Mix

open Ages (Diagram)
open Exchange

/-- One start is zero, so all starts are within the diameter of zero. -/
lemma lists_inside {n W g T : ℝ} {l : Ordered.Offers} (h : CutLists 4 (1/4) n W g l) (hT : 0 ≤ T)
    (hW : 4 * n ^ g * W ≤ T) : StartsIn T l := by
  have hd (k) : 0 < (l.j:ℝ) - l.site k ∧ (l.j:ℝ) - l.site k ≤ T :=
    ⟨sub_pos.mpr (by exact_mod_cast (h.2 k).1),(h.2 k).2.2.trans hW⟩
  rcases h.1 with hj | ⟨i,hi⟩
  · have hj' : (l.j:ℝ) = 0 := by exact_mod_cast hj
    refine ⟨by rw [hj',abs_zero]; exact hT,fun k => ⟨(h.2 k).1,?_⟩⟩
    have := hd k
    rw [hj'] at this
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · have hi' : (l.site i:ℝ) = 0 := by exact_mod_cast hi
    have hj := hd i
    rw [hi',sub_zero] at hj
    exact ⟨abs_le.mpr ⟨by linarith,hj.2⟩,fun k => ⟨(h.2 k).1,
      abs_le.mpr ⟨by linarith [(hd k).2],by linarith [(hd k).1]⟩⟩⟩

/-- For large n the starts of the lists of L:mix-options lie within the sticky horizon. -/
theorem starts_horizon (HS : UniformScale.{v}) {a b ζ : ℝ} (ha : 0 < a) (hab : a < b)
    (hb : b < 1/2) (hζ : 0 < ζ) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (n : ℕ), n₀ ≤ n →
      ∀ A : ℝ, IsScale X n A → ∀ (ρ g : ℝ), g ∈ Icc 0 (gapPower a b * min (ρ/16) (ζ/8)) →
        ∀ l : Ordered.Offers, CutLists 4 (1/4) n (A ^ 2) g l → StartsIn ((n:ℝ) ^ (1 + ζ)) l := by
  obtain ⟨_,_,s₀,-,-,-,hs⟩ := HS
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  obtain ⟨n₀,h⟩ := eventually_atTop.mp ((hn.eventually_ge_atTop s₀).and
    (((tendsto_rpow_atTop (show 0 < ζ/2 by linarith)).comp hn).eventually_ge_atTop 4))
  refine ⟨max n₀ 1,le_max_right _ _,fun S _ X n hnn A hA ρ g hg l hl => ?_⟩
  obtain ⟨h1,h2⟩ := h n ((le_max_left _ _).trans hnn)
  have h2' : 4 ≤ (n:ℝ) ^ (ζ/2) := h2
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hnn
  have hn0 : (0:ℝ) < n := by linarith
  have hA2 : A ^ 2 ≤ n :=
    (pow_le_pow_left₀ (by linarith [hA.1]) ((hs S X n h1).2 _ hA).2 2).trans_eq
      (Real.sq_sqrt hn0.le)
  have hη : gapPower a b ≤ 1 := (min_le_left _ _).trans (by linarith)
  have hg1 : g ≤ ζ/2 := by
    have k1 : g ≤ gapPower a b * (ζ/8) :=
      hg.2.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (gap_positive ha hb).le)
    have k2 := mul_le_mul_of_nonneg_right hη (show 0 ≤ ζ/8 by linarith)
    linarith
  refine lists_inside hl (Real.rpow_nonneg hn0.le _) ?_
  calc 4 * (n:ℝ) ^ g * A ^ 2 ≤ (n:ℝ) ^ (ζ/2) * (n:ℝ) ^ (ζ/2) * n :=
        mul_le_mul (mul_le_mul h2' (Real.rpow_le_rpow_of_exponent_le hn1 hg1)
          (Real.rpow_nonneg hn0.le _) (by linarith)) hA2 (sq_nonneg _) (by positivity)
    _ = (n:ℝ) ^ (1 + ζ) := by
        conv_lhs => rw [← Real.rpow_add hn0,← Real.rpow_one (n:ℝ),← Real.rpow_mul hn0.le,
          ← Real.rpow_add (by simpa using hn0)]
        congr 1
        ring

/-- The configurations with a reached site farther than 31 N from zero, N the sticky horizon. -/
def reachFar {S : Type*} [MeasurableSpace S] (X : Diagram S) (hor : ℕ → ℝ) (good : Set S) (n : ℕ)
    (l : Ordered.Offers) : Set S :=
  {ω | 31 * (X.α * hor n) < ((stickyFamily X hor good).sample n l).reach ω}

/-- The event is measurable, has probability at most n^(-J), and off it every cut with weight is
within n^4 of zero. -/
theorem far_sites {ζ J : ℝ} (hζ : 0 < ζ) (hζ' : ζ < 1/2) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (hor : ℕ → ℝ)
      (good : Set S), GoodSetP X.law X.N X.B hor good →
      ∀ n : ℕ, n₀ ≤ n → X.α * hor n = (n:ℝ) ^ (1 + ζ) →
        ∀ l : Ordered.Offers, StartsIn (X.α * hor n) l →
          MeasurableSet (reachFar X hor good n l) ∧
          X.law.real (reachFar X hor good n l) ≤ (n:ℝ) ^ (-J) ∧
          ∀ᵐ ω ∂X.law, ω ∉ reachFar X hor good n l → ∀ᵐ o ∂(stickyFamily X hor good).ν n,
            0 < ((stickyFamily X hor good).sample n l).weight o ω →
              |(o.2:ℝ)| ≤ (n:ℝ) ^ (4:ℝ) := by
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have ho := ((isLittleO_exp_neg_mul_rpow_atTop (show (0:ℝ) < 2 by norm_num) (-J)).comp_tendsto
    hn).bound (show (0:ℝ) < 1/300 by norm_num)
  obtain ⟨n₀,h⟩ := eventually_atTop.mp ho
  refine ⟨max n₀ 6,(by norm_num : 1 ≤ 6).trans (le_max_right _ _),?_⟩
  intro S _ X hor good hG n hnn hhor l hl
  have h6 : (6:ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hnn
  have hn0 : (0:ℝ) < n := by linarith
  have hexp := h n ((le_max_left _ _).trans hnn)
  simp only [Function.comp_apply,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
    abs_of_nonneg (Real.rpow_nonneg hn0.le _)] at hexp
  have hα := X.pos
  set T := X.α * hor n with hT
  have hnT : (n:ℝ) ≤ T := by
    rw [hhor]
    conv_lhs => rw [← Real.rpow_one (n:ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hT2 : T ≤ (n:ℝ) ^ 2 := by
    rw [hhor]
    exact (Real.rpow_le_rpow_of_exponent_le (by linarith)
      (show 1 + ζ ≤ (2:ℝ) by linarith)).trans_eq (by norm_cast)
  have e : T / X.α = hor n := by rw [hT,mul_div_cancel_left₀ _ hα.ne']
  refine ⟨measurableSet_lt measurable_const (D1.reach_measP X.clocks hG n l),?_,?_⟩
  · have hs := CutWitness.cutSizes S X T 0 (by linarith) le_rfl (by linarith) l hl
    simp only [add_zero,Diagram.physical,e] at hs
    refine le_trans ?_ (hs.trans ?_)
    · refine measureReal_mono fun ω hω k => ?_
      have hω' : 31 * T < ((stickyFamily X hor good).sample n l).reach ω := hω
      by_cases hg : ω ∈ good
      · rw [show ((stickyFamily X hor good).sample n l).reach ω =
          PriceSample.reachVal (X.N ω) (X.B ω) (hor n).toNNReal (hor n) l from
            ite_eq_left hg] at hω'
        exact absurd k.1 (not_le.mpr hω')
      · rw [show ((stickyFamily X hor good).sample n l).reach ω = 0 from ite_eq_right hg] at hω'
        linarith
    · have k1 : 1 + T ≤ Real.exp T := by linarith [Real.add_one_le_exp T]
      calc 300 * (1 + T) * Real.exp (-3 * T) ≤ 300 * Real.exp T * Real.exp (-3 * T) := by gcongr
        _ = 300 * Real.exp (-2 * T) := by
            rw [mul_assoc,← Real.exp_add]
            congr 2
            ring
        _ ≤ 300 * Real.exp (-2 * n) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
        _ ≤ (n:ℝ) ^ (-J) := by linarith
  · filter_upwards [CutWitness.cutPrice S X hor good hG n l fun k => (hl.2 k).1] with ω h1 h2
    filter_upwards [h1] with o h3 h4
    have h5 := h3.2.2 h4
    have h6' : ((stickyFamily X hor good).sample n l).reach ω ≤ 31 * T := not_lt.mp h2
    have h7 : (n:ℝ) ^ (4:ℝ) = (n:ℝ) ^ 2 * (n:ℝ) ^ 2 := by
      rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,Real.rpow_natCast]
      ring
    have h8 : (36:ℝ) ≤ (n:ℝ) ^ 2 := by nlinarith
    rw [h7]
    nlinarith

end TetrominoDeposition.Mix
