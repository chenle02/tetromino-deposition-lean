/-
Le Chen. T:sh-order. Consequences of the tails of E:sh-scales-1 at one horizon for
every shorter duration: deviations, far starts and the tilted maximum. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.InverseScale.Reading
public import TetrominoDeposition.Cell.FixedSecondPath
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.InverseScale

open Graphical Cell

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {n : Counts} {v H l C c z : ℝ} {s t : Time} {y : ℤ}

/-- The larger of the two scores with slopes l/2 and −l/2. -/
def crest (n : Counts) (t : Time) (l : ℝ) : ℝ := max (tilt n t (l / 2)) (tilt n t (-(l / 2)))

/-- A path from time zero is one of the paths of the upper event. -/
lemma over_route (hn : good n) {x q : ℤ} {cs : List ℤ} {a : ℝ}
    (h : Route n (marks full) 0 y (Ioc 0 s) cs x q)
    (ha : a < cs.length - s * v + l / 2 * |(x : ℝ) - y|) : Over n s {y} v l a := by
  have hle := le_best (ρ := 1) (b := full) hn (show (0 : Time) ≤ s from bot_le)
    ⟨cs, ⟨q, h⟩, rfl⟩
  obtain ⟨q', hq'⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_le_ne_bot WithBot.coe_ne_bot hle)
  rw [← hq', WithBot.coe_le_coe, reward_one] at hle
  refine ⟨0, bot_le, y, rfl, x, q', hq'.symm, ?_⟩
  rw [NNReal.coe_zero, sub_zero]
  linarith

lemma over_flat (hn : good n) (hl : 0 ≤ l) {a : ℝ} (h : a < flat n s y - s * v) :
    Over n s {y} v l a := by
  obtain ⟨x, cs, q, hr, e⟩ := flat_winner hn s y
  refine over_route hn hr ?_
  rw [e]
  have : 0 ≤ l / 2 * |(x : ℝ) - y| := by positivity
  linarith

/-- A far start leaves either a low height or a path in the upper event. -/
lemma stray_cases (hn : good n) (hl : 0 < l) {a : ℝ} (h : stray n s y (4 * a / l)) :
    a < s * v - flat n s y ∨ Over n s {y} v l a := by
  obtain ⟨x, cs, q, hr, e, hd⟩ := h
  rcases lt_or_ge a (s * v - flat n s y) with h₁ | h₁
  · exact .inl h₁
  · refine .inr (over_route hn hr ?_)
    rw [e]
    have h₂ := mul_lt_mul_of_pos_left hd (half_pos hl)
    have h₃ : l / 2 * (4 * a / l) = 2 * a := by field_simp; ring
    linarith

lemma over_crest (hn : good n) {a : ℝ} (h : a + s * v < crest n s l) (hl : 0 ≤ l) :
    Over n s {0} v l a := by
  have key (u : ℝ) (hu : |u| = l / 2) (h : a + s * v < tilt n s u) : Over n s {0} v l a := by
    obtain ⟨x, _, cs, ⟨⟨q, hr⟩, rfl⟩, e⟩ :=
      (run_max (ρ := 1) (b := full) (s := 0) (t := s) (y := 0) hn (fun x => u * x)).1
    change tilt n s u = _ at e
    rw [reward_one] at e
    refine over_route hn hr ?_
    rw [Int.cast_zero, sub_zero, ← hu, ← abs_mul]
    have := le_abs_self (u * x)
    linarith
  rcases lt_max_iff.mp h with h | h
  · exact key _ (abs_of_nonneg (by positivity)) h
  · exact key _ (by rw [abs_neg, abs_of_nonneg (by positivity)]) h

section Bounds

variable (hL : AnchorLaws.{u}) (h : Clocks P N) (hv : 0 ≤ v) (hT : Scales.Tails.{u} v t H l C c)
  (hst : s ≤ t) (hz : 1 ≤ z)

include hL h hv hT hst hz

lemma over_tail (J : Set ℤ) (hJ : ∀ i ∈ J, ∀ j ∈ J, |(i : ℝ) - j| ≤ H / l) :
    P.real {ω | Over (N ω) s J v l (z * H)} ≤ C * Real.exp (-(c * z)) :=
  (over_suffix hL h hv hst J H l z).trans ((hT Ω P N h z hz).1 J hJ)

omit hv in
lemma low_tail (y : ℤ) :
    P.real {ω | z * H < s * v - flat (N ω) s y} ≤ C * Real.exp (-(c * z)) := by
  have hm : Measurable fun x : ℝ => (s : ℝ) * v - x := measurable_const.sub measurable_id
  have e := ((flat_same hL h s y).comp hm).measure_mem_eq (measurableSet_Ioi (a := z * H))
  have e' : P.real {ω | z * H < s * v - flat (N ω) s y} =
      P.real {ω | z * H < s * v - flat (N ω) s 0} := congrArg ENNReal.toReal e
  rw [e']
  refine le_trans (real_event_le ?_) ((hT Ω P N h z hz).2 s hst)
  filter_upwards [anchor_flat h s 0] with ω hω hh
  rw [hω]
  exact hh

lemma point_tail (hH : 0 ≤ H) (hl : 0 < l) (y : ℤ) :
    P.real {ω | z * H < |flat (N ω) s y - s * v|} ≤ 2 * C * Real.exp (-(c * z)) := by
  have hJ : ∀ i ∈ ({y} : Set ℤ), ∀ j ∈ ({y} : Set ℤ), |(i : ℝ) - j| ≤ H / l := by
    rintro i rfl j rfl
    rw [sub_self, abs_zero]
    positivity
  have h₁ := over_tail hL h hv hT hst hz {y} hJ
  have h₂ := low_tail hL h hT hst hz y
  have h₃ : P.real {ω | z * H < |flat (N ω) s y - s * v|} ≤
      P.real ({ω | Over (N ω) s {y} v l (z * H)} ∪ {ω | z * H < s * v - flat (N ω) s y}) := by
    apply real_event_le
    filter_upwards [good_ae h] with ω hn hω
    rcases lt_abs.mp hω with h' | h'
    · exact .inl (over_flat hn hl.le h')
    · exact .inr (by simpa using h')
  have h₄ := h₃.trans (measureReal_union_le _ _)
  linarith

lemma stray_tail (hH : 0 ≤ H) (hl : 0 < l) (y : ℤ) :
    P.real {ω | stray (N ω) s y (4 * (z * H) / l)} ≤ 2 * C * Real.exp (-(c * z)) := by
  have hJ : ∀ i ∈ ({y} : Set ℤ), ∀ j ∈ ({y} : Set ℤ), |(i : ℝ) - j| ≤ H / l := by
    rintro i rfl j rfl
    rw [sub_self, abs_zero]
    positivity
  have h₁ := over_tail hL h hv hT hst hz {y} hJ
  have h₂ := low_tail hL h hT hst hz y
  have h₃ : P.real {ω | stray (N ω) s y (4 * (z * H) / l)} ≤
      P.real ({ω | z * H < s * v - flat (N ω) s y} ∪ {ω | Over (N ω) s {y} v l (z * H)}) := by
    apply real_event_le
    filter_upwards [good_ae h] with ω hn hω using stray_cases hn hl hω
  have h₄ := h₃.trans (measureReal_union_le _ _)
  linarith

lemma crest_tail (hH : 0 ≤ H) (hl : 0 < l) :
    P.real {ω | z * H + s * v < crest (N ω) s l} ≤ C * Real.exp (-(c * z)) := by
  have hJ : ∀ i ∈ ({0} : Set ℤ), ∀ j ∈ ({0} : Set ℤ), |(i : ℝ) - j| ≤ H / l := by
    rintro i rfl j rfl
    rw [sub_self, abs_zero]
    positivity
  refine le_trans (real_event_le ?_) (over_tail hL h hv hT hst hz {0} hJ)
  filter_upwards [good_ae h] with ω hn hω using over_crest hn hω hl.le

end Bounds

/-- A mean from an exponential upper tail. -/
lemma mean_of_tail {G : Ω → ℝ} (iG : Integrable G P) {m K : ℝ} (hK : 0 < K) (hc : 0 < c)
    (hC : 0 ≤ C)
    (ht : ∀ z : ℝ, 1 ≤ z → P.real {ω | z * K + m < G ω} ≤ C * Real.exp (-(c * z))) :
    ∫ ω, G ω ∂P ≤ m + 2 * (1 + 2 * C / c ^ 2) * K := by
  set L := 1 + 2 * C / c ^ 2 with hL
  have hp : 0 ≤ 2 * C / c ^ 2 := by positivity
  have hL1 : 1 ≤ L := by linarith
  have hLsq : 2 * C / c ^ 2 ≤ L ^ 2 := by nlinarith
  let Y : Ω → ℝ := fun ω => max (G ω - m) 0
  have iD : Integrable (fun ω => G ω - m) P := iG.sub (integrable_const _)
  have hY : AEMeasurable Y P := iD.aestronglyMeasurable.aemeasurable.max aemeasurable_const
  have hKL : 0 < K * L := by positivity
  have hlay := Chord.layer_moment (μ := P) (Y := Y) hY (fun ω => le_max_right _ _)
    (p := 1) (by simp) hKL ?tails
  case tails =>
    intro r hr
    have hr0 : 0 < r := hKL.trans hr
    have hz : 1 ≤ r / K := by
      rw [le_div_iff₀ hK]; nlinarith
    have hsub : {ω | r < Y ω} ⊆ {ω | r / K * K + m < G ω} := by
      intro ω hω
      change r < max (G ω - m) 0 at hω
      change r / K * K + m < G ω
      rw [div_mul_cancel₀ r hK.ne']
      rcases lt_max_iff.mp hω with h1 | h1 <;> linarith
    have hh := (measureReal_mono hsub).trans (ht (r / K) hz)
    have he := FixedSecond.exp_sq hc hC (show 0 < r / K by positivity)
    have hrp : r ^ (-2 : ℝ) = 1 / r ^ 2 := by
      rw [Real.rpow_neg hr0.le, one_div]; norm_cast
    rw [hrp]
    calc P.real {ω | r < Y ω} ≤ 2 * C / c ^ 2 / (r / K) ^ 2 := hh.trans he
      _ = 2 * C / c ^ 2 * K ^ 2 / r ^ 2 := by field_simp
      _ ≤ L ^ 2 * K ^ 2 / r ^ 2 := by gcongr
      _ = 1 * (K * L) ^ 2 * (1 / r ^ 2) := by ring
  obtain ⟨iY, hEY⟩ := hlay
  have hmono : ∫ ω, (G ω - m) ∂P ≤ ∫ ω, Y ω ∂P :=
    integral_mono iD iY (fun ω => le_max_left _ _)
  rw [integral_sub iG (integrable_const _)] at hmono
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hmono
  nlinarith

end TetrominoDeposition.Sh.InverseScale
