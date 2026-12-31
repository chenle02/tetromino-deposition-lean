/-
Le Chen. L:mix-a62 (E:mix-65) from L:mix-a61, with constants common to
all fractions. The step for one age is that of the fixed-fraction development, with separate
units for score and width. Here the constants are chosen before the fraction. Book, Chapter
19.
-/
module

public import TetrominoDeposition.Mix.MeetingCountTarget
public import TetrominoDeposition.Shells.Count.Intersect
public import TetrominoDeposition.Shells.Count.Move
public import TetrominoDeposition.Shells.Count.SourceAt
import TetrominoDeposition.Shells.CuttingPlanarity.Closure
public import TetrominoDeposition.Shells.Insertion.ActualProof
import TetrominoDeposition.Speed.RandomSlopeZero
import TetrominoDeposition.Speed.StrictSpeedClosure

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Mix

open Ages (Diagram)
open Cell (AxisZ)
open Shells

namespace MeetingCount

universe v

/-- A positive age has at most one scale, since the gain of the speed is convex. -/
lemma scale_le {S : Type v} [MeasurableSpace S] {X : Diagram S} {r A B : ℝ} (hr : 0 < r)
    (ha : IsScale X r A) (hb : IsScale X r B) : B ≤ A := by
  by_contra! h
  have hA : 0 < A := one_pos.trans_le ha.1
  have hB : 0 < B := hA.trans h
  have hc := (Speed.speed_convex X).2 (mem_univ 0) (mem_univ (1/A))
    (show 0 ≤ 1 - A/B from sub_nonneg.2 ((div_le_one hB).2 h.le))
    (show 0 ≤ A/B by positivity) (by ring)
  have e : (1 - A/B) • (0:ℝ) + (A/B) • (1/A) = 1/B := by simp only [smul_eq_mul]; field_simp; ring
  rw [e] at hc
  simp only [smul_eq_mul] at hc
  have hg := Speed.speed_gain X (one_div_pos.2 hA)
  have h1 : A/B ≤ 1 := (div_le_one hB).2 h.le
  have h2 : X.speed (1/B) - X.speed 0 ≤ X.speed (1/A) - X.speed 0 := by nlinarith
  have h3 := mul_le_mul_of_nonneg_left h2 hr.le
  rw [ha.2, hb.2] at h3
  exact absurd h (not_lt.2 h3)

lemma scale_unique {S : Type v} [MeasurableSpace S] {X : Diagram S} {r A B : ℝ} (hr : 0 < r)
    (ha : IsScale X r A) (hb : IsScale X r B) : A = B :=
  le_antisymm (scale_le hr hb ha) (scale_le hr ha hb)

/-- The width A² is at least 2 from one age on, at every fraction. -/
lemma wide_scale (h : UniformScale.{v}) : ∃ r₀ : ℝ, 1 ≤ r₀ ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (r A : ℝ), r₀ ≤ r → IsScale X r A →
      2 ≤ A ^ 2 := by
  obtain ⟨c, q, s₀, hc, hq, hs, h⟩ := h
  refine ⟨max s₀ ((2 / c) ^ (1 / q)), hs.trans (le_max_left _ _), fun S _ X r A hr hA => ?_⟩
  have h1 := ((h S X r ((le_max_left _ _).trans hr)).2 A hA).1
  have h2 : 2 / c ≤ r ^ q := by
    have := Real.rpow_le_rpow (by positivity) ((le_max_right _ _).trans hr) hq.le
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hq.ne', Real.rpow_one] at this
  have h3 : 2 ≤ A := (by rwa [div_le_iff₀' hc] at h2 : 2 ≤ c * r ^ q).trans h1
  nlinarith

/-- One insertion test at each centre, for one age. -/
abbrev Draws {S : Type v} [MeasurableSpace S] (X : Diagram S) (r A C ξ K : ℝ) : Type :=
  ∀ z, Count.Draw (X.law.prod X.law) (film X) (filmLaw X)
    (Cell.velocity X.law X.N (Cell.marks ∘ X.B) 0) (r / X.α) (A / X.d) (A ^ 2) C ξ K z

lemma original (S : Type v) [MeasurableSpace S] (X : Diagram S) :
    Insertion.Original (X.law.prod X.law) (film X) (filmLaw X) := by
  have := X.prob
  have h := Insertion.original_clocks X.clocks
  have e : filmLaw X = _ := h.pres.map_eq
  rw [e]
  exact h

lemma law_prob (S : Type v) [MeasurableSpace S] (X : Diagram S) :
    IsProbabilityMeasure (filmLaw X) := by
  have := X.prob
  have h := original S X
  exact (Measure.isProbabilityMeasure_map_iff h.pres.measurable.aemeasurable).2 inferInstance

/-- L:mix-a61 at m = 100 C, with the output bound K and the first age before the fraction. -/
lemma draws (hs : UniformScale.{v}) (h : UniformSharedLaunch.{v}) {C ξ : ℝ} (hC : 10 ≤ C)
    (hξ : 0 < ξ) : ∃ K r₀ : ℝ, 1 ≤ K ∧ 1 ≤ r₀ ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (r A : ℝ), r₀ ≤ r → IsScale X r A →
      0 < r / X.α ∧ 2 ≤ A ^ 2 ∧ Nonempty (Draws X r A C ξ K) := by
  obtain ⟨read, k, -, h⟩ := h
  obtain ⟨K, r₁, hK, hr₁, h⟩ := h (100 * C) ξ (by linarith) hξ
  obtain ⟨r₂, -, hw⟩ := wide_scale hs
  refine ⟨K, max r₁ r₂, hK, hr₁.trans (le_max_left _ _), fun S _ X r A hr hA => ?_⟩
  have hr0 : 0 < r := by linarith [(le_max_left r₁ r₂).trans hr]
  have hα : (0:ℝ) < X.α := X.pos
  have hd : 0 < X.d := Real.sqrt_pos.2 X.pos
  have hA0 : 0 < A := one_pos.trans_le hA.1
  have hW := hw S X r A ((le_max_right _ _).trans hr) hA
  obtain ⟨b, L, -, hb, hL, hz⟩ := h S X r A ((le_max_left _ _).trans hr) hA
  have := X.prob
  have := law_prob S X
  refine ⟨div_pos hr0 hα, hW, ⟨fun z => Classical.choice ?_⟩⟩
  obtain ⟨l, hl, hu, hz⟩ := hz z.1 z.2
  have hi := (inv_pos.2 hd).le
  rw [inv_mul_eq_div] at hz
  refine Count.source_at (original S X) (fun Y hY => (cuttingPlanarity Y hY).1) (div_pos hA0 hd)
    hW hC hK ?_ ?_ ?_ (mul_le_mul_of_nonneg_left hu hi) hz
  · rw [div_right_comm]; exact div_le_div_of_nonneg_right hb hα.le
  · calc X.d⁻¹ * L ≤ X.d⁻¹ * (K * A) := mul_le_mul_of_nonneg_left hL hi
      _ = K * (A / X.d) := by ring
  · calc 2 * (100 * C) * (A / X.d) = X.d⁻¹ * (2 * (100 * C) * A) := by ring
      _ ≤ X.d⁻¹ * l := mul_le_mul_of_nonneg_left hl hi

/-- The moments of all orders, zero included, by induction on the order. -/
lemma moments (hs : UniformScale.{v}) (h : UniformSharedLaunch.{v}) (p : ℕ) :
    ∀ C : ℝ, 10 ≤ C → ∀ ξ : ℝ, 0 < ξ →
      ∃ G : ∀ (S : Type v) [MeasurableSpace S], Diagram S → ℝ → Count.Centre → Set AxisZ,
        ∀ D : ℕ, ∃ (K : ℝ≥0∞) (r₀ : ℝ), K < ∞ ∧ 1 ≤ r₀ ∧
          ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (r A : ℝ), r₀ ≤ r → IsScale X r A →
            Count.Tests (filmLaw X) (r / X.α) (A ^ 2) ξ (G S X r) ∧
            Count.Uniform.{v} (X.law.prod X.law) (film X) (filmLaw X)
              (Cell.velocity X.law X.N (Cell.marks ∘ X.B) 0) (r / X.α) (A / X.d) (A ^ 2) C p D K
              (G S X r) := by
  classical
  have hc : ∀ Y, RegularAxis Y → Cutting Y := fun Y hY => (cuttingPlanarity Y hY).1
  induction p with
  | zero =>
    intro C _ ξ hξ
    refine ⟨fun _ _ _ _ _ => univ, fun D => ⟨1, 1, ENNReal.one_lt_top, le_rfl,
      fun S _ X r A _ _ => ?_⟩⟩
    have := X.prob
    have := law_prob S X
    refine ⟨fun _ => ⟨MeasurableSet.univ, fun _ _ _ _ _ => rfl, ?_⟩,
      Count.uniform_zero _ _ _ hc _ _ _ _ _ D⟩
    rw [probReal_univ]
    exact sub_le_self _ hξ.le
  | succ p ih =>
    intro C hC ξ hξ
    have hhalf := half_pos hξ
    obtain ⟨K, r₁, hK, hr₁, hd⟩ := draws hs h hC hhalf
    obtain ⟨G, hG⟩ := ih (K + 6 * C) (by linarith) (ξ / 2) hhalf
    let F (S : Type v) [MeasurableSpace S] (X : Diagram S) (r : ℝ) (z : Count.Centre) :
        Set AxisZ :=
      if g : ∃ A, IsScale X r A ∧ Nonempty (Draws X r A C (ξ / 2) K) then
        (Classical.choice g.choose_spec.2 z).G ∩ G S X r z else univ
    refine ⟨F, fun D => ?_⟩
    obtain ⟨M, r₂, hM, -, hp⟩ := hG D
    refine ⟨Count.sumBound p M (2 * ENNReal.ofReal K) (Count.packCount C D), max r₁ r₂,
      Count.sumBound_lt_top p hM (ENNReal.mul_lt_top ENNReal.ofNat_lt_top ENNReal.ofReal_lt_top) _,
      hr₁.trans (le_max_left _ _), fun S _ X r A hr hA => ?_⟩
    have hr1 := (le_max_left r₁ r₂).trans hr
    obtain ⟨hr0, hW, hn⟩ := hd S X r A hr1 hA
    have g : ∃ A, IsScale X r A ∧ Nonempty (Draws X r A C (ξ / 2) K) := ⟨A, hA, hn⟩
    obtain ⟨d, he⟩ : ∃ d : Draws X r A C (ξ / 2) K, F S X r = fun z => (d z).G ∩ G S X r z := by
      have e : g.choose = A := scale_unique (by linarith) g.choose_spec.1 hA
      have k : F S X r = fun z => (Classical.choice g.choose_spec.2 z).G ∩ G S X r z :=
        funext fun z => dite_eq_left g
      rw [k]
      generalize Classical.choice g.choose_spec.2 = d
      revert d
      rw [e]
      exact fun d => ⟨d, rfl⟩
    have ht := hp S X r A ((le_max_right _ _).trans hr) hA
    have := X.prob
    have := law_prob S X
    rw [he]
    exact ⟨Count.intersect_tests (fun z => ⟨(d z).meas, (d z).inside, (d z).prob⟩) ht.1,
      Count.scale_step (original S X) hc hC hK hr0 hW d ht.1 ht.2
        (fun g => Count.move_evidence hK g)⟩

end MeetingCount

/-- **L:mix-a62** from L:mix-a61. -/
theorem meetingCount : MeetingCountSupply.{v} :=
  fun hs h C hC p _ => MeetingCount.moments hs h p C hC

end TetrominoDeposition.Mix
