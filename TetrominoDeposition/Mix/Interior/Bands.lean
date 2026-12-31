/-
Le Chen. Proof of L:mix-inside. Either light weights separate the faces
of the band or many disjoint crossings are cheap in total (`bandFlow`). A single crossing is
rarely very cheap (E:mix-10), so in the second case many crossings are cheap one by one, and
by the comparison of certificates the probability is at most (1-p)^k, where p comes from the
loss of L:mix-a46. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.MiddleTarget
public import TetrominoDeposition.Mix.Interior.Bridge
import TetrominoDeposition.Mix.Interior.LightReads
import TetrominoDeposition.Shells.Interior.CheapHalf
import TetrominoDeposition.Shells.Interior.CheapPanel
import TetrominoDeposition.Shells.Interior.FlowProof
import TetrominoDeposition.Shells.Diameter.GridCover
import TetrominoDeposition.Shells.Diameter.Association
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Mix.Interior

open Ages (Diagram)
open Cell (AxisZ)
open Shells
open Shells.Interior
open Shells.Diameter (slab grid grid_cover site_finite)

universe v

/-- The scale at a fixed fraction of the age, with constants before the space. -/
theorem part_scale (hs : UniformScale.{v}) (hr : UniformPowerRatio.{v}) : ∃ R : ℝ, 1 ≤ R ∧
    ∀ n : ℝ, 1 ≤ n → ∃ t₁ : ℝ, 1 ≤ t₁ ∧
      ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (t A : ℝ), t₁ ≤ t → IsScale X t A →
        ∃ A' : ℝ, IsScale X (t / n) A' ∧ A ^ 2 ≤ n * A' ^ 2 ∧ A ≤ n * A' ∧ A' ≤ R * A := by
  obtain ⟨_, _, s₀, -, -, hs₀, hs⟩ := hs
  obtain ⟨a, _, R, r₀, ha, -, -, hR, hr₀, hr⟩ := hr
  refine ⟨R, hR, fun n hn => ⟨n * max s₀ r₀, ?_, fun S _ X t A ht hA => ?_⟩⟩
  · exact one_le_mul_of_one_le_of_one_le hn (hs₀.trans (le_max_left _ _))
  have hn0 : 0 < n := by linarith
  have h : max s₀ r₀ ≤ t / n := (le_div_iff₀' hn0).2 ht
  have hp : 0 < t / n := by linarith [le_max_left s₀ r₀]
  have ht0 : 0 < t := by
    have := mul_pos hp hn0
    rwa [div_mul_cancel₀ _ hn0.ne'] at this
  obtain ⟨A', hA', -⟩ := (hs S X (t / n) ((le_max_left _ _).trans h)).1
  have h1 : 0 < A' := by linarith [hA'.1]
  have h2 : 0 < A := by linarith [hA.1]
  obtain ⟨lo, -, up⟩ := hr S X (t / n) t A' A ((le_max_right _ _).trans h)
    (div_le_self ht0.le hn) hA' hA
  have e : t / (t / n) = n := div_div_cancel₀ ht0.ne'
  rw [e] at lo up
  have hq : A ^ 2 ≤ n * A' ^ 2 := by
    have := (div_le_iff₀ h1).1 up
    calc A ^ 2 ≤ (Real.sqrt n * A') ^ 2 := pow_le_pow_left₀ h2.le this 2
      _ = n * A' ^ 2 := by rw [mul_pow, Real.sq_sqrt hn0.le]
  refine ⟨A', hA', hq, ?_, ?_⟩
  · refine (pow_le_pow_iff_left₀ h2.le (by positivity) two_ne_zero).1 (hq.trans ?_)
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  · have h3 : 1 / R ≤ A / A' :=
      (div_le_div_of_nonneg_right (Real.one_le_rpow hn ha.le) (by linarith)).trans lo
    rwa [div_le_div_iff₀ (by linarith) h1, one_mul, mul_comm] at h3

section Window

/-- E:mix-10 over a window of K A² around a site. -/
theorem window_under (hd : UniformDisplacement.{v}) {K δ : ℝ} (hK : 0 < K) (hδ : 0 < δ) :
    ∃ R : ℝ, 0 < R ∧
      ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (_ : FilmData X) (t A : ℝ), 1 ≤ t →
        IsScale X t A → ∀ (a : ℝ) (y : ℤ),
          (X.law.prod X.law).real {w | ∃ q : History, slab a (t / X.α) (film X w) q ∧
            q.start ∈ siteWindow y (K * A ^ 2) ∧
              q.cost (filmSpeed X) < -(R * (A / X.d))} ≤ δ := by
  obtain ⟨_, c, C, -, hc, hC, hd⟩ := hd
  let I := grid (K + 1)
  let R := ((I.card:ℝ) * C / δ + 1) / c
  have hsmall : I.card * (C * Real.exp (-(c * R))) ≤ δ := by
    rw [Real.exp_neg, ← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _),
      mul_comm δ, ← div_le_iff₀ hδ]
    refine le_trans ?_ (Real.add_one_le_exp _)
    unfold R
    rw [mul_div_cancel₀ _ hc.ne']
    linarith
  have hR : 0 < R := by unfold R; positivity
  refine ⟨R, hR, fun S _ X D t A ht hA a y => ?_⟩
  have := X.prob
  have hA0 : 0 < A := by linarith [hA.1]
  have hW : 0 < A ^ 2 := by positivity
  have hW1 : 1 ≤ A ^ 2 := one_le_pow₀ hA.1
  let z (j : ℤ) : ℝ := y + j * A ^ 2
  let E (j : ℤ) : Set (S × S) := {w | ∃ q : History, slab a (t / X.α) (film X w) q ∧
    q.start ∈ Icc ⌈z j⌉ ⌊z j + A ^ 2⌋ ∧ q.cost (filmSpeed X) < -(R * (A / X.d))}
  have hE (j : ℤ) : (X.law.prod X.law).real (E j) ≤ C * Real.exp (-(c * R)) := by
    refine film_under X D (by linarith) hA0 a _ _ ((hd S X t A ht hA).1 R hR _ _ ?_ ?_)
    · have h1 : ⌈z j⌉ ≤ ⌊z j⌋ + 1 := Int.ceil_le_floor_add_one _
      have h2 : ⌊z j⌋ + 1 ≤ ⌊z j + A ^ 2⌋ := by
        rw [← Int.floor_add_one]
        exact Int.floor_le_floor (by linarith)
      exact h1.trans h2
    · linarith [Int.le_ceil (z j), Int.floor_le (z j + A ^ 2)]
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le I E).trans ?_)
  · rintro w ⟨p, hp, hx, hc'⟩
    let s := (p.start:ℝ) - y
    have hi : ⌊s / A ^ 2⌋ ∈ I :=
      (grid_cover (B := K + 1) hW (x := s) (by rw [add_sub_cancel_right]; exact hx)).1
    refine mem_iUnion₂.mpr ⟨_, hi, p, hp, ?_, hc'⟩
    have hl := (le_div_iff₀ hW).mp (Int.floor_le (s / A ^ 2))
    have hr := (div_lt_iff₀ hW).mp (Int.lt_floor_add_one (s / A ^ 2))
    refine ⟨Int.ceil_le.2 ?_, Int.le_floor.2 ?_⟩ <;> dsimp only [z, s] at * <;> linarith
  · exact (Finset.sum_le_sum fun j _ => hE j).trans
      (by rw [Finset.sum_const, nsmul_eq_mul]; exact hsmall)

/-- Many disjoint cheap crossings are rare. -/
theorem many_rare (hl : UniformBoxLoss.{v}) {K H δ : ℝ} (hK : 0 < K) (hH : 0 < H) (hδ : 0 < δ) :
    ∃ (k : ℕ) (t₁ : ℝ), 0 < k ∧ 1 ≤ t₁ ∧
      ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (_ : FilmData X) (t A : ℝ), t₁ ≤ t →
        IsScale X t A → ∀ (a : ℝ) (y : ℤ) (J : Set ℤ), J.Finite →
          J ⊆ siteWindow y (K * A ^ 2) →
            (X.law.prod X.law).real {w | ManyCrossings (filmSpeed X) a (a + t / X.α)
              (H * (A / X.d)) J k (film X w)} ≤ δ := by
  obtain ⟨p, t₁, hp, ht₁, hl⟩ := hl K H hK hH
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one
    (le_max_left (0:ℝ) (1 - p)) (max_lt zero_lt_one (sub_lt_self _ hp))
  obtain ⟨k, hk, hsmall⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (hlim.eventually (gt_mem_nhds hδ))).exists
  refine ⟨k, t₁, hk, ht₁, fun S _ X D t A ht hA a y J hJ hj => ?_⟩
  have := X.prob
  have ht0 : 0 < t := by linarith
  have hT : 0 < t / X.α := div_pos ht0 X.pos
  obtain ⟨E, B, ha, hb, he⟩ := D.crossings a (a + t / X.α) (lt_add_of_pos_right _ hT) J hJ
    (H * (A / X.d)) k hk
  have hsup := D.data.support
  rw [D.law, D.read] at hsup
  have tr {F : Set AxisZ} (hF : MeasurableSet F) :
      D.data.μ.real F = (X.law.prod X.law).real {w | film X w ∈ F} := by
    rw [D.data.transport hF, D.law, D.read]
  rw [D.speed] at ha hb
  have h1 := hl S X t A ht hA 0 y le_rfl
  have hsingle : D.data.μ.real B ≤ max 0 (1 - p) := by
    rw [tr hb.1]
    refine le_trans ?_ ((film_loss X D ht0 a h1.1 h1.2).trans (le_max_right _ _))
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [hsup] with w hw hmem
    obtain ⟨q, ⟨hq, hc⟩, hw'⟩ := (hb.2 _ hw.1).mp hmem
    refine ⟨q, hq, hj ?_, hc.trans (mul_div_assoc _ _ _).ge⟩
    rw [cheap_start (D.data.cut _ hw.1) hq]
    exact hw' _ ⟨.inl rfl, hq.2.1.le, hq.2.1.symm.le.trans hq.1.2.2.1⟩
  have hfin : IsProbabilityMeasure D.data.μ := D.law_eq ▸
    (Measure.isProbabilityMeasure_map_iff (D.read ▸ D.data.meas).aemeasurable).2 inferInstance
  have hmany : D.data.μ.real E ≤ (D.data.μ.real B) ^ k := by
    rw [measureReal_def, measureReal_def, ← ENNReal.toReal_pow]
    exact ENNReal.toReal_mono (ENNReal.pow_ne_top (measure_ne_top _ _)) he
  refine le_trans ?_ (hmany.trans ((pow_le_pow_left₀ measureReal_nonneg hsingle k).trans
    hsmall.le))
  rw [tr ha.1]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hsup] with w hw using (ha.2 _ hw.1).mpr

/-- The bands are light, at their own scale. -/
theorem band_light (hd : UniformDisplacement.{v}) (hl : UniformBoxLoss.{v}) {K δ : ℝ}
    (hK : 0 < K) (hδ : 0 < δ) : ∃ (k : ℕ) (t₁ : ℝ), 0 < k ∧ 1 ≤ t₁ ∧
      ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (_ : FilmData X) (t A : ℝ), t₁ ≤ t →
        IsScale X t A → ∀ (a : ℝ) (y : ℤ) (J : Set ℤ), J.Finite →
          J ⊆ siteWindow y (K * A ^ 2) → ∀ d : ℝ, d ≤ K * (A / X.d) →
            (X.law.prod X.law).real {w | ¬ Light a (a + t / X.α) (filmSpeed X) d J
              (film X w) k} ≤ δ := by
  obtain ⟨R, hR, hr⟩ := window_under hd hK (half_pos hδ)
  obtain ⟨k, t₁, hk, ht₁, hs⟩ := many_rare hl hK (show 0 < 2 * K + R by positivity) (half_pos hδ)
  refine ⟨2 * k, t₁, by positivity, ht₁, fun S _ X D t A ht hA a y J hJ hj d hd' => ?_⟩
  have := X.prob
  have hT : 0 < t / X.α := div_pos (by linarith) X.pos
  have hB : 0 < A / X.d := div_pos (by linarith [hA.1]) (Real.sqrt_pos.2 X.pos)
  have hsup := D.data.support
  rw [D.law, D.read] at hsup
  refine le_trans ?_ ((measureReal_union_le _ _).trans
    ((add_le_add (hr S X D t A (ht₁.trans ht) hA a y)
      (hs S X D t A ht hA a y J hJ hj)).trans_eq (add_halves δ)))
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hsup] with w hw hbad
  have hx := D.data.cut _ hw.1
  obtain ⟨p, hp', ha, hc⟩ := (bandFlow (film X w) hw.1 hx a (a + t / X.α)
    (lt_add_of_pos_right _ hT) J hJ (filmSpeed X) d _ (by positivity : 0 < 2 * k)).resolve_left
      hbad
  refine or_iff_not_imp_left.mpr fun hgood => ?_
  have hb : Packed a (a + t / X.α) (filmSpeed X) (K * (A / X.d)) J (film X w) (2 * k) :=
    ⟨p, hp', ha, hc.trans (mul_le_mul_of_nonneg_left hd' (Nat.cast_nonneg _))⟩
  change ManyCrossings (filmSpeed X) a (a + t / X.α) ((2 * K + R) * (A / X.d)) J k (film X w)
  rw [add_mul, mul_assoc]
  refine cheap_many (by positivity) hb ?_ (fun _ h => cheap_start hx h)
  intro q hq' hstart
  exact le_of_not_gt fun h => hgood ⟨q, hq', hj hstart, h⟩

end Window

/-- **L:mix-inside.** -/
theorem bandWeightsSupply : BandWeightsSupply.{v} := by
  intro hs hr hd hl D ρ hD hρ
  obtain ⟨_, _, hp⟩ := part_scale hs hr
  obtain ⟨t₂, ht₂, hp⟩ := hp 8 (by norm_num)
  obtain ⟨k, t₁, hk, ht₁, h⟩ := band_light hd hl (show 0 < D * 8 by linarith) hρ
  refine ⟨k, max t₂ (8 * t₁), hk, ht₂.trans (le_max_left _ _), fun S _ X t A ht hA a y => ?_⟩
  obtain ⟨F⟩ := film_data X
  obtain ⟨A', hA', h1, h2, -⟩ := hp S X t A ((le_max_left _ _).trans ht) hA
  have hd0 : 0 < X.d := Real.sqrt_pos.2 X.pos
  obtain ⟨E, hE, he⟩ := light_reads a (a + t / X.α / 8) (filmSpeed X) (D * (A / X.d))
    (siteWindow y (D * A ^ 2)) k
  refine ⟨Eᶜ, ⟨hE.compl, fun Y hY => not_congr (he Y hY)⟩, ?_⟩
  have h3 := h S X F (t / 8) A' (by linarith [(le_max_right t₂ (8 * t₁)).trans ht]) hA' a y
    (siteWindow y (D * A ^ 2)) (site_finite _ _) (fun i hi => ?_) (D * (A / X.d)) ?_
  · rw [← F.law_eq, F.data.transport hE.compl, F.law, F.read]
    refine le_trans ?_ h3
    have := X.prob
    have hsup := F.data.support
    rw [F.law, F.read] at hsup
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [hsup] with w hw hmem
    rw [div_right_comm]
    exact fun hL => hmem ((he _ hw.1).2 hL)
  · refine le_trans (show |(i:ℝ) - y| ≤ D * A ^ 2 from hi) ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 (by linarith)
  · rw [mul_assoc, ← mul_div_assoc 8]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h2 hd0.le) (by linarith)

end TetrominoDeposition.Mix.Interior
