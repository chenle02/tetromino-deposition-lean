/-
Le Chen. Proof: L:mix-a44 on the film. All near-best paths between pairs
in a window stay in a larger window, and the two bands of L:mix-a57 cost a bounded number of
scales. The estimate is stated for the window (-T, 0), where the film reads one record. Book,
Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Interior.Pieces
public import TetrominoDeposition.Shells.Interior.ControlRange
import TetrominoDeposition.Mix.Interior.Bridge
import TetrominoDeposition.Mix.Interior.Bands
import TetrominoDeposition.Shells.Interior.CylConfined
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Mix.Interior

open Graphical (Time)
open Ages (Diagram)
open Cell (AxisZ)
open Shells
open Shells.Diameter
open Shells.Interior (Own Controlled cyl_restrict)

universe v

lemma before_le {x y : ℝ} (h : x ≤ y) : before x ≤ before y := Prod.Lex.toLex_mono ⟨h, le_rfl⟩

lemma after_le {x y : ℝ} (h : x ≤ y) : after x ≤ after y := Prod.Lex.toLex_mono ⟨h, le_rfl⟩

section OneSample

variable {S : Type*} [MeasurableSpace S] {X : Diagram S} {w : S × S} {p : History}

/-- The hypotheses on one sample. -/
structure Calm (X : Diagram S) (t : ℝ) (w : S × S) : Prop where
  cut : Cutting (film X w)
  good : Graphical.good (X.N w.2)
  zero : ∀ z, ¬ Launch (film X w) 0 z
  early : ∀ z, ¬ Launch (film X w) (-((3 * t / 4) / X.α)) z
  late : ∀ z, ¬ Launch (film X w) (-((t / 8) / X.α)) z

/-- The bounds for one piece of a near-best path. -/
lemma piece_control (hc : Cutting (film X w)) (hn : Graphical.good (X.N w.2))
    (h0 : ∀ z, ¬ Launch (film X w) 0 z) {A : ℝ → ℝ} {t s M r f : ℝ} (hs : 0 < s)
    (hp : slab (-(t / X.α)) (t / X.α) (film X w) p)
    (hb : PiecesBounded X A 0 s M (Ioc 0 (X.physical t)) p.start p.finish p.reward w.2)
    (hr : 0 ≤ r) (hrf : s ≤ f - r) (hf : f ≤ t)
    (hq : ∀ z, ¬ Launch (film X w) (-(r / X.α)) z) :
    (∀ c d, IsLayer none c → IsLayer none d →
      c ∈ Icc (before (-(f / X.α))) (after (-(r / X.α))) →
      d ∈ Icc (before (-(f / X.α))) (after (-(r / X.α))) →
        |(p.site c : ℝ) - p.site d| ≤ M * A (f - r) ^ 2) ∧
      X.d * (p.restrict (before (-(f / X.α))) (after (-(r / X.α)))).cost (filmSpeed X) ≤
        M * A (f - r) := by
  have hlt : r < f := by linarith
  obtain ⟨i, j, q₁, q₃, V₁, V₂, V₃, h1, h2, h3, hrew, hv⟩ := slab_pieces hc hn hr hlt hf h0 hq hp
  have hB : Between X r f (Ioc (X.physical r) (X.physical f)) :=
    ⟨Ioo_subset_Ioc_self, Ioc_subset_Icc_self⟩
  have hsub : Ioc (X.physical r) (X.physical f) ⊆ Ioc 0 (X.physical t) := by
    refine Ioc_subset_Ioc zero_le ?_
    rw [← NNReal.coe_le_coe, physical_real X (hr.trans hlt.le),
      physical_real X ((hr.trans hlt.le).trans hf)]
    exact div_le_div_of_nonneg_right hf X.pos.le
  obtain ⟨g1, g2⟩ := hb r f _ hr hrf hB hsub _ _ _ _ _ _ _ _ h1 h2 h3 hrew
  refine ⟨fun c d hc' hd' h h' => g1 _ (hv c hc' h.1 h.2) _ (hv d hd' h'.1 h'.2), ?_⟩
  refine le_trans (le_of_eq ?_) ((le_abs_self _).trans g2)
  rw [← cost_scaled X, History.cost, History.duration]
  congr 3
  change -(r / X.α) - -(f / X.α) = _
  ring

/-- One sample: the bounds of `PiecesBounded` control the path and its two bands. -/
lemma calm_controlled {t A A' M C K s : ℝ} {y : ℤ} {F : ℝ → ℝ} (h : Calm X t w) (ht : 0 < t)
    (hs : s = t / 8) (hA : F t = A) (hA' : F (t / 8) = A') (_ : 0 ≤ M)
    (h1 : M * A ^ 2 + K * A ^ 2 ≤ C * A ^ 2) (h2 : M * A' ≤ C * A)
    (hb : ∀ p, Own (-(t / X.α)) (t / X.α) y (K * A ^ 2) (A / X.d) (film X w) p →
      PiecesBounded X F 0 s M (Ioc 0 (X.physical t)) p.start p.finish p.reward w.2) :
    Controlled (-(t / X.α)) (t / X.α) y (K * A ^ 2) (A / X.d) (filmSpeed X) (C * (A / X.d))
      (siteWindow y (C * A ^ 2)) (film X w) := by
  intro p hp
  have hd : 0 < X.d := Real.sqrt_pos.2 X.pos
  have hα := X.pos
  have hT : 0 < t / X.α := div_pos ht hα
  obtain ⟨hsl, -⟩ := own_best hp
  have hs0 : 0 < s := by rw [hs]; positivity
  have hfirst : p.first = before (-(t / X.α)) := hsl.2.1
  have hlast : p.last = after 0 := by rw [hsl.2.2, neg_add_cancel]
  have hconf : p.Confined none (siteWindow y (C * A ^ 2)) := by
    have hz : ∀ z, ¬ Launch (film X w) (-(0 / X.α)) z := by
      rw [zero_div, neg_zero]
      exact h.zero
    have g := (piece_control h.cut h.good h.zero hs0 hsl (hb p hp) le_rfl
      (by rw [hs]; linarith) le_rfl hz).1
    rw [zero_div, neg_zero, sub_zero, hA] at g
    rintro c ⟨hc, h3, h4⟩
    have g' := g c p.first hc hsl.1.1 ⟨hfirst.symm.le.trans h3, h4.trans hlast.le⟩
      ⟨hfirst.ge, hsl.1.2.2.1.trans hlast.le⟩
    rw [← splice_start h.cut hsl.1] at g'
    exact ((abs_sub_le _ (p.start:ℝ) _).trans (add_le_add g' hp.1)).trans h1
  have band : ∀ r f x : ℝ, f = r + t / 8 → 0 ≤ r → f ≤ t →
      (∀ z, ¬ Launch (film X w) (-(r / X.α)) z) → x = -(f / X.α) →
        BoxCrossing (filmSpeed X) x (x + t / X.α / 8) (C * (A / X.d)) (siteWindow y (C * A ^ 2))
          (film X w) (p.restrict (before x) (after (x + t / X.α / 8))) := by
    intro r f x hf hr hft hq hx
    have e : x + t / X.α / 8 = -(r / X.α) := by rw [hx, hf]; ring
    rw [e, hx]
    have g := (piece_control h.cut h.good h.zero hs0 hsl (hb p hp) hr
      (by rw [hs, hf]; linarith) hft hq).2
    rw [show f - r = t / 8 by rw [hf]; ring, hA'] at g
    have hw : p.Within (before (-(f / X.α))) (after (-(r / X.α))) := by
      refine ⟨hfirst.le.trans (before_le ?_), (before_le ?_).trans (splice_before_lt_after _).le,
        (after_le ?_).trans hlast.ge⟩
      · exact neg_le_neg (div_le_div_of_nonneg_right hft hα.le)
      · exact neg_le_neg (div_le_div_of_nonneg_right (by rw [hf]; linarith) hα.le)
      · exact neg_nonpos.2 (div_nonneg hr hα.le)
    refine ⟨⟨(splice_restrict h.cut hsl.1 (.inl rfl) (.inr (.inl rfl)) hw).1, ?_⟩,
      cyl_restrict h.cut hsl.1 hconf (.inl rfl) (.inr (.inl rfl)) hw⟩
    rw [← mul_div_assoc, le_div_iff₀' hd]
    exact g.trans h2
  refine ⟨hconf, band (3 * t / 4) (7 * t / 8) _ (by ring) (by positivity) (by linarith) h.early
    (by ring), band (t / 8) (t / 4) _ (by ring) (by positivity) (by linarith) h.late (by ring)⟩

/-- One sample: a near-best path of the film is near the best on the record. -/
lemma own_near (h : Calm X t w) {A A' K K' : ℝ} {y : ℤ} (ht : 0 < t) (hK : 2 * K ≤ K')
    (hA' : A ≤ K' * A')
    (hp : Own (-(t / X.α)) (t / X.α) y (K * A ^ 2) (A / X.d) (film X w) p) :
    NearBest X 0 (Ioc 0 (X.physical t)) y (K * A ^ 2) (K' * A ^ 2) (K' * A')
      p.start p.finish p.reward w.2 := by
  have hd : 0 < X.d := Real.sqrt_pos.2 X.pos
  obtain ⟨-, hbest⟩ := own_best hp
  refine .inr (.inr ⟨(min_le_left _ _).trans hp.1, ?_, fun q' V hq => ?_⟩)
  · have h1 : |(p.start:ℝ) - y| ≤ K * A ^ 2 := hp.1
    have h2 : |(p.finish:ℝ) - y| ≤ K * A ^ 2 := hp.2.1
    rw [abs_sub_comm] at h2
    calc _ ≤ K * A ^ 2 + K * A ^ 2 := (abs_sub_le _ (y:ℝ) _).trans (add_le_add h1 h2)
      _ = 2 * K * A ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hK (sq_nonneg _)
  · obtain ⟨g, hg, hx, hy, rfl⟩ := piece_slab h.good ht h.zero hq
    have h1 := mul_le_mul_of_nonneg_left (hbest g hg hx hy) hd.le
    rw [mul_add, mul_div_cancel₀ _ hd.ne'] at h1
    exact h1.trans (by linarith)

end OneSample

/-- **L:mix-a44 on the film**, for all near-best paths at once. F is the scale at all ages. -/
theorem near_low (hs : UniformScale.{v}) (hr : UniformPowerRatio.{v})
    (ho : UniformOrdinary.{v}) {K δ : ℝ} (hK : 1 ≤ K) (hδ : 0 < δ) :
    ∃ M R t₁ : ℝ, 0 ≤ M ∧ 1 ≤ R ∧ 1 ≤ t₁ ∧
      ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (_ : FilmData X) (t A : ℝ), t₁ ≤ t →
        IsScale X t A → ∃ F : ℝ → ℝ, F t = A ∧ F (t / 8) ≤ R * A ∧ ∀ y : ℤ,
          (X.law.prod X.law).real {w | ¬ (Calm X t w ∧ ∀ p,
            Own (-(t / X.α)) (t / X.α) y (K * A ^ 2) (A / X.d) (film X w) p →
              PiecesBounded X F 0 (t / 8) M (Ioc 0 (X.physical t)) p.start p.finish p.reward
                w.2)} ≤ δ := by
  obtain ⟨R, hR, hp⟩ := part_scale hs hr
  obtain ⟨t₂, ht₂, hp⟩ := hp 8 (by norm_num)
  obtain ⟨_, _, s₀, -, -, hs₀, hs⟩ := hs
  obtain ⟨t₀, B, k, n, g, ht₀, hB, ho⟩ := ho
  let K' := 2 * K + 8
  have hK' : 1 ≤ K' := by unfold K'; linarith
  have ho := ho K' hK'
  obtain ⟨C', hC', ho⟩ : ∃ C' : ℝ, 1 ≤ C' ∧ ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S),
      (∃ A, ScaleFrom X t₀ A) ∧ ∀ A : ℝ → ℝ, ScaleFrom X t₀ A →
        ∀ e T u z : ℝ, 0 ≤ e → t₀ ≤ T → 1 ≤ u →
          X.law.real (ordinaryHold X A t₀ K' C' k n e T u z)ᶜ ≤ C' * Real.exp (-u) :=
    ⟨_, one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ (by linarith)), ho⟩
  obtain ⟨u, hu, hsmall⟩ : ∃ u : ℝ, 1 ≤ u ∧ C' * Real.exp (-u) ≤ δ := by
    refine ⟨C' / δ + 1, by have : 0 < C' / δ := by positivity
                           linarith, ?_⟩
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), mul_comm, ← div_le_iff₀ hδ]
    linarith [Real.add_one_le_exp (C' / δ + 1)]
  let L := u + Real.log (2 + 8) + Real.log (2 + K)
  have hL : 0 ≤ L := by
    have h1 : 0 ≤ Real.log (2 + 8) := Real.log_nonneg (by norm_num)
    have h2 : 0 ≤ Real.log (2 + K) := Real.log_nonneg (by linarith)
    unfold L; linarith
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ C' * L ^ k = M := ⟨_, by positivity, rfl⟩
  refine ⟨M, R, max (max t₂ (8 * s₀)) (max (8 * t₀) (8 * (C' * L ^ n))), hM0, hR, ?_, ?_⟩
  · exact ht₂.trans ((le_max_left _ _).trans (le_max_left _ _))
  intro S _ X D t A ht hA
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := (max_le_iff.1 ht).imp max_le_iff.1 max_le_iff.1
  have := X.prob
  have ht0 : 0 < t := by linarith
  have hT : t / (t / 8) = 8 := by field_simp
  obtain ⟨A', hA', -, h5, h6⟩ := hp S X t A h1 hA
  obtain ⟨⟨F, hF⟩, ho⟩ := ho S X
  have eA : F t = A := (hs S X t (by linarith)).1.unique (hF t (by linarith)) hA
  have eA' : F (t / 8) = A' :=
    (hs S X (t / 8) (by linarith)).1.unique (hF _ (by linarith)) hA'
  have hA0 : 0 < A := by linarith [hA.1]
  have hA0' : 0 < A' := by linarith [hA'.1]
  refine ⟨F, eA, eA'.trans_le h6, fun y => ?_⟩
  have hold := ho F hF 0 t u y le_rfl (by linarith) hu
  have hsnd : (X.law.prod X.law).real (univ ×ˢ (ordinaryHold X F t₀ K' C' k n 0 t u y)ᶜ) =
      X.law.real (ordinaryHold X F t₀ K' C' k n 0 t u y)ᶜ := by
    rw [measureReal_def, Measure.prod_prod, measure_univ, one_mul, measureReal_def]
  refine le_trans ?_ (hsnd.trans_le (hold.trans hsmall))
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  have hsup := D.data.support
  have q0 := D.quiet 0
  have q1 := D.quiet (-((3 * t / 4) / X.α))
  have q2 := D.quiet (-((t / 8) / X.α))
  rw [D.law, D.read] at hsup q0 q1 q2
  have hg : ∀ᵐ w ∂X.law.prod X.law, Graphical.good (X.N w.2) :=
    (Measure.quasiMeasurePreserving_snd (μ := X.law)).ae
      ((Cell.search_event X.clocks.1).mono fun _ h => h.1)
  filter_upwards [hsup, q0, q1, q2, hg] with w hw c0 c1 c2 hn hbad
  refine ⟨mem_univ _, fun hold => hbad ?_⟩
  have calm : Calm X t w := ⟨D.data.cut _ hw.1, hn, c0, c1, c2⟩
  refine ⟨calm, fun p hp => ?_⟩
  have h9 := hold K (t / 8) hK (by linarith)
  simp only [hT] at h9
  have h10 := (h9 (by change C' * L ^ n ≤ t / 8; linarith) 0 t le_rfl (by linarith)
    (by linarith) (Ioc 0 (X.physical t))
    ⟨by rw [physical_zero]; exact Ioo_subset_Ioc_self,
      by rw [physical_zero]; exact Ioc_subset_Icc_self⟩).2 _ _ _ _
    (slab_line calm.cut hn ht0.le c0 (own_best hp).1)
  rw [sub_zero, eA, eA'] at h10
  change _ → PiecesBounded X F 0 (t / 8) (C' * L ^ k) _ _ _ _ _ at h10
  rw [hM] at h10
  refine h10 (own_near calm ht0 (by unfold K'; linarith) ?_ hp)
  unfold K'
  nlinarith

/-- The two bands of a near-best path, and its range. -/
theorem control_low (hs : UniformScale.{v}) (hr : UniformPowerRatio.{v})
    (ho : UniformOrdinary.{v}) {K δ : ℝ} (hK : 1 ≤ K) (hδ : 0 < δ) :
    ∃ C t₁ : ℝ, 1 ≤ C ∧ 1 ≤ t₁ ∧
      ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (_ : FilmData X) (t A : ℝ), t₁ ≤ t →
        IsScale X t A → ∀ y : ℤ,
          (X.law.prod X.law).real {w | ¬ Controlled (-(t / X.α)) (t / X.α) y (K * A ^ 2)
            (A / X.d) (filmSpeed X) (C * (A / X.d)) (siteWindow y (C * A ^ 2)) (film X w)} ≤ δ := by
  obtain ⟨M, R, t₁, hM0, hR, ht₁, h⟩ := near_low hs hr ho hK hδ
  have hMR : 0 ≤ M * R := by positivity
  refine ⟨M * R + K, t₁, by linarith, ht₁, fun S _ X D t A ht hA y => ?_⟩
  obtain ⟨F, eA, h6, h⟩ := h S X D t A ht hA
  have := X.prob
  have hA0 : 0 < A := by linarith [hA.1]
  refine le_trans (measureReal_mono ?_) (h y)
  intro w hbad hw
  refine hbad ?_
  refine calm_controlled (s := t / 8) (M := M) hw.1 (by linarith) rfl eA rfl hM0 ?_ ?_ hw.2
  · have : M * 1 ≤ M * R := mul_le_mul_of_nonneg_left hR hM0
    have := mul_le_mul_of_nonneg_right (show M ≤ M * R by linarith) (sq_nonneg A)
    linarith
  · have h7 : M * F (t / 8) ≤ M * (R * A) := mul_le_mul_of_nonneg_left h6 hM0
    have h8 : 0 ≤ K * A := by positivity
    linarith

/-- A near-best path with ends in a window that costs more than c. -/
def Dear (v s l y w b c : ℝ) (Y : AxisZ) : Prop := ∃ p, Own s l y w b Y p ∧ c < p.cost v

/-- The costs of the near-best paths. -/
theorem dear_low (hs : UniformScale.{v}) (hr : UniformPowerRatio.{v})
    (ho : UniformOrdinary.{v}) {K δ : ℝ} (hK : 1 ≤ K) (hδ : 0 < δ) :
    ∃ M t₁ : ℝ, 0 ≤ M ∧ 1 ≤ t₁ ∧
      ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (_ : FilmData X) (t A : ℝ), t₁ ≤ t →
        IsScale X t A → ∀ y : ℤ, (X.law.prod X.law).real {w | Dear (filmSpeed X) (-(t / X.α))
          (t / X.α) y (K * A ^ 2) (A / X.d) (M * (A / X.d)) (film X w)} ≤ δ := by
  obtain ⟨M, R, t₁, hM0, -, ht₁, h⟩ := near_low hs hr ho hK hδ
  refine ⟨M, t₁, hM0, ht₁, fun S _ X D t A ht hA y => ?_⟩
  obtain ⟨F, eA, -, h⟩ := h S X D t A ht hA
  have := X.prob
  have hd : 0 < X.d := Real.sqrt_pos.2 X.pos
  refine le_trans (measureReal_mono ?_) (h y)
  rintro w ⟨p, hp, hc⟩ ⟨hw, hb⟩
  refine hc.not_ge ?_
  obtain ⟨hsl, -⟩ := own_best hp
  have g := (piece_control hw.cut hw.good hw.zero (by linarith) hsl (hb p hp) le_rfl
    (by linarith) le_rfl (by rw [zero_div, neg_zero]; exact hw.zero)).2
  have e1 : p.first = before (-(t / X.α)) := hsl.2.1
  have e2 : p.last = after (-(0 / X.α)) := by
    rw [hsl.2.2, neg_add_cancel, zero_div, neg_zero]
  rw [sub_zero, eA, ← e1, ← e2] at g
  have hh := hsl.1.2.2.1
  have e := splice_cost hw.cut hsl.1 hsl.1.1 hsl.1.2.1 ⟨le_rfl, hh, le_rfl⟩ (filmSpeed X)
  rw [splice_cost_zero hw.cut hsl.1 ⟨hsl.1.1, le_rfl, hh⟩,
    splice_cost_zero hw.cut hsl.1 ⟨hsl.1.2.1, hh, le_rfl⟩, zero_add, add_zero] at e
  rw [e, ← mul_div_assoc, le_div_iff₀' hd]
  exact g

end TetrominoDeposition.Mix.Interior
