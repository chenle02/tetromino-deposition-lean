/-
Le Chen. Proof of L:mix-a31, part one: the strip and its rewards in sticky
units, read from the record of the interval, and the flat score with its mean deviation.
The strip maximum and its independent copy are those of `Cell.PhysicalConfinement`.
-/
module

public import TetrominoDeposition.Mix.PathMotionTarget
public import TetrominoDeposition.Cell.PhysicalConfinementTarget
public import TetrominoDeposition.Cell.PhysicalConfinement.DriftStats
import TetrominoDeposition.Mix.PathMotionClosure
import TetrominoDeposition.Cell.PhysicalModulusBridge
import TetrominoDeposition.Cell.PhysicalModulusCuts
import TetrominoDeposition.Cell.RealMeanBound
import TetrominoDeposition.Ages.SpeedInputSpread
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Mix.StripLoss

open Ages Graphical Cell
open Ages (Diagram)
open Cell.PhysicalModulus (route_modSlab_iff modOrdCut_of_route modOrdCut_at_right)
open Cell.PhysicalConfinement (FlatStats flatOrigin)
open PathMotion (sticky_physical physical_mono)

section Record

variable {n : Counts} {b : Marks} {w D r : Time} {cs : List ℤ} {x y q p : ℤ}

lemma record_ord (hn : good n) (hr : r ≤ D) :
    modOrdCut (modSlab n b w (w+D)).1 (modSlab n b w (w+D)).2 0 D cs x y q r p ↔
      modOrdCut n b w (w+D) cs x y q (w+r) p := by
  have h₂ (l : List ℤ) (x y q : ℤ) := route_modSlab_iff hn b w D 0 r hr (cs := l) (x := x)
    (y := y) (q := q)
  simp only [add_zero] at h₂
  unfold modOrdCut
  simp only [route_modSlab_iff hn b w D r D le_rfl, h₂]

lemma record_cut (hn : good n) (hr : r ≤ D) (e : Bool) :
    modCutPos (modSlab n b w (w+D)).1 (modSlab n b w (w+D)).2 0 D cs x y q r e p ↔
      modCutPos n b w (w+D) cs x y q (w+r) e p := by
  cases e
  · exact record_ord hn hr
  simp only [modCutPos, record_ord hn hr, add_eq_left]
  apply or_congr_right
  constructor
  · rintro ⟨r₀, -, hr₀, h₀⟩
    refine ⟨w + r₀, le_self_add, add_lt_add_right hr₀ _, fun R hR hRr haR => ?_⟩
    obtain ⟨r', rfl⟩ := exists_add_of_le haR
    have h' := (add_lt_add_iff_left w).1 hRr
    exact (record_ord hn (h'.le.trans hr)).1 (h₀ r' ((add_le_add_iff_left w).1 hR) h' bot_le)
  · rintro ⟨R, hR, hr₀, h₀⟩
    obtain ⟨r₀, rfl⟩ := exists_add_of_le hR
    refine ⟨r₀, bot_le, (add_lt_add_iff_left w).1 hr₀, fun r' h₁ h₂ _ => ?_⟩
    exact (record_ord hn (h₂.le.trans hr)).2
      (h₀ (w+r') (add_le_add_right h₁ _) (add_lt_add_right h₂ _) le_self_add)

/-- The record of the interval has the same rewards in the strip. -/
lemma record_values (hn : good n) (z v₀ a ζ K : ℝ) :
    physicalStripValues (modSlab n b w (w+D)).1 (modSlab n b w (w+D)).2 0 D z v₀ a ζ K =
      physicalStripValues n b w D z v₀ a ζ K := by
  have hroute (l : List ℤ) (x y q : ℤ) := route_modSlab_iff hn b w D 0 D le_rfl (cs := l)
    (x := x) (y := y) (q := q)
  simp only [add_zero] at hroute
  have hstrip (l : List ℤ) (x y q : ℤ) :
      inPhysicalStrip (modSlab n b w (w+D)).1 (modSlab n b w (w+D)).2 0 D z a ζ l x y q ↔
        inPhysicalStrip n b w D z a ζ l x y q := by
    have hage (r : Time) : modBackAge 0 D r = modBackAge w D (w+r) := by
      simp only [modBackAge, NNReal.coe_add, NNReal.coe_zero]
      ring
    unfold inPhysicalStrip
    simp only [zero_add]
    constructor
    · intro h R e p hR hp
      obtain ⟨r, rfl⟩ := exists_add_of_le hR.1
      have hr := (add_le_add_iff_left w).1 hR.2
      rw [← hage]
      exact h r e p ⟨bot_le, hr⟩ ((record_cut hn hr e).2 hp)
    · intro h r e p hr hp
      rw [hage]
      exact h (w+r) e p ⟨le_self_add, add_le_add_right hr.2 w⟩ ((record_cut hn hr.2 e).1 hp)
  simp only [physicalStripValues, zero_add, hroute, hstrip]

/-- The bits behind the marks. Every mark of a record is a cell. -/
def unmark (m : Marks) : Bits := fun p => (m p).2

lemma unmark_meas : Measurable unmark :=
  Measurable.of_eval fun p => measurable_snd.comp (measurable_pi_apply p)

lemma record_marks (n : Counts) (B : Bits) (w e : Time) :
    marks (unmark (modSlab n (marks B) w e).2) = (modSlab n (marks B) w e).2 := by
  funext p
  simp only [marks, unmark, modSlab, resumeAt, stopped, cell]
  split_ifs <;> rfl

end Record

section Units

variable {S : Type*} [MeasurableSpace S] (X : Diagram S)

/-- The speed of the physical clock at slope zero. -/
def still : ℝ := velocity X.law X.N (marks ∘ X.B) 0

lemma speed_still : X.speed 0 = still X / X.d - X.drift := by
  simp only [Diagram.speed, still, zero_div]

lemma still_age {t : ℝ} (ht : 0 ≤ t) :
    X.d * ((X.physical t : ℝ) * still X) = X.drift * t + t * X.speed 0 := by
  have hd := X.d_pos
  have h₁ := sticky_physical X ht
  have h₂ : X.d ^ 2 = X.α := Real.sq_sqrt X.pos.le
  have key (T : ℝ) (hT : t = X.d ^ 2 * T) :
      X.d * (T * still X) = X.drift * t + t * (still X / X.d - X.drift) := by
    rw [hT]
    field_simp
    ring
  rw [speed_still]
  exact key _ (by rw [h₂, h₁])

lemma value_units {t A : ℝ} (ht : 0 ≤ t) (q : ℤ) :
    pathValue X t A q = X.d * (((q:ℝ) - (X.physical t : ℝ) * still X) / A) := by
  have h := still_age X ht
  unfold pathValue
  rw [mul_div_assoc', mul_sub, h]
  ring

/-- The strip of L:mix-a31 is the strip of the physical clock. -/
lemma strip_units {e t A ζ z : ℝ} (he : 0 ≤ e) (ht : 0 < t) (ω : S) (cs : List ℤ) (x y q : ℤ) :
    inMovingStrip X e t A ζ z ω cs x y q ↔
      inPhysicalStrip (X.N ω) (marks (X.B ω)) (X.physical e) (X.physical t) z A ζ cs x y q := by
  have hα := X.pos
  have hT := sticky_physical X ht.le
  have hT0 : 0 < (X.physical t : ℝ) := 
    pos_of_mul_pos_right (by rw [hT]; exact ht : 0 < (X.α : ℝ) * X.physical t) hα.le
  have hadd : ∀ l : ℝ, l ≤ t →
      X.physical (e + t - l) = X.physical e + X.physical (t - l) := fun l hl => by
    rw [add_sub_assoc, X.physical_add he (sub_nonneg.2 hl)]
  have hline : ∀ l : ℝ, l ≤ t → modBackAge (X.physical e) (X.physical t) (X.physical (e+t-l)) *
      A ^ 2 / (X.physical t : ℝ) = l * A ^ 2 / t := fun l hl => by
    have h₁ := sticky_physical X (sub_nonneg.2 hl)
    rw [hadd l hl, modBackAge, NNReal.coe_add, NNReal.coe_add, div_eq_div_iff hT0.ne' ht.ne']
    linear_combination -(A ^ 2 * ((X.physical t : ℝ) - X.physical (t-l))) * hT +
      A ^ 2 * (X.physical t : ℝ) * (hT - h₁)
  unfold inMovingStrip inPhysicalStrip siteOn
  rw [X.physical_add he ht.le]
  constructor
  · intro h r f p hr hp
    obtain ⟨u, rfl⟩ := exists_add_of_le hr.1
    have hu : (u:ℝ) ≤ X.physical t := NNReal.coe_le_coe.2 ((add_le_add_iff_left _).1 hr.2)
    have hu' : (X.α : ℝ) * u ≤ t := by
      rw [← hT]
      exact mul_le_mul_of_nonneg_left hu hα.le
    have hl : t - X.α * u ≤ t := sub_le_self _ (mul_nonneg hα.le u.2)
    have hcut : X.physical (e + t - (t - X.α * u)) = X.physical e + u := by
      rw [hadd _ hl, sub_sub_cancel, Diagram.physical, Diagram.physical,
        mul_div_cancel_left₀ _ hα.ne', Real.toNNReal_coe]
    have := h (t - X.α * u) ⟨sub_nonneg.2 hu', hl⟩ f p (by rwa [hcut])
    rwa [← hline _ hl, hcut] at this
  · intro h l hl f p hp
    rw [← hline l hl.2]
    refine h _ f p ?_ hp
    rw [hadd l hl.2]
    exact ⟨le_self_add, add_le_add_right (physical_mono X (by linarith [hl.1])) _⟩

/-- The rewards of L:mix-a31 are d times those of the physical clock with the cutoff M / d. -/
lemma values_units {e t A ζ M z : ℝ} (he : 0 ≤ e) (ht : 0 < t) (ω : S) :
    stripValues X e t A ζ M z ω = (fun u => X.d * u) ''
      physicalStripValues (X.N ω) (marks (X.B ω)) (X.physical e) (X.physical t) z (still X) A ζ
        (M / X.d) := by
  have hd := X.d_pos
  unfold stripValues physicalStripValues pathOn
  rw [image_insert_eq, X.physical_add he ht.le]
  congr 1
  · field_simp
  · ext u
    constructor
    · rintro ⟨x, y, q, cs, h₁, h₂, rfl⟩
      exact ⟨_, ⟨x, y, q, cs, h₁, (strip_units X he ht ω cs x y q).1 h₂, rfl⟩,
        (value_units X ht.le q).symm⟩
    · rintro ⟨_, ⟨x, y, q, cs, h₁, h₂, rfl⟩, rfl⟩
      exact ⟨x, y, q, cs, h₁, (strip_units X he ht ω cs x y q).2 h₂, (value_units X ht.le q).symm⟩

lemma greatest_units {e t A ζ M z u : ℝ} (he : 0 ≤ e) (ht : 0 < t) {ω : S}
    (h : IsGreatest (physicalStripValues (X.N ω) (marks (X.B ω)) (X.physical e) (X.physical t) z
      (still X) A ζ (M / X.d)) u) : IsGreatest (stripValues X e t A ζ M z ω) (X.d * u) := by
  rw [values_units X he ht]
  exact ⟨mem_image_of_mem _ h.1, by
    rintro _ ⟨v, hv, rfl⟩
    exact mul_le_mul_of_nonneg_left (h.2 hv) X.d_pos.le⟩

/-- At the backward age zero the path is at its output. -/
lemma start_site {e t : ℝ} (ht : 0 ≤ t) {ω : S} {cs : List ℤ} {x y q : ℤ}
    (h : pathOn X e t ω cs x y q) : siteOn X e t ω cs x y q 0 false y := by
  unfold siteOn
  rw [sub_zero]
  obtain ⟨p, hp⟩ := modOrdCut_of_route (physical_mono X (by linarith)) le_rfl h
  obtain rfl := modOrdCut_at_right hp
  exact hp

/-- The normalized flat score at the origin. -/
lemma origin_units {t A : ℝ} (ht : 0 ≤ t) (ω : S) :
    flatOrigin X.N X.B (X.physical t) (still X) (A / X.d) ω =
      (X.score 0 t 0 0 ω - t * X.speed 0) / A := by
  have hd := X.d_pos
  have h := still_age X ht
  rw [SpeedInputProof.score_eq X t 0 0 ω, zero_div]
  unfold flatOrigin
  rw [div_div_eq_mul_div]
  congr 1
  linarith

/-- Half of the mean deviation lies below any level above the mean. -/
lemma lower_part {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → ℝ} {c : ℝ} (hi : Integrable Z P) (hm : ∫ ω, Z ω ∂P ≤ 0)
    (h : c ≤ ∫ ω, |Z ω - ∫ ω', Z ω' ∂P| ∂P) : c / 2 ≤ ∫ ω, max (-Z ω) 0 ∂P := by
  set m := ∫ ω, Z ω ∂P with hmd
  have hn : Integrable (fun ω => max (-Z ω) 0) P := hi.neg.sup (integrable_const _)
  have hc : Integrable (fun ω => Z ω - m) P := hi.sub (integrable_const _)
  have hle : ∫ ω, |Z ω - m| ∂P ≤ ∫ ω, (2 * max (-Z ω) 0 + (Z ω - m)) ∂P := by
    refine integral_mono hc.abs ((hn.const_mul 2).add hc) fun ω => ?_
    have h₁ := le_max_left (-Z ω) 0
    have h₂ := le_max_right (-Z ω) 0
    simp only
    rw [abs_le]
    constructor <;> linarith
  rw [integral_add (hn.const_mul 2) hc, integral_const_mul,
    integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul, ← hmd] at hle
  linarith

/-- E:mix-13 and the second moment of B7, for the flat score at the origin. -/
theorem origin_flat {t A c D : ℝ} (ht : 0 ≤ t) (hA : 0 < A) (hdev : c * A ≤ X.fluct t 0)
    (hi : Integrable (fun ω => (X.score 0 t 0 0 ω - t * X.speed 0) ^ 2) X.law)
    (h2 : ∫ ω, (X.score 0 t 0 0 ω - t * X.speed 0) ^ 2 ∂X.law ≤ (D * A) ^ 2) :
    FlatStats X.law (flatOrigin X.N X.B (X.physical t) (still X) (A / X.d)) (c / 2) (D ^ 2) := by
  have := X.prob
  have hd := X.d_pos
  have he : flatOrigin X.N X.B (X.physical t) (still X) (A / X.d) =
      fun ω => (X.score 0 t 0 0 ω - t * X.speed 0) / A := funext (origin_units X ht)
  have hs := SpeedInputProof.score_int X 0 t 0 0
  have hz : Integrable (fun ω => (X.score 0 t 0 0 ω - t * X.speed 0) / A) X.law :=
    (hs.sub (integrable_const _)).div_const A
  have hmean : ∫ ω, X.score 0 t 0 0 ω ∂X.law ≤ t * X.speed 0 := by
    have h := mean_below_speed (cell_inputs X.clocks) .output 0 0 (X.physical t)
    have hi₀ : Integrable (fun ω => scoreFromZero X.N (marks ∘ X.B) .output 0 0 (X.physical t) ω)
        X.law := fromZero_int (cell_inputs X.clocks) .output 0 0 _
    have h₁ := still_age X ht
    simp only [SpeedInputProof.score_eq X t 0 0, zero_div]
    rw [integral_sub (hi₀.const_mul _) (integrable_const _), integral_const_mul, integral_const,
      probReal_univ, one_smul]
    have h₂ := mul_le_mul_of_nonneg_left h hd.le
    change _ ≤ X.d * (still X * _) at h₂
    linarith
  have hint : ∫ ω, (X.score 0 t 0 0 ω - t * X.speed 0) / A ∂X.law =
      (X.mean t 0 - t * X.speed 0) / A := by
    rw [integral_div, integral_sub hs (integrable_const _), integral_const, probReal_univ, one_smul]
    rfl
  rw [he]
  refine ⟨hz, ?_, lower_part hz ?_ ?_, ?_, ?_⟩
  · rw [hint]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hmean) hA.le
  · rw [hint]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hmean) hA.le
  · rw [hint]
    have h (ω : S) : |(X.score 0 t 0 0 ω - t * X.speed 0) / A - (X.mean t 0 - t * X.speed 0) / A| =
        |X.score 0 t 0 0 ω - X.mean t 0| / A := by
      rw [← sub_div, abs_div, abs_of_pos hA]
      congr 2
      ring
    simp only [h, integral_div]
    exact (le_div_iff₀ hA).2 hdev
  · simpa only [div_pow] using hi.div_const (A^2)
  · simp only [div_pow, integral_div]
    rw [div_le_iff₀ (by positivity), ← mul_pow]
    exact h2

end Units

end TetrominoDeposition.Mix.StripLoss
