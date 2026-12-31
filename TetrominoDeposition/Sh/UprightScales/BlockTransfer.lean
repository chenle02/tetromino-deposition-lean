/-
Le Chen. T:sh-order, I4a, following SQ1 Q4d. Compare a chosen input to a fixed terminal
output. Book, Chapter 20. Adapted from Sh/Scales/BlockTransfer.lean for the upright bar (move
reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightScales.BlockStage

public import TetrominoDeposition.Ages.TransferConeCover
public import TetrominoDeposition.Ages.TransferConeSeries

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.UprightScales.Mult

open Graphical
open Cell hiding later

universe u

open TetrominoDeposition.Sh.UprightScales.Path Ages.Diagram

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {T t r s : Time} {v B l C c z V D h : ℝ} {F : Finset ℤ}

variable {τ : Time} {w a b μ : ℝ}

lemma hit_prob (I : AnchorLayer.{u}) (H : Clocks P N) (hc : Connect.{u} v τ D w C)
    {x y : ℤ} (hx : |(x:ℝ)-y| ≤ w) :
    P.real (field N ⁻¹' (hit τ x y (τ*v - C*D))ᶜ) ≤ 1 / 4 := by
  have hshift : field N ⁻¹' (hit τ x y (τ*v - C*D))ᶜ =
      (fun ω => shift y (field N ω)) ⁻¹' (hit τ (x-y) 0 (τ*v - C*D))ᶜ := by
    ext ω
    simp [hit,shift]
  rw [hshift,eq_law ((fields I H).2.1 y) (hit_m _ _ _ _).compl]
  refine le_trans (mono_ae ?_) (hc Ω P N H (x-y) (by simpa using hx))
  filter_upwards [(fields I H).1] with ω hn hω
  exact lt_of_not_ge fun h' => hω ((hit_zero hn _ _ _ _).mpr h')

lemma transfer (I : AnchorLayer.{u}) (H : Clocks P N) (hc : Connect.{u} v τ D w C)
    (hF : narrow F w) (s : Time) (z μ : ℝ) :
    P.real {ω | ∃ x ∈ F, z < flat s x (field N ω) + τ*v - μ - C*D} ≤
      4 * P.real {ω | z < |Upright.field N (s+τ) 0 0 ω - μ|} := by
  classical
  rcases F.eq_empty_or_nonempty with hf|⟨y,hy⟩
  · simp [hf,measureReal_nonneg]
  let A (x : F) := {ω | z < flat s x.val (field N ω) + τ*v - μ - C*D}
  let J : Set AnchorField := {X | z < |flat (s+τ) 0 X - μ|}
  let R := (fun ω => shift y (field N ω)) ⁻¹' J
  let E (x : F) := (hit τ x.val y (τ*v - C*D))ᶜ
  have hr : P.real R = P.real {ω | z < |Upright.field N (s+τ) 0 0 ω - μ|} :=
    eq_law ((fields I H).2.1 y) (A := J)
      (measurableSet_lt measurable_const (continuous_abs.measurable.comp ((flat_m _ _).sub measurable_const)))
  have hm (x : F) : NullMeasurableSet (A x) P :=
    ((fields I H).2.1 0).aemeasurable_snd.nullMeasurableSet_preimage
      (s := {X | z < flat s x.val X + τ*v - μ - C*D})
      (measurableSet_lt measurable_const (by have := flat_m s x.val; fun_prop))
  have hscan : P.real ((⋃ x, A x) ∩ Rᶜ) ≤ 1/4 * P.real (⋃ x, A x) := by
    refine scan (Y := fun _ : F => Past s) (Z := fun _ => AnchorField)
      (fun _ ω => past s (field N ω)) (fun _ ω => later s (field N ω))
      (fun _ => (fields I H).2.2.2 s) A hm ?_ E (fun _ => (hit_m _ _ _ _).compl) ?_ ?_
    · intro i x _
      exact ⟨{X | z < (X x.val ⟨initialWindow s,le_rfl⟩).2 .output 0 + τ*v - μ - C*D},
        measurableSet_lt measurable_const (by fun_prop), rfl⟩
    · intro x
      rw [eq_law ((fields I H).2.2.1 s) (hit_m _ _ _ _).compl]
      exact hit_prob I H hc (abs_sub_le_iff.mpr ⟨hF _ x.property _ hy,hF _ hy _ x.property⟩)
    · intro x
      filter_upwards [(fields I H).1] with ω hn hx hr' h
      have he := flat_extend hn (le_add_of_nonneg_right bot_le) ((hit_iff hn _ _ _ _ _).mp h)
      change z < flat s x.val (anchorField (3/4) (N ω)) + τ*v - μ - C*D at hx
      rw [flat_run hn] at hx
      apply hr'
      change z < |flat (s+τ) (0+y) (anchorField (3/4) (N ω)) - μ|
      rw [zero_add,flat_run hn]
      exact lt_of_lt_of_le (by linarith only [he,hx]) (le_abs_self _)
  have hsub : (⋃ x, A x) ⊆ R ∪ ((⋃ x, A x) ∩ Rᶜ) :=
    fun _ ha => or_iff_not_imp_left.mpr fun hr' => ⟨ha,hr'⟩
  refine le_trans (measureReal_mono (s₂ := ⋃ x, A x) ?_) ?_
  · rintro ω ⟨x,hx,h⟩
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,h⟩
  · linarith only [hscan,hr,(measureReal_mono (μ := P) hsub).trans (measureReal_union_le _ _),
      show 0 ≤ P.real R from measureReal_nonneg]

/-- Sum the translated deviations using Ages.TransferConeSeries. -/
lemma prefix_cone (I : Inputs.{u}) {g : ℝ → ℝ} {L : Time → ℝ} {ν : Measure (Profile ℝ)}
    (V : Model.{u} g L ν) (H : Clocks P N) (hc : Connect.{u} v τ D w C)
    (hw : 0 < w) (hz : 0 < z) (hb : 0 < b) (s : Time) (m : ℝ) :
    P.real {ω | ∃ x : ℤ, z + b*|(x:ℝ)-m| <
        flat s x (field N ω) + τ*v - Upright.Growth.mean P N (s+τ) 0 - C*D} ≤
      8 * (1/z + 1/(b*w)) * L (s+τ) := by
  let E (x : ℤ) (ω : Ω) := z + b*|(x:ℝ)-m| <
    flat s x (field N ω) + τ*v - Upright.Growth.mean P N (s+τ) 0 - C*D
  have hi := (((speed_data I V H).1 (s+τ) 0).sub
    (integrable_const (Upright.Growth.mean P N (s+τ) 0))).abs
  obtain ⟨ha,hbound⟩ := transfer_cone_series hi
    (Eventually.of_forall fun _ => abs_nonneg _) hz (mul_pos hb hw)
  change _ ≤ _ * Upright.Growth.mad P N (s+τ) 0 at hbound
  rw [(V.laws _ P N H).2] at hbound
  refine le_trans (transfer_cone_cover hw m E (ha.mul_left 4) ?_) ?_
  · intro j F hF hd
    refine le_trans (measureReal_mono ?_) (transfer I.1 H hc hF s (z+j*(b*w))
      (Upright.Growth.mean P N (s+τ) 0))
    rintro ω ⟨x,hx,hx'⟩
    refine ⟨x,hx,lt_of_le_of_lt (add_le_add le_rfl ?_) hx'⟩
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hd x hx) hb.le
  rw [tsum_mul_left]
  linarith only [hbound]

end TetrominoDeposition.Sh.UprightScales.Mult
