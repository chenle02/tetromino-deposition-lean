/-
Le Chen. T:sh-order, I4a, following SQ1 Q4d. Recover the limiting speed from the repeated
block. Book, Chapter 20. Adapted from Sh/Scales/BlockSpeed.lean for the upright bar (move
reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightScales.BlockFine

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

variable {g : ℝ → ℝ} {L A f : Time → ℝ} {ν : Measure (Profile ℝ)} {cap : ℝ}

lemma speed_data (I : Inputs.{u}) (V : Model.{u} g L ν) (H : Clocks P N) :
    (∀ t i, Integrable (Upright.field N t 0 i) P) ∧
    (∀ t : Time, Upright.Growth.mean P N t 0 ≤ t*g 0) ∧
    Tendsto (fun t : Time => Upright.Growth.mean P N t 0 / t) atTop (𝓝 (g 0)) := by
  obtain ⟨g',hg'⟩ := speed_laws I
  obtain ⟨he,hi,hm,ht,_⟩ := hg' Ω P N H
  rw [(V.laws _ P N H).1] at he
  subst g'
  exact ⟨fun t i => hi t 0 i, fun t => hm t 0,ht 0⟩

/-- Markov's inequality on the absolute deviation. -/
lemma deviation (I : Inputs.{u}) (V : Model.{u} g L ν) (H : Clocks P N) (t : Time)
    (b : ℝ) :
    b * P.real {ω | b ≤ |Upright.field N t 0 0 ω - Upright.Growth.mean P N t 0|} ≤ L t := by
  rw [← (V.laws _ P N H).2 t]
  exact mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
    (((speed_data I V H).1 t 0).sub (integrable_const _)).abs b

lemma mean_bound (I : Inputs.{u}) (V : Model.{u} g L ν) (H : Clocks P N) (t : Time)
    {b : ℝ} (hb : P.real (field N ⁻¹' high t b {0}) ≤ 1/2) :
    Upright.Growth.mean P N t 0 ≤ b + 2 * L t := by
  let m := Upright.Growth.mean P N t 0
  have hp := deviation I V H t (m-b)
  have hn : 0 ≤ L t := by rw [← (V.laws _ P N H).2 t]; exact integral_nonneg fun _ => abs_nonneg _
  by_contra! hf
  have hcov : univ ⊆ field N ⁻¹' high t b {0} ∪
      {ω | m-b ≤ |Upright.field N t 0 0 ω - Upright.Growth.mean P N t 0|} := by
    intro ω _
    rcases lt_or_ge b (Upright.field N t 0 0 ω) with h|h
    · exact .inl ⟨0,Finset.mem_singleton_self _,h⟩
    exact .inr (le_trans (show m-b ≤ -(Upright.field N t 0 0 ω - Upright.Growth.mean P N t 0) by unfold m; linarith only [h]) (neg_le_abs _))
  have he := (measureReal_mono (μ := P) hcov).trans (measureReal_union_le _ _)
  rw [probReal_univ] at he
  unfold m at hp he
  nlinarith only [hp,he,hb,hf,hn]

lemma speed_bound (I : Inputs.{u}) (V : Model.{u} g L ν) (E : Regular g L A f cap)
    (H : Clocks P N) (hr : 1 ≤ r) (d : ℝ)
    (hp : ∀ k : ℕ, 1 ≤ k → P.real (field N ⁻¹' high (k*r) (k*d) {0}) ≤ 1/2) :
    (r:ℝ) * g 0 ≤ d := by
  obtain ⟨R,_,hR⟩ := E.2.2
  have hr' := zero_lt_one.trans_le hr
  have hr0 : (0:ℝ) < r := by exact_mod_cast hr'
  have ht : Tendsto (fun k : ℕ => (k:Time)*r) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hr'
  have hm := (speed_data I V H).2.2.comp ht
  have ht' : Tendsto (fun k : ℕ => (k:ℝ)*r) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hr0
  have he : Tendsto (fun k : ℕ => d/r + 2*R * (Real.sqrt (k*r))⁻¹) atTop (𝓝 (d/r)) := by
    have hi := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp ht')
    simpa only [comp_apply,mul_zero,add_zero] using ((hi.const_mul (2*R)).const_add (d/r))
  refine (le_div_iff₀' hr0).mp (le_of_tendsto_of_tendsto hm he ?_)
  filter_upwards [eventually_ge_atTop 1, ht.eventually (eventually_ge_atTop 1)] with k hk hkr
  have hk' : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have hv : (0:ℝ) < ((k*r : Time) : ℝ) := by simpa using mul_pos hk' hr0
  have hl := (E.2.1 _ hkr).2.2.1.1
    (mem_image_of_mem _ (show (k:Time)*r ∈ Icc 1 (k*r) from ⟨hkr,le_rfl⟩))
  simp only [div_self hv.ne',Real.one_rpow,mul_one] at hl
  have ha := hl.trans (hR _ hkr)
  have hu := mean_bound I V H _ (hp k hk)
  simp only [comp_apply,NNReal.coe_mul,NNReal.coe_natCast] at ha ⊢
  refine le_trans (div_le_div_of_nonneg_right
    (show Upright.Growth.mean P N (k*r) 0 ≤ k*d + 2*R*Real.sqrt (k*r) by linarith only [hu,ha])
      (mul_pos hk' hr0).le) ?_
  rw [add_div,mul_div_mul_left _ _ hk'.ne',mul_div_assoc,Real.sqrt_div_self]

lemma from_block (I : Inputs.{u}) (V : Model.{u} g L ν) (E : Regular g L A f cap)
    (H : Clocks P N) (hr : 1 ≤ r) (ht : Block P N r v B l)
    (hl : 0 < l) (hB : 0 < B)
    (hD : ∀ k : ℕ, 1 ≤ k → chainCost^k * Real.exp (-(k*D)/2) ≤ 1/2) :
    (r:ℝ) * g 0 ≤ D*B + r*v := by
  refine speed_bound I V E H hr _ fun k hk => ?_
  have hF : narrow {0} (B/l) := by simpa [narrow] using (div_pos hB hl).le
  rw [show (k:ℝ)*(D*B + r*v) = k*D*B + k*r*v by ring]
  exact (iterate_block I.1 H ht hl hB k _ _ hF).trans (hD k hk)

end TetrominoDeposition.Sh.UprightScales.Mult
