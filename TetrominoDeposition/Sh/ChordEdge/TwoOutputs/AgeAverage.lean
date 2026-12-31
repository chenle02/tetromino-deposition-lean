/-
Le Chen. B4, continuous age averages and near outputs. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.ChordEdge.TwoOutputs.AgeFixed

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Sh.ChordEdge.TwoOutputs

open Graphical Cell

variable {μ : Measure Mark} {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → Counts} {B : Ω → Marks}
  {r T v C b H : ℝ}

/-- For the continuous age integral it suffices to write the mean
separation as a difference of monotone functions. -/
lemma gap_int (hμ : 0 < chordClock μ) (hc : Inputs μ P N B) (b H : ℝ) (i j : ℤ) :
    IntegrableOn (fun u => gap μ P N B (u+b) i j) (Icc 0 H) volume := by
  let F := fun u => ∫ ω, max (chordScore μ N B (u+b) 0 i ω) (chordScore μ N B (u+b) 0 j ω) ∂P
  let G := fun u => avg μ P N B (u+b)
  have hm : Monotone F := by
    intro s t h
    have hst := add_le_add_left h b
    refine integral_mono_ae ((age_int hc (s+b) i).sup (age_int hc (s+b) j))
      ((age_int hc (t+b) i).sup (age_int hc (t+b) j)) ?_
    filter_upwards [age_mono hμ hc i hst,age_mono hμ hc j hst] with ω hi hj
    exact max_le_max hi hj
  have hg : Monotone G := age_mean_mono hμ hc b 0
  have hF : IntegrableOn F (Icc 0 H) volume := (hm.monotoneOn _).integrableOn_isCompact isCompact_Icc
  have hG : IntegrableOn G (Icc 0 H) volume := (hg.monotoneOn _).integrableOn_isCompact isCompact_Icc
  have hi : IntegrableOn (fun u => F u-G u) (Icc 0 H) volume := hF.sub hG
  refine (Integrable.const_mul hi 2).congr ?_
  filter_upwards with u
  dsimp only [F,G]
  rw [age_max hc]
  ring

lemma gap_shift (hc : Inputs μ P N B) (s : ℝ) (i j z : ℤ) :
    gap μ P N B s (i+z) (j+z) = gap μ P N B s i j := by
  let t := chordTime μ s
  have hm : Measurable fun X : ScoreField =>
      |(X i (initialWindow t) .output 0).1 - (X j (initialWindow t) .output 0).1| :=
    continuous_abs.measurable.comp
      ((observe_meas .output 0 t i).fst.sub (observe_meas .output 0 t j).fst)
  exact ((score_field_law hc z).comp hm).integral_eq

lemma gap_subadd (hc : Inputs μ P N B) (s : ℝ) (i j : ℤ) :
    gap μ P N B s (i+j) 0 ≤ gap μ P N B s i 0 + gap μ P N B s j 0 := by
  have he := gap_shift hc s i 0 j
  rw [zero_add] at he
  rw [← he]
  unfold gap
  have hi : Integrable (fun ω => |chordScore μ N B s 0 (i+j) ω - chordScore μ N B s 0 j ω|) P :=
    ((age_int hc s (i+j)).sub (age_int hc s j)).abs
  have hj : Integrable (fun ω => |chordScore μ N B s 0 j ω - chordScore μ N B s 0 0 ω|) P :=
    ((age_int hc s j).sub (age_int hc s 0)).abs
  rw [← integral_add hi hj]
  exact integral_mono ((age_int hc s _).sub (age_int hc s _)).abs (hi.add hj)
    fun _ => abs_sub_le _ _ _

def ageGap (μ : Measure Mark) (P : Measure Ω) (N : Ω → Counts) (B : Ω → Marks)
    (b H : ℝ) (i j : ℤ) := (∫ u in Icc 0 H, gap μ P N B (u+b) i j) / H

lemma ageGap_shift (hc : Inputs μ P N B) (b H : ℝ) (i j z : ℤ) :
    ageGap μ P N B b H (i+z) (j+z) = ageGap μ P N B b H i j := by
  unfold ageGap
  simp only [gap_shift hc]

lemma ageGap_subadd (hμ : 0 < chordClock μ) (hc : Inputs μ P N B) (b : ℝ)
    (hH : 0 < H) (i j : ℤ) :
    ageGap μ P N B b H (i+j) 0 ≤ ageGap μ P N B b H i 0 + ageGap μ P N B b H j 0 := by
  have hi := gap_int hμ hc b H
  unfold ageGap
  rw [← add_div,← integral_add (hi i 0) (hi j 0)]
  exact div_le_div_of_nonneg_right
    (integral_mono (hi _ _) ((hi _ _).add (hi _ _)) (fun u => gap_subadd hc (u+b) i j)) hH.le

/-- One cutoff in H, independent of the two sites, from the mean increment. -/
lemma age_near (hμ : 0 < chordClock μ) (hc : Inputs μ P N B) (hs : Sizes μ P N B v)
    (hr : 1 ≤ r) (hT : r ≤ T) (hb : 0 ≤ b) (hC : 0 < C) :
    ∀ᶠ H : ℝ in atTop, ∀ i j : ℤ,
      AtLeast P (1-1/4) (fun ω => ∃ q : ℤ, passage (N ω) (B ω) 0 (chordTime μ r) i 0 = ↑q ∧
        r*v-C*scale μ P N B v T r ≤ q) →
      AtLeast P (1-1/4) (fun ω => ∃ q : ℤ, passage (N ω) (B ω) 0 (chordTime μ r) j 0 = ↑q ∧
        r*v-C*scale μ P N B v T r ≤ q) →
      ageGap μ P N B b H i j ≤ 4*(2+C)*scale μ P N B v T r := by
  let M := scale μ P N B v T r
  have hM : 1 ≤ M := ((hs T (hr.trans hT)).2 r ⟨hr,hT⟩).2.2.1
  have hr₀ := zero_lt_one.trans_le hr
  filter_upwards [age_drift hμ hc hs b r M hb hr₀ (zero_lt_one.trans_le hM),
    eventually_gt_atTop 0] with H h Hpos i j hi hj
  let f := fun u => avg μ P N B (u+r+b) - avg μ P N B (u+b)
  let k := (1+C)*M-r*v
  have hf : IntegrableOn f (Icc 0 H) volume := h.1
  have hv : (∫ u in Icc 0 H, f u) / H ≤ r*v + M := h.2
  have hk : IntegrableOn (fun _ => k) (Icc 0 H) volume := integrableOn_const (by simp)
  have hfk : IntegrableOn (fun u => f u + k) (Icc 0 H) volume := hf.add hk
  have hp : (∫ u in Icc 0 H, gap μ P N B (u+b) i j) ≤
      ∫ u in Icc 0 H, 4*(f u + k) := by
    refine integral_mono_ae (gap_int hμ hc b H i j) (Integrable.const_mul hfk 4) ?_
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := 0) (b := H))]
      with u hu
    have ha := age_fixed hμ hc hs (add_nonneg hu.1 hb) hr hT hC hi hj
    rw [add_right_comm u b r] at ha
    exact ha
  rw [integral_const_mul,integral_add hf hk,setIntegral_const,Real.volume_real_Icc_of_le Hpos.le,
    sub_zero,smul_eq_mul] at hp
  unfold ageGap
  rw [div_le_iff₀ Hpos] at hv ⊢
  change _ ≤ 4*(2+C)*M*H
  unfold k at hp
  linarith only [hp,hv]

end TetrominoDeposition.Sh.ChordEdge.TwoOutputs
