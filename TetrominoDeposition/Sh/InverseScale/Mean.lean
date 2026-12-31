/-
Le Chen. T:sh-order. The two parts of the first moment about sv: the defect of the
mean, from the stationary start, and the mean deviation, from two distant sites. Book, Chapter
20.
-/
module

public import TetrominoDeposition.Sh.InverseScale.Tails
public import TetrominoDeposition.Sh.InverseScale.Meet
public import TetrominoDeposition.Sh.InverseScale.Allowance
public import TetrominoDeposition.Cell.FixedSecondFluct
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.InverseScale

open Graphical Cell Cell.MeetBound Ages

universe u

/-- V1 for the stationary profile, at every centre. -/
lemma profile_moments {ν : Measure (Profile ℝ)} [IsProbabilityMeasure ν] {c : ℝ} {C : ℝ → ℝ}
    (hC : ∀ q, 1 ≤ q → 0 < C q) (hV : AnchorProfileMoments.{u} c C) (hA : AnchorAttains.{u} 0 ν)
    (hP : CommonPast.{u} 0 ν) : SpatialMoments ν id (fun p => C p ^ (p : ℝ)) := by
  intro p hp y m hm
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  obtain ⟨h₁, -, -, h₂⟩ := hV ν hA hP p hp' m hm
  obtain ⟨m₁, i₁, b₁⟩ := moment_of_norm hp' (hC p hp').le (Real.sqrt_nonneg _) h₁ h₂
  have hl := hA.2.2.1 y
  have hd : IdentDistrib (fun f : Profile ℝ => repin (Graphical.shift y f)) id ν ν :=
    ⟨hl.aemeasurable, aemeasurable_id, by rw [hl.map_eq, Measure.map_id]⟩
  have hd₁ : IdentDistrib (fun f : Profile ℝ => id f (y + m) - id f y) (fun f => f m) ν ν := by
    have := hd.comp (measurable_pi_apply (m : ℤ))
    simp only [comp_def, id_eq, repin, Graphical.shift, zero_add] at this
    simp only [id_eq, add_comm y (m : ℤ)]
    exact this
  have hd₂ := hd₁.comp (show Measurable fun x : ℝ => |x| ^ (p : ℝ) by fun_prop)
  exact ⟨hd₁.aemeasurable_fst, hd₂.integrable_iff.mpr i₁, hd₂.integral_eq.trans_le b₁⟩

/-- A path from the profile X splits between the penalized profile, the flat height and the
larger tilted score. -/
lemma run_split {n : Counts} (hn : good n) (s : Time) (X : Profile ℝ) {B ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hX : BddAbove (range fun x : ℤ => X x - ε * |(x : ℝ)| / (2 * B))) :
    run 1 n full 0 X s 0 ≤ FixedSecond.penalized B ε X + (1 - ε) * flat n s 0 +
      ε * crest n s (1 / B) := by
  obtain ⟨x, _, cs, ⟨⟨q, hr⟩, rfl⟩, e⟩ :=
    (run_max (ρ := 1) (b := full) (s := 0) (t := s) (y := 0) hn X).1
  rw [e, reward_one]
  have h₁ := len_le_flat hn hr
  have h₂ : (cs.length : ℝ) + 1 / B / 2 * |(x : ℝ)| ≤ crest n s (1 / B) := by
    have a₁ := (tilt_ge hn hr (1 / B / 2)).trans (le_max_left _ (tilt n s (-(1 / B / 2))))
    have a₂ := (tilt_ge hn hr (-(1 / B / 2))).trans (le_max_right (tilt n s (1 / B / 2)) _)
    rcases abs_cases (x : ℝ) with ⟨h, -⟩ | ⟨h, -⟩
    · rw [h]; exact a₁
    · rw [h, mul_neg, ← neg_mul]; exact a₂
  have h₃ : X x - ε * |(x : ℝ)| / (2 * B) ≤ FixedSecond.penalized B ε X := le_ciSup hX x
  have h₄ := mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hε1)
  have h₅ := mul_le_mul_of_nonneg_left h₂ hε0
  have h₆ : ε * |(x : ℝ)| / (2 * B) = ε * (1 / B / 2 * |(x : ℝ)|) := by
    rw [div_div, one_div, mul_comm B 2, div_eq_mul_inv]; ring
  rw [h₆] at h₃
  linarith

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {g : ℝ → ℝ}

lemma crest_int (hS : Speed.{u} g) (h : Clocks P N) (s : Time) (l : ℝ) :
    Integrable (fun ω => crest (N ω) s l) P :=
  (tilt_mean hS h s (l / 2)).1.sup (tilt_mean hS h s (-(l / 2))).1

/-- The defect of the mean. -/
lemma mean_defect (hS : Speed.{u} g) (h : Clocks P N) {ν : Measure (Profile ℝ)}
    [IsProbabilityMeasure ν] (h0 : ∀ᵐ X ∂ν, X 0 = 0) (hG : AnchorGain.{u} (g 0) ν) (s : Time)
    (hF : Integrable (fun ω => flat (N ω) s 0) P) {B ε a d : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2)
    (hb : ∀ᵐ X ∂ν, BddAbove (range fun x : ℤ => X x - ε * |(x : ℝ)| / (2 * B)))
    (hi : Integrable (FixedSecond.penalized B ε) ν)
    (ha : ∫ X, FixedSecond.penalized B ε X ∂ν ≤ a)
    (hd : ∫ ω, crest (N ω) s (1 / B) ∂P ≤ s * g 0 + d) :
    s * g 0 - ∫ ω, flat (N ω) s 0 ∂P ≤ 2 * (a + ε * d) := by
  obtain ⟨iG, eG⟩ := hG Ω P N h s 0
  have iC := crest_int hS h s (1 / B)
  have iR₁ : Integrable (fun z : Profile ℝ × Ω => FixedSecond.penalized B ε z.1) (ν.prod P) :=
    hi.comp_fst P
  have iR₂ : Integrable (fun ω => (1 - ε) * flat (N ω) s 0 + ε * crest (N ω) s (1 / B)) P :=
    (hF.const_mul _).add (iC.const_mul _)
  have iR₃ := iR₂.comp_snd ν
  have hae : ∀ᵐ z ∂ν.prod P, run 1 (N z.2) full 0 z.1 s 0 - z.1 0 ≤
      FixedSecond.penalized B ε z.1 +
        ((1 - ε) * flat (N z.2) s 0 + ε * crest (N z.2) s (1 / B)) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (h0.and hb),
      Measure.quasiMeasurePreserving_snd.ae (good_ae h)] with z hz hn
    have := run_split hn s z.1 hε0 (by linarith) hz.2
    rw [hz.1]
    linarith
  have hle := integral_mono_ae iG (iR₁.add iR₃) hae
  rw [eG] at hle
  have e : ∫ z : Profile ℝ × Ω, (FixedSecond.penalized B ε z.1 +
      ((1 - ε) * flat (N z.2) s 0 + ε * crest (N z.2) s (1 / B))) ∂ν.prod P =
      ∫ X, FixedSecond.penalized B ε X ∂ν +
        ((1 - ε) * ∫ ω, flat (N ω) s 0 ∂P + ε * ∫ ω, crest (N ω) s (1 / B) ∂P) := by
    have e₁ : ∫ z : Profile ℝ × Ω, FixedSecond.penalized B ε z.1 ∂ν.prod P =
        ∫ X, FixedSecond.penalized B ε X ∂ν := by
      rw [integral_fun_fst (μ := ν) (ν := P) (FixedSecond.penalized B ε)]
      simp
    have e₂ : ∫ z : Profile ℝ × Ω, ((1 - ε) * flat (N z.2) s 0 +
        ε * crest (N z.2) s (1 / B)) ∂ν.prod P =
        ∫ ω, ((1 - ε) * flat (N ω) s 0 + ε * crest (N ω) s (1 / B)) ∂P := by
      rw [integral_fun_snd (μ := ν) (ν := P)
        (fun ω => (1 - ε) * flat (N ω) s 0 + ε * crest (N ω) s (1 / B))]
      simp
    rw [integral_add iR₁ iR₃, e₁, e₂, integral_add (hF.const_mul _) (iC.const_mul _),
      integral_const_mul, integral_const_mul]
  have hle' : (s : ℝ) * g 0 ≤ _ := hle.trans_eq e
  exact (FixedSecond.gap (EΦ := ∫ X, FixedSecond.penalized B ε X ∂ν)
    (EG := ∫ ω, crest (N ω) s (1 / B) ∂P) (by linarith) (flat_mean hS h s) ha hd hε0 hε).2

/-- The mean deviation at one duration, with tails at height K and slope l. -/
lemma mean_deviation (hL : AnchorLaws.{u}) (h : Clocks P N) {v K l C c Co z : ℝ} {s t : Time}
    {m : ℕ} (hv : 0 ≤ v) (hT : Scales.Tails.{u} v t K l C c) (hst : s ≤ t) (hK : 0 < K)
    (hl : 0 < l) (hC : 0 ≤ C) (hc : 0 < c) (hm : 1 ≤ m) (hz : 1 ≤ z)
    (hzm : 4 * (z * K) / l ≤ ((m : ℝ) - 1) / 2)
    (hF : Integrable (fun ω => flat (N ω) s 0) P)
    (ho : Endgame.Moment P (fun ω => Gaussian.oscillation m 0 (flat (N ω) s)) 1 Co
      (Real.sqrt m)) :
    ∫ ω, |flat (N ω) s 0 - ∫ w, flat (N w) s 0 ∂P| ∂P ≤ Co * Real.sqrt m +
      2 * (4 * (5 + Real.sqrt (1536 * (2 * C)) / c ^ 2) * K) *
        Real.sqrt (2 * (2 * C * Real.exp (-(c * z)))) := by
  obtain ⟨iG, hI⟩ := FixedSecond.interval_mass (P := P) (Y := fun ω => flat (N ω) s 0)
    (μ := (s : ℝ) * v) hK (show 0 ≤ 2 * C by positivity) hc
    (fun z hz => point_tail hL h hv hT hst hz hK.le hl 0)
  have hd := deviation_le h s m (flat_same hL h s m) hF iG
  have hs (y : ℤ) : P.real {ω | stray (N ω) s y (((m : ℝ) - 1) / 2)} ≤
      2 * C * Real.exp (-(c * z)) := by
    refine le_trans (measureReal_mono ?_) (stray_tail hL h hv hT hst hz hK.le hl y)
    rintro ω ⟨x, cs, q, hr, e, hd⟩
    exact ⟨x, cs, q, hr, e, hzm.trans_lt hd⟩
  have hdiff : ∫ ω, |flat (N ω) s m - flat (N ω) s 0| ∂P ≤ Co * Real.sqrt m := by
    obtain ⟨_, hoi, hol⟩ := ho
    simp only [Real.rpow_one] at hoi hol
    have hmem : (m : ℤ) ∈ Gaussian.radius m := by
      simp only [Gaussian.radius, Finset.mem_Icc]; omega
    have hle : ∀ ω, |flat (N ω) s m - flat (N ω) s 0| ≤
        |Gaussian.oscillation m 0 (flat (N ω) s)| := by
      intro ω
      refine le_trans ?_ (le_abs_self _)
      unfold Gaussian.oscillation
      simpa only [zero_add] using
        Finset.le_sup' (fun i => |flat (N ω) s (0 + i) - flat (N ω) s 0|) hmem
    exact (integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) hoi
      (Eventually.of_forall hle)).trans hol
  have hsq : Real.sqrt (P.real {ω | stray (N ω) s 0 (((m : ℝ) - 1) / 2)} +
      P.real {ω | stray (N ω) s m (((m : ℝ) - 1) / 2)}) ≤
      Real.sqrt (2 * (2 * C * Real.exp (-(c * z)))) :=
    Real.sqrt_le_sqrt (by linarith [hs 0, hs m])
  have hprod := mul_le_mul (mul_le_mul_of_nonneg_left hI (by norm_num : (0 : ℝ) ≤ 2)) hsq
    (Real.sqrt_nonneg _) (by positivity)
  change (∫ z, factor P (fun ω => flat (N ω) s 0) z) ≤ _ at hI
  change 2 * (∫ z, factor P (fun ω => flat (N ω) s 0) z) * _ ≤ _ at hprod
  linarith

end TetrominoDeposition.Sh.InverseScale
