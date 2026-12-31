/-
Le Chen. I4b, following SQ1 Q5d(c). Expected maximum on a short interval. Adapted from
this project’s Ages modules, SteerPass, GapBoxMeanVariation, GapBoxMeanProfile, GapSteer,
GapBoxMean. Adapted from Sh/Decay/NoRow/Interval.lean for the upright bar (move reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightSecants.Decay.NoRow.Flat
public import TetrominoDeposition.Sh.UprightSecants.Decay.NoRow.Tests
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.UprightSecants.Decay.NoRowProof

open Graphical Cell
open Ages (repin)
open Speed (grad)

universe v

namespace Diagram

open Ages.Diagram (transfer_sup_integrable)

section
variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω} {a p : ℝ}

lemma success_reads (h : LineInput.{v}) (hk : X.KernelInput) (ha : 0 ≤ a) (hp : 0 ≤ p)
    (u B : ℝ) (x y : ℤ) : X.Reads (X.past (a+p)) (X.success a p u B x y) :=
  (X.past_sees h ha hp le_rfl).test hk ha hp u x y _

end

section

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
  {ν : Measure (Profile ℝ)} {cap t : ℝ}

def boxVariation (X : Diagram Ω) (t : ℝ) (a : ℤ) (n : ℕ) (z : Profile ℝ × Ω) : ℝ :=
  ∑ k ∈ Finset.range n,
    |X.profileDelta t (a+k+1) z - X.profileDelta t (a+k) z|

lemma le_boxVariation (X : Diagram Ω) (t : ℝ) {a i : ℤ} {n : ℕ}
    (ha : a ≤ i) (hi : i ≤ a+n) (z : Profile ℝ × Ω) :
    X.profileDelta t a z - X.profileDelta t i z ≤ X.boxVariation t a n z := by
  let m := (i-a).toNat
  have hm : a+m = i := by omega
  have hmn : m ≤ n := by omega
  have he := Finset.sum_range_sub' (fun k => X.profileDelta t (a+k) z) m
  simp only [Nat.cast_add,Nat.cast_one,← add_assoc,Nat.cast_zero,add_zero,hm] at he
  rw [← he]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono hmn) (fun _ _ _ => abs_nonneg _))
  exact Finset.sum_le_sum fun k _ => (le_abs_self _).trans_eq (abs_sub_comm _ _)

lemma GapSetup.box_variation_cost (G : X.GapSetup ν cap) (ht : 1 ≤ t) (a : ℤ) (n : ℕ) :
    Integrable (X.boxVariation t a n) (ν.prod X.law) ∧
    (∫ z, X.boxVariation t a n z ∂ν.prod X.law) ≤ n*(G.D*X.tilt t) := by
  have hi := profileDelta_integrable G.line G.limit G.inv (zero_le_one.trans ht)
  let f (k : ℕ) (z : Profile ℝ × Ω) :=
    |X.profileDelta t (a+k+1) z - X.profileDelta t (a+k) z|
  have hj (k : ℕ) (_ : k ∈ Finset.range n) : Integrable (f k) (ν.prod X.law) :=
    ((hi _).sub (hi _)).abs
  have hb (k : ℕ) (_ : k ∈ Finset.range n) :
      (∫ z, f k z ∂ν.prod X.law) ≤ G.D*X.tilt t := by
    simp_rw [f,profileDelta_step]
    exact ((stationary_gradient_law G.line G.inv t (a+k)).comp
      continuous_abs.measurable).integral_eq.trans_le (G.gradient_bound ht)
  refine ⟨integrable_finsetSum _ hj,(integral_finsetSum _ hj).trans_le
    ((Finset.sum_le_sum hb).trans_eq ?_)⟩
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]

end

section

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
  {ν : Measure (Profile ℝ)} {cap t : ℝ}

private lemma box_site (X : Diagram Ω) (t : ℝ) {a i : ℤ} {n : ℕ}
    (ha : a ≤ i) (hi : i ≤ a+n) (z : Profile ℝ × Ω) :
    X.score 0 t 0 i z.2 ≤ X.score 0 t 0 a z.2 +
      repin (shift a (repin (X.evolve t z.1 z.2))) (i-a) + X.boxVariation t a n z := by
  have h := X.le_boxVariation t ha hi z
  simp only [repin,shift,sub_add_cancel,zero_add]
  unfold profileDelta repin at h
  linarith only [h]

lemma GapSetup.box_compare (G : X.GapSetup ν cap) (ht : 1 ≤ t) (a : ℤ) (n : ℕ)
    {F E : Finset ℤ} (hF : F.Nonempty) (hE : E.Nonempty)
    (hw : ∀ i ∈ F, a ≤ i ∧ i ≤ a+n ∧ i-a ∈ E) :
    (∫ ω, F.sup' hF (fun i => X.score 0 t 0 i ω) ∂X.law) ≤
      X.mean t 0 + (∫ P, max (E.sup' hE P) 0 ∂ν) + n*(G.D*X.tilt t) := by
  have hν := G.limit.1
  let S (ω : Ω) := F.sup' hF (fun i => X.score 0 t 0 i ω)
  let Y (z : Profile ℝ × Ω) := repin (shift a (repin (X.evolve t z.1 z.2)))
  let R (P : Profile ℝ) := max (E.sup' hE P) 0
  have hy : HasLaw Y ν (ν.prod X.law) :=
    (G.inv.1 a).2.2.comp (G.inv.2 t (zero_le_one.trans ht)).1
  have hr : Integrable R ν := (transfer_sup_integrable (S := fun i (P : Profile ℝ) => P i)
    (fun i => (G.inv.1 i).1) E hE).pos_part
  have hs : Integrable S X.law := transfer_sup_integrable (X.score_integrable G.line 0 t 0) F hF
  have ha := (X.score_integrable G.line 0 t 0 a).comp_snd ν
  have hr' := hy.integrable_comp hr
  have hsum : Integrable (fun z => X.score 0 t 0 a z.2 + (R ∘ Y) z) (ν.prod X.law) :=
    ha.add hr'
  obtain ⟨hv,hv'⟩ := G.box_variation_cost ht a n
  have hle : (∫ z, S z.2 ∂ν.prod X.law) ≤
      ∫ z, X.score 0 t 0 a z.2 + (R ∘ Y) z + X.boxVariation t a n z ∂ν.prod X.law := by
    refine integral_mono (hs.comp_snd ν) (hsum.add hv) fun z => ?_
    apply Finset.sup'_le
    intro i hi
    obtain ⟨h₁,h₂,h₃⟩ := hw i hi
    exact (box_site X t h₁ h₂ z).trans (add_le_add (add_le_add le_rfl
      ((Finset.le_sup' (Y z) h₃).trans (le_max_left _ _))) le_rfl)
  rw [integral_fun_snd S,integral_add hsum hv,integral_add ha hr',
    integral_fun_snd (X.score 0 t 0 a),probReal_univ,one_smul,one_smul,
    (X.score_law G.line 0 t 0 a).integral_eq,hy.integral_comp hr.aestronglyMeasurable] at hle
  exact hle.trans (add_le_add le_rfl hv')

end

namespace GapSetup

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
  {ν : Measure (Profile ℝ)} {cap : ℝ}

/-- With the profile fixed, the maximizing site may be tested against fresh clocks. -/
private lemma test_site (G : X.GapSetup ν cap) {τ b : ℝ} (hτ : 0 ≤ τ)
    (hb : 0 ≤ b) {i : ℤ} (hs : 3/4 ≤ X.law.real (X.success 0 τ 0 b i 0))
    {P : Profile ℝ} (hp : P 0 = 0) (hi : Integrable (fun ω => |X.current τ 0 (P,ω)|) X.law) :
    3/4 * max (P i) 0 ≤ (∫ ω, |X.current τ 0 (P,ω)| ∂X.law) + b := by
  have hm := (success_reads G.line G.kernel le_rfl hτ 0 b i 0).nullSet (X.clock_cut G.line _).1
  have hj : Integrable (fun ω => |X.current τ 0 (P,ω)| + b) X.law :=
    hi.add (integrable_const b)
  have hle : (∫ _ in X.success 0 τ 0 b i 0, max (P i) 0 ∂X.law) ≤
      ∫ ω, |X.current τ 0 (P,ω)| + b ∂X.law := by
    refine (integral_mono_ae (integrable_const _) hj.integrableOn ?_).trans
      (setIntegral_le_integral hj (Eventually.of_forall fun _ => add_nonneg (abs_nonneg _) hb))
    filter_upwards [ae_restrict_mem₀ hm,ae_restrict_of_ae G.kernel.1] with ω he hω
    obtain ⟨q,hq,hq'⟩ := he
    have hw := (evolve_output G.line hω.1 hω.2 τ P 0).1 i q hq
    refine max_le ?_ (add_nonneg (abs_nonneg _) hb)
    exact le_trans (b := X.current τ 0 (P,ω) + b)
      (by simp only [current]; linarith only [hp,hw,hq']) (add_le_add (le_abs_self _) le_rfl)
  rw [setIntegral_const,smul_eq_mul,integral_add hi (integrable_const _),integral_const,
    probReal_univ,one_smul] at hle
  exact (mul_le_mul_of_nonneg_right hs (le_max_right _ _)).trans hle

lemma small_rise (G : X.GapSetup ν cap) {ε : ℝ} (he : 0 < ε) :
    ∃ ρ ∈ Ioc (0:ℝ) 1, ∀ᶠ t : ℝ in atTop, ∀ (F : Finset ℤ) (hF : F.Nonempty),
      (∀ i ∈ F, |(i:ℝ)| ≤ ρ*X.width t) →
      (∫ P, max (F.sup' hF P) 0 ∂ν) ≤ ε*X.height t := by
  have hν := G.limit.1
  have he' : 0 < ε/3 := by positivity
  obtain ⟨ρ,hρ,_,hs⟩ := G.small_steer he'
  refine ⟨ρ,hρ,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),hs] with t ht hs'
  obtain ⟨τ,hτ,hsteer,hcost⟩ := hs'
  intro F hF hw
  let b := ε/3 * X.height t
  have hb : 0 ≤ b := (mul_pos he' (G.B_pos ht)).le
  have hi := ((G.inv.2 τ hτ.1).2 0).1.abs
  have hj : Integrable (fun P => max (F.sup' hF P) 0) ν :=
    (transfer_sup_integrable (S := fun i (P : Profile ℝ) => P i)
      (fun i => (G.inv.1 i).1) F hF).pos_part
  have hle : (∫ P, 3/4 * max (F.sup' hF P) 0 ∂ν) ≤
      ∫ P, (∫ ω, |X.current τ 0 (P,ω)| ∂X.law) + b ∂ν := by
    refine integral_mono_ae (hj.const_mul _) (hi.integral_prod_left.add (integrable_const _)) ?_
    filter_upwards [G.limit.2,hi.prod_right_ae] with P hP hi'
    obtain ⟨i,hiF,heq⟩ := Finset.exists_mem_eq_sup' hF P
    simp only [heq]
    exact test_site G hτ.1 hb (hsteer i 0 (by simpa only [Int.cast_zero,sub_zero] using hw i hiF))
      hP hi'
  rw [integral_const_mul,integral_add hi.integral_prod_left (integrable_const _),
    integral_const,probReal_univ,one_smul,← integral_prod _ hi] at hle
  unfold b at hle hb
  linarith only [hle,hcost,hb]

end GapSetup

namespace GapSetup

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
  {ν : Measure (Profile ℝ)} {cap : ℝ}

lemma box_mean (G : X.GapSetup ν cap) {c : ℝ} (hc : 0 < c) :
    ∃ ρ ∈ Ioc (0:ℝ) 1, ∀ᶠ t : ℝ in atTop,
      X.mean t 0 ≤ t*X.speed 0 - c*X.height t →
      ∀ (F : Finset ℤ) (hF : F.Nonempty),
      (∀ i ∈ F, ∀ j ∈ F, (i:ℝ)-j ≤ ρ*X.width t) →
      (∫ ω, F.sup' hF (fun i => X.score 0 t 0 i ω) ∂X.law) ≤
        t*X.speed 0 - c/2*X.height t := by
  have hq : 0 < c/4 := by positivity
  obtain ⟨r,hr,hs⟩ := G.small_rise hq
  let ρ := min r (c/4/G.D)
  have hρ : ρ ≤ r := min_le_left _ _
  have hρD : ρ*G.D ≤ c/4 := (le_div_iff₀ G.hD).mp (min_le_right _ _)
  refine ⟨ρ,⟨lt_min hr.1 (div_pos hq G.hD),hρ.trans hr.2⟩,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),hs] with t ht hrise
  intro hm F hF hw
  let a := F.min' hF
  let b := F.max' hF
  let n := (b-a).toNat
  have ha : a ∈ F := F.min'_mem hF
  have hb : b ∈ F := F.max'_mem hF
  have hab : a ≤ b := F.min'_le _ hb
  have hn : (n:ℝ) ≤ ρ*X.width t := by
    rw [← Int.cast_natCast,show (n:ℤ) = b-a from Int.toNat_of_nonneg (sub_nonneg.mpr hab),
      Int.cast_sub]
    exact hw b hb a ha
  let E := F.image (fun i => i-a)
  have hE : E.Nonempty := hF.image _
  have hr' := hrise E hE (by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    have hai : a ≤ i := F.min'_le _ hi
    rw [Int.cast_sub,abs_of_nonneg (sub_nonneg.mpr (Int.cast_le.mpr hai))]
    exact (hw i hi a ha).trans (mul_le_mul_of_nonneg_right hρ (G.W_pos ht).le))
  have hv : n*(G.D*X.tilt t) ≤ c/4*X.height t := by
    refine (mul_le_mul_of_nonneg_right hn (mul_nonneg G.hD.le (G.H_pos ht).le)).trans ?_
    rw [← G.WH ht]
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hρD
      (mul_nonneg (G.W_pos ht).le (G.H_pos ht).le))
  refine (G.box_compare ht a n hF hE ?_).trans ?_
  · intro i hi
    have hib : i ≤ b := F.le_max' _ hi
    exact ⟨F.min'_le _ hi,by omega,Finset.mem_image_of_mem _ hi⟩
  linarith only [hm,hr',hv]

end GapSetup

end Diagram

end TetrominoDeposition.Sh.UprightSecants.Decay.NoRowProof
