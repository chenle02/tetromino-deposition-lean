/-
Le Chen. The constants and thresholds of the gap argument, chosen from
the common numbers before the diagram. The proofs are those of Ages/GapSteer*, GapBoxMean,
GapBoxExp, GapCount, GapLongWinner and GapRich*, with the choices made first. Book, Chapter
14, L:power-gap-lower.
-/
module

public import TetrominoDeposition.Mix.GapFamily
public import TetrominoDeposition.Ages.GapCount
public import TetrominoDeposition.Ages.GapRich
import TetrominoDeposition.Ages.StationaryEvolve
import TetrominoDeposition.Ages.TransferLayers
import TetrominoDeposition.Ages.WinnerTail
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Mix.GapNumbers

open Ages Ages.Diagram Ages.Diagram.GapSetup Graphical Cell Confined

universe v

variable {cap ε : ℝ}

lemma steer_shrink (p : GapNumbers cap) (he : 0 < ε) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω} {ν : Measure (Profile ℝ)},
      p.Holds X ν → ∀ s t : ℝ, 1 ≤ s → R*s ≤ t →
      ∀ m : ℝ, m ≤ max (p.K*p.K) p.D →
        m*X.envelope 0 (1/8) s ≤ ε*X.envelope 0 (1/8) t := by
  obtain ⟨R,hR,hR'⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/8)).eventually
      (eventually_ge_atTop (max (p.K*p.K) p.D / ε)))).exists
  refine ⟨R,hR,?_⟩
  intro Ω _ X ν hX s t hs ht m hm
  have hs' := zero_lt_one.trans_le hs
  have hst := (le_mul_of_one_le_left hs'.le hR).trans ht
  have hpow := Real.rpow_le_rpow (zero_le_one.trans hR) ((le_div_iff₀ hs').mpr ht)
    (by norm_num : (0:ℝ) ≤ 1/8)
  have hbound := (le_div_iff₀ (hX.setup.B_pos hs)).mp (hpow.trans (hX.setup.ratios s hs t hst).1)
  have hcoef := hm.trans ((div_le_iff₀' he).mp hR')
  refine (mul_le_mul_of_nonneg_right hcoef (hX.setup.B_pos hs).le).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hbound he.le

lemma shorter_steer (p : GapNumbers cap) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω} {ν : Measure (Profile ℝ)},
      p.Holds X ν → ∀ r : ℝ, 1 ≤ r → ∃ τ ∈ Icc 0 (A*r),
      ∀ x y : ℤ, |(x:ℝ)-y| ≤ X.width 0 (1/8) cap r →
        3/4 ≤ X.law.real (X.success 0 τ 0 (p.K*p.K*X.envelope 0 (1/8) r) x y) := by
  let A := max 1 (p.K*(1+p.K*p.K))
  refine ⟨A,le_max_left _ _,?_⟩
  intro Ω _ X ν hX r hr
  obtain ⟨l,D,_,_,_,_,hD,hw,_,τ,hτ,a,ha,hs⟩ :=
    flat_terminal hX.setup.scores p.ha hX.setup.horizons hr
  refine ⟨τ,⟨hτ.1,?_⟩,?_⟩
  · have hr' := zero_le_one.trans hr
    have hb := ((hX.setup.horizons 0 hX.setup.zero_band).1 r hr).2.1
    have he := hb.trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_self_iff.mpr (Or.inr hr)) p.hK.le)
    have hd := hD.trans (mul_le_mul_of_nonneg_left he p.hK.le)
    refine (hτ.2.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hd) p.hK.le)).trans ?_
    exact le_trans (le_of_eq (by dsimp only [Holds.setup]; ring)) (mul_le_mul_of_nonneg_right
      (le_max_right 1 (p.K*(1+p.K*p.K))) hr')
  intro x y hxy
  have hs' := hs (x-y) (by rw [ha rfl,Int.cast_zero,sub_zero,Int.cast_sub]; exact hxy.trans hw)
  have hlaw := slab_test_law hX.setup.kernel le_rfl hτ.1 0 (x-y) y (fun q => τ*X.speed 0-p.K*D ≤ q)
  rw [sub_add_cancel] at hlaw
  refine (hs'.trans_eq hlaw.symm).trans (measureReal_mono ?_)
  rintro ω ⟨q,hq,hq'⟩
  refine ⟨q,hq,le_trans (sub_le_sub_left ?_ _) hq'⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hD p.hK.le

lemma small_steer (p : GapNumbers cap) {ε : ℝ} (he : 0 < ε) :
    ∃ ρ : ℝ, ρ ∈ Ioc (0:ℝ) 1 ∧ ρ ≤ ε ∧ ∃ T : ℝ, ∀ {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω} {ν : Measure (Profile ℝ)},
      p.Holds X ν → ∀ t : ℝ, T ≤ t → ∃ τ ∈ Icc 0 t,
      (∀ x y : ℤ, |(x:ℝ)-y| ≤ ρ*X.width 0 (1/8) cap t →
        3/4 ≤ X.law.real (X.success 0 τ 0 (ε*X.envelope 0 (1/8) t) x y)) ∧
      (∫ z, |X.current τ 0 z| ∂ν.prod X.law) ≤ ε*X.envelope 0 (1/8) t := by
  obtain ⟨A,hA,hsteer⟩ := shorter_steer.{v} p
  obtain ⟨R,hR,hshrink⟩ := steer_shrink.{v} p he
  let S := R*A
  have hS : 1 ≤ S := one_le_mul_of_one_le_of_one_le hR hA
  have hS' := zero_lt_one.trans_le hS
  let ρ := min 1 (min ε (1/(p.L*S)))
  have hρ : 0 < ρ := lt_min zero_lt_one (lt_min he (div_pos zero_lt_one (mul_pos p.hL hS')))
  refine ⟨ρ,⟨hρ,min_le_left _ _⟩,(min_le_right _ _).trans (min_le_left _ _),S,?_⟩
  intro Ω _ X ν hX t ht
  let r := t/S
  have hr : 1 ≤ r := (one_le_div hS').mpr ht
  have hrt : S*r = t := mul_div_cancel₀ t hS'.ne'
  obtain ⟨τ,hτ,hs⟩ := hsteer hX r hr
  have ha : R*(A*r) = t := (mul_assoc R A r).symm.trans hrt
  have hr' := le_mul_of_one_le_left (zero_le_one.trans hr) hA
  have hmul {s : ℝ} (h : s ≤ A*r) : R*s ≤ t :=
    (mul_le_mul_of_nonneg_left h (zero_le_one.trans hR)).trans_eq ha
  refine ⟨τ,⟨hτ.1,(le_mul_of_one_le_left hτ.1 hR).trans (hmul hτ.2)⟩,?_,?_⟩
  · intro x y hxy
    have hw := hX.setup.steer_width hr hS hrt hρ ((min_le_right _ _).trans (min_le_right _ _))
    have hb := hshrink hX r t hr (hmul hr') _ (le_max_left _ _)
    refine (hs x y (hxy.trans hw)).trans (measureReal_mono ?_)
    rintro ω ⟨q,hq,hq'⟩
    exact ⟨q,hq,(sub_le_sub_left hb _).trans hq'⟩
  · obtain ⟨hshort,hlong⟩ := hX.setup.stat.2 ν hX.setup.limit
    rcases lt_or_ge τ 1 with h|h
    · have hu := hX.setup.B_one (t := 1) le_rfl
      exact ((hshort τ ⟨hτ.1,h⟩).trans (le_mul_of_one_le_right p.hD.le hu)).trans
        (hshrink hX 1 t le_rfl (hmul (hr.trans hr')) _ (le_max_right _ _))
    exact (hlong τ h).2.1.trans (hshrink hX τ t h (hmul hτ.2) _ (le_max_right _ _))

private lemma test_site {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
    {ν : Measure (Profile ℝ)} (G : X.GapSetup ν cap) {τ b : ℝ} (hτ : 0 ≤ τ)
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

lemma small_rise (p : GapNumbers cap) {ε : ℝ} (he : 0 < ε) :
    ∃ ρ ∈ Ioc (0:ℝ) 1, ∃ T : ℝ, ∀ {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω} {ν : Measure (Profile ℝ)},
      p.Holds X ν → ∀ t : ℝ, T ≤ t →
      ∀ (F : Finset ℤ) (hF : F.Nonempty),
      (∀ i ∈ F, |(i:ℝ)| ≤ ρ*X.width 0 (1/8) cap t) →
      (∫ P, max (F.sup' hF P) 0 ∂ν) ≤ ε*X.envelope 0 (1/8) t := by
  have he' : 0 < ε/3 := by positivity
  obtain ⟨ρ,hρ,_,T,hs⟩ := small_steer.{v} p he'
  refine ⟨ρ,hρ,max 1 T,?_⟩
  intro Ω _ X ν hX t ht₀
  have ht : 1 ≤ t := (le_max_left _ _).trans ht₀
  have hs' := hs hX t ((le_max_right _ _).trans ht₀)
  have hν := hX.setup.limit.1
  obtain ⟨τ,hτ,hsteer,hcost⟩ := hs'
  intro F hF hw
  let b := ε/3 * X.envelope 0 (1/8) t
  have hb : 0 ≤ b := (mul_pos he' (hX.setup.B_pos ht)).le
  have hi := ((hX.setup.inv.2 τ hτ.1).2 0).1.abs
  have hj : Integrable (fun P => max (F.sup' hF P) 0) ν :=
    (transfer_sup_integrable (S := fun i (P : Profile ℝ) => P i)
      (fun i => (hX.setup.inv.1 i).1) F hF).pos_part
  have hle : (∫ P, 3/4 * max (F.sup' hF P) 0 ∂ν) ≤
      ∫ P, (∫ ω, |X.current τ 0 (P,ω)| ∂X.law) + b ∂ν := by
    refine integral_mono_ae (hj.const_mul _) (hi.integral_prod_left.add (integrable_const _)) ?_
    filter_upwards [hX.setup.limit.2.1,hi.prod_right_ae] with P hP hi'
    obtain ⟨i,hiF,heq⟩ := Finset.exists_mem_eq_sup' hF P
    simp only [heq]
    exact test_site hX.setup hτ.1 hb (hsteer i 0 (by simpa only [Int.cast_zero,sub_zero] using hw i hiF))
      hP hi'
  rw [integral_const_mul,integral_add hi.integral_prod_left (integrable_const _),
    integral_const,probReal_univ,one_smul,← integral_prod _ hi] at hle
  unfold b at hle hb
  linarith only [hle,hcost,hb]

lemma box_mean (p : GapNumbers cap) {c : ℝ} (hc : 0 < c) :
    ∃ ρ ∈ Ioc (0:ℝ) 1, ∃ T : ℝ, ∀ {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω} {ν : Measure (Profile ℝ)},
      p.Holds X ν → ∀ t : ℝ, T ≤ t →
      X.mean t 0 ≤ t*X.speed 0 - c*X.envelope 0 (1/8) t →
      ∀ (F : Finset ℤ) (hF : F.Nonempty),
      (∀ i ∈ F, ∀ j ∈ F, (i:ℝ)-j ≤ ρ*X.width 0 (1/8) cap t) →
      (∫ ω, F.sup' hF (fun i => X.score 0 t 0 i ω) ∂X.law) ≤
        t*X.speed 0 - c/2*X.envelope 0 (1/8) t := by
  have hq : 0 < c/4 := by positivity
  obtain ⟨r,hr,T,hs⟩ := small_rise.{v} p hq
  let ρ := min r (c/4/p.D)
  have hρ : ρ ≤ r := min_le_left _ _
  have hρD : ρ*p.D ≤ c/4 := (le_div_iff₀ p.hD).mp (min_le_right _ _)
  refine ⟨ρ,⟨lt_min hr.1 (div_pos hq p.hD),hρ.trans hr.2⟩,max 1 T,?_⟩
  intro Ω _ X ν hX t ht₀
  have ht : 1 ≤ t := (le_max_left _ _).trans ht₀
  have hrise := hs hX t ((le_max_right _ _).trans ht₀)
  intro hm F hF hw
  let a := F.min' hF
  let b := F.max' hF
  let n := (b-a).toNat
  have ha : a ∈ F := F.min'_mem hF
  have hb : b ∈ F := F.max'_mem hF
  have hab : a ≤ b := F.min'_le _ hb
  have hn : (n:ℝ) ≤ ρ*X.width 0 (1/8) cap t := by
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
    exact (hw i hi a ha).trans (mul_le_mul_of_nonneg_right hρ (hX.setup.W_pos ht).le))
  have hv : n*(p.D*X.slope 0 (1/8) cap t) ≤ c/4*X.envelope 0 (1/8) t := by
    refine (mul_le_mul_of_nonneg_right hn (mul_nonneg p.hD.le (hX.setup.H_pos ht).le)).trans ?_
    rw [← hX.setup.WH ht]
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hρD
      (mul_nonneg (hX.setup.W_pos ht).le (hX.setup.H_pos ht).le))
  refine (hX.setup.box_compare ht a n hF hE ?_).trans ?_
  · intro i hi
    have hib : i ≤ b := F.le_max' _ hi
    exact ⟨F.min'_le _ hi,by omega,Finset.mem_image_of_mem _ hi⟩
  dsimp only [Holds.setup]
  linarith only [hm,hr',hv]

lemma box_exp (p : GapNumbers cap) {c : ℝ} (hc : 0 < c) :
    ∃ d : ℝ, 0 < d ∧ ∀ {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω} {ν : Measure (Profile ℝ)},
      p.Holds X ν → ∀ {t : ℝ}, 1 ≤ t →
      ∀ (n : ℕ) (F : ℕ → Finset ℤ) (hF : ∀ j : ℕ, (F j).Nonempty),
      (∀ j < n, ∀ i ∈ F j, ∀ l ∈ F j, (i:ℝ)-l ≤ X.width 0 (1/8) cap t) →
      (∀ j < n, (∫ ω, (F j).sup' (hF j) (fun i => X.score 0 t 0 i ω) ∂X.law) ≤
        t*X.speed 0-c*X.envelope 0 (1/8) t) →
      X.law.real {ω | (n:ℝ)*(t*X.speed 0 - c/2*X.envelope 0 (1/8) t) ≤
        ∑ j ∈ Finset.range n, (F j).sup' (hF j)
          (fun i => X.score (((n-1-j:ℕ):ℝ)*t) t 0 i ω)} ≤ Real.exp (-d*n) := by
  obtain ⟨r,d,hr,hd,hstep⟩ := box_exp_moment.{v} p.hk (div_pos hc p.hK) (2*p.K)
  refine ⟨d,hd,?_⟩
  intro Ω _ X ν hX t ht n F hF hw hm
  let B := X.envelope 0 (1/8) t
  let a (j : ℕ) := ((n-1-j:ℕ):ℝ)*t
  let g (x : ℝ) := r*((x-t*X.speed 0)/(p.K*B)+(c/p.K)/2)
  have hg : Measurable g := measurable_const.mul
    (((measurable_id.sub measurable_const).div_const _).add measurable_const)
  let f := fun j ω => g (X.boxMax (a j) t (F j) (hF j) ω)
  have hi (j : ℕ) (hj : j < n) : Integrable (fun ω => Real.exp (f j ω)) X.law ∧
      (∫ ω, Real.exp (f j ω) ∂X.law) ≤ Real.exp (-d) := by
    have hI := hX.setup.box_max_integrable 0 t (F j) (hF j)
    have hM := box_exp_mean (a := t*X.speed 0) (c := c) hI (hX.setup.B_pos ht) p.hK (hm j hj)
    obtain ⟨h₁,h₂⟩ := hstep ((hI.sub (integrable_const _)).div_const _) hM
      (hX.setup.box_max_tail ht (F j) (hF j) (hw j hj))
    have he := (hX.setup.box_max_law (a j) t (F j) (hF j)).comp hg.exp
    exact ⟨he.integrable_iff.mpr h₁,he.integral_eq.trans_le h₂⟩
  refine (measureReal_mono ?_).trans
    (box_exp_sum hi (fun _ hj => hX.setup.box_cut (zero_le_one.trans ht) n F hF hg hj))
  intro ω hω
  exact box_exp_test (a := t*X.speed 0) (c := c) (hX.setup.B_pos ht) p.hK hr
    (fun j => X.boxMax (a j) t (F j) (hF j) ω) hω

lemma low_variation (p : GapNumbers cap) {c : ℝ} (hc : 0 < c) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∃ T : ℝ, ∀ {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω} {ν : Measure (Profile ℝ)},
      p.Holds X ν → ∀ n : ℕ, N ≤ n → ∀ t : ℝ, T ≤ t →
      X.mean t 0 ≤ t*X.speed 0-c*X.envelope 0 (1/8) t →
      X.law.real {ω | ∃ x : ℕ → ℤ, ∃ q : ℕ → ℝ, x 0 = 0 ∧
        (∑ j ∈ Finset.range n, |(x (j+1):ℝ)-x j|) ≤ δ*n*X.width 0 (1/8) cap t ∧
        (n:ℝ)*(t*X.speed 0-c/4*X.envelope 0 (1/8) t) ≤ ∑ j ∈ Finset.range n, q j ∧
        ∀ j < n, X.HasScore (((n-1-j:ℕ):ℝ)*t) t 0 (x (j+1)) (x j) ω (q j)} ≤ 1/4 := by
  obtain ⟨ρ,hρ,T,hmean⟩ := box_mean.{v} p hc
  obtain ⟨d,hd,hbox⟩ := box_exp.{v} p (half_pos hc)
  obtain ⟨δ,hδ,N,hlist⟩ := gap_count_lists hd
  refine ⟨δ*ρ,mul_pos hδ hρ.1,N,max 1 T,?_⟩
  intro Ω _ X ν hX n hn t ht₀
  have ht : 1 ≤ t := (le_max_left _ _).trans ht₀
  have hm := hmean hX t ((le_max_right _ _).trans ht₀)
  intro hloss
  obtain ⟨L,F,hL,hF,hw,hcover⟩ := hlist n hn _ (mul_pos hρ.1 (hX.setup.W_pos ht))
  let a (j : ℕ) := ((n-1-j:ℕ):ℝ)*t
  let E (y : ℕ → ℤ) := {ω | (n:ℝ)*(t*X.speed 0-c/4*X.envelope 0 (1/8) t) ≤
    ∑ j ∈ Finset.range n, (F y j).sup' (hF y j) (fun i => X.score (a j) t 0 i ω)}
  have he (y : ℕ → ℤ) (_ : y ∈ L) : X.law.real (E y) ≤ Real.exp (-d*n) := by
    have hr := mul_le_of_le_one_left (hX.setup.W_pos ht).le hρ.2
    have hp := hbox hX ht n (F y) (hF y)
      (fun j _ i hi l hl => (hw y j i hi l hl).trans hr)
      (fun j _ => hm hloss (F y j) (hF y j) (hw y j))
    rw [show c/2/2 = c/4 by ring] at hp
    exact hp
  refine le_trans ?_ ((measureReal_biUnion_finset_le (μ := X.law) L E).trans
    ((Finset.sum_le_sum he).trans ?_))
  · apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [hX.setup.kernel.1] with ω hω h
    obtain ⟨x,q,hx,hv,hs,hq⟩ := h
    obtain ⟨y,hy,hy'⟩ := hcover x hx (hv.trans_eq (by ring))
    refine mem_iUnion₂.mpr ⟨y,hy,hs.trans (Finset.sum_le_sum ?_)⟩
    intro j hj
    have hj' := Finset.mem_range.mp hj
    exact ((hq j hj').le_score hω.1 hω.2).trans
      (Finset.le_sup' (fun i => X.score (a j) t 0 i ω) (hy' j hj'))
  rw [Finset.sum_const,nsmul_eq_mul]
  exact hL

private lemma quarter {d : ℝ} (hd : 0 < d) (D : ℝ) :
    ∃ z : ℝ, 1 ≤ z ∧ D * Real.exp (-d*z) ≤ 1/4 := by
  let z := max 1 (4*D/d)
  have hz : 4*D ≤ d*z := (div_le_iff₀' hd).mp (le_max_right _ _)
  refine ⟨z,le_max_left _ _,?_⟩
  rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  linarith only [hz,Real.add_one_le_exp (d*z)]

private lemma stretch {b B r z C L : ℝ} (hb : 0 < b) (hr : 0 ≤ r)
    (hz : 0 ≤ z) (h : B/b ≤ L*r) (hc : z*L ≤ C) : z*B ≤ C*r*b := by
  calc
    z*B ≤ z*(L*r*b) := mul_le_mul_of_nonneg_left ((div_le_iff₀ hb).mp h) hz
    _ = z*L*r*b := by ring
    _ ≤ C*r*b := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hr) hb.le

lemma long_winner (p : GapNumbers cap) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω} {ν : Measure (Profile ℝ)},
      p.Holds X ν → ∀ {t : ℝ}, 1 ≤ t → ∀ n : ℕ, 1 ≤ n →
      X.law.real ({ω | (n:ℝ)*t*X.speed 0 - C*(n:ℝ)^(1-p.ζ)*X.envelope 0 (1/8) t ≤
        X.score 0 (n*t) 0 0 ω} ∩ (X.leaves (n*t) (C*n*X.width 0 (1/8) cap t))ᶜ)ᶜ ≤ 1/2 := by
  obtain ⟨z,hz,pz⟩ := quarter p.hk p.K
  obtain ⟨w,hw,pw⟩ := quarter p.hd p.D
  let C := max 1 (max (z*p.K*p.L) (p.D*w*p.L))
  have hC : z*p.K*p.L ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC' : p.D*w*p.L ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C,le_max_left _ _,?_⟩
  intro Ω _ X ν hX t ht n hn
  have h0 : 0 < t := zero_lt_one.trans_le ht
  have hT : t ≤ n*t := le_mul_of_one_le_left h0.le (by exact_mod_cast hn)
  obtain ⟨_,hB,_,hW,_⟩ := hX.setup.ratios t ht (n*t) hT
  rw [mul_div_cancel_right₀ _ h0.ne'] at hB hW
  obtain ⟨l,D,_,_,_,_,hD,_,tail,_⟩ := flat_terminal hX.setup.scores p.ha hX.setup.horizons (ht.trans hT)
  have hb : z*D ≤ C*(n:ℝ)^(1-p.ζ)*X.envelope 0 (1/8) t := by
    refine (mul_le_mul_of_nonneg_left hD (zero_le_one.trans hz)).trans ?_
    rw [← mul_assoc]
    exact stretch (hX.setup.B_pos ht) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (mul_nonneg (zero_le_one.trans hz) p.hK.le) hB hC
  have hr := stretch (hX.setup.W_pos ht) (Nat.cast_nonneg n)
    (mul_nonneg p.hD.le (zero_le_one.trans hw)) hW hC'
  have hs := (winner_shortfall hX.setup.line tail (h0.le.trans hT) hz 0).trans pz
  have hp := (hX.setup.stat.1 (n*t) (ht.trans hT) w hw).trans pw
  refine (measureReal_mono ?_).trans
    ((measureReal_union_le _ _).trans ((add_le_add hs hp).trans_eq (by ring)))
  intro ω hω
  by_cases he : ω ∈ X.leaves (n*t) (C*n*X.width 0 (1/8) cap t)
  · obtain ⟨s,hst,i,q,hi,hq⟩ := he
    exact .inr ⟨s,hst,i,q,hr.trans_lt hi,hq⟩
  · exact .inl (hb.trans_lt (lt_sub_comm.mp (lt_of_not_ge fun h => hω ⟨h,he⟩)))

lemma rich_piece (p : GapNumbers cap) (he : 0 < ε) :
    ∃ A q₀ : ℝ, 1 ≤ A ∧ 0 < q₀ ∧ ∀ {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω} {ν : Measure (Profile ℝ)},
      p.Holds X ν → ∀ t : ℝ, 1 ≤ t →
      let W := A*X.width 0 (1/8) cap t
      let b := t*X.speed 0-ε*X.envelope 0 (1/8) t
      q₀ ≤ X.law.real (X.boxReward 0 t W b true ∪ X.boxReward 0 t W b false) := by
  obtain ⟨C,hC,hwin⟩ := long_winner.{v} p
  obtain ⟨n,hn,hq⟩ := ((eventually_ge_atTop 1).and (fraction_increase p.hζ (C/ε))).exists
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0:ℝ) < n := zero_lt_one.trans_le hn'
  have hc : C*(n:ℝ)^(-p.ζ) ≤ ε := by
    rw [Real.rpow_neg hn₀.le,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    exact (div_le_iff₀' he).mp hq
  refine ⟨C*n,(1/2)/(n:ℝ),one_le_mul_of_one_le_of_one_le hC hn',by positivity,?_⟩
  intro Ω _ X ν hX t ht W b
  let q := t*X.speed 0-C*(n:ℝ)^(-p.ζ)*X.envelope 0 (1/8) t
  have hb : b ≤ q := sub_le_sub_left (mul_le_mul_of_nonneg_right hc (hX.setup.B_pos ht).le) _
  have hu (pos : Bool) : X.boxReward 0 t W q pos ⊆ X.boxReward 0 t W b pos := by
    rintro ω ⟨x,y,hx,hy,hs,cs,k,hr,hconf,hk⟩
    exact ⟨x,y,hx,hy,hs,cs,k,hr,hconf,hb.trans hk⟩
  have hs := hX.setup.long_pieces hC ht n hn (hwin hX ht n hn)
  have ht₀ := zero_le_one.trans ht
  have he' (j : ℕ) := boxReward_union_law hX.setup.kernel
    (mul_nonneg (Nat.cast_nonneg (n-1-j)) ht₀) ht₀ W q
  change (1:ℝ)/2 ≤ ∑ j ∈ Finset.range n, X.law.real
    (X.boxReward (((n-1-j:ℕ):ℝ)*t) t W q true ∪ X.boxReward (((n-1-j:ℕ):ℝ)*t) t W q false) at hs
  simp only [he',Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hs
  exact ((div_le_iff₀' hn₀).mpr hs).trans (measureReal_mono (union_subset_union (hu _) (hu _)))

lemma rich_at (p : GapNumbers cap) (he : 0 < ε) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω} {ν : Measure (Profile ℝ)},
      p.Holds X ν → ∀ t : ℝ, 1 ≤ t → ∀ a : ℝ, 0 ≤ a → ∀ pos : Bool,
      X.law.real {ω | ∃ x y : ℤ, |(x:ℝ)| ≤ A*X.width 0 (1/8) cap t ∧
        |(y:ℝ)| ≤ A*X.width 0 (1/8) cap t ∧ (if pos then y ≤ x else x ≤ y) ∧
        ∃ q, X.HasScore a t 0 x y ω q ∧ t*X.speed 0-ε*X.envelope 0 (1/8) t ≤ q}ᶜ ≤ ε := by
  obtain ⟨A,q₀,hA,hq₀,hpiece⟩ := rich_piece.{v} p he
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one he (show 1-q₀/2 < 1 by linarith)
  have hn' : 1 ≤ 5*(n:ℝ)+1 := le_add_of_nonneg_left (by positivity)
  refine ⟨(5*(n:ℝ)+1)*A,one_le_mul_of_one_le_of_one_le hn' hA,?_⟩
  intro Ω _ X ν hX t ht a ha pos
  have hW := one_le_mul_of_one_le_of_one_le hA (hX.setup.W_one ht)
  have h := gap_confined_at hX.setup.line hX.setup.kernel ha (zero_le_one.trans ht) hW (hpiece hX t ht) n pos
  simpa only [mul_assoc] using h.trans hn.le

end TetrominoDeposition.Mix.GapNumbers
