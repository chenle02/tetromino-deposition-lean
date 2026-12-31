/-
Le Chen. I4b, following SQ1 Q5d(c). Charge for a nonzero fitted slope and the gain bound.
Adapted from this project’s Ages modules, GapFitSign, GapPenaltyFiber, GapBalance,
GapPinIntegral, GapPin, GapUpper, GapPenalty. Adapted from Sh/Decay/NoRow/Penalty.lean for the
upright bar (move reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightSecants.Decay.NoRow.Signs
public import TetrominoDeposition.Sh.UprightSecants.Decay.NoRow.Long
public import TetrominoDeposition.Ages.GapBalanceBudget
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

open Ages.Diagram (gap_balance_budget gap_balance_test)

section

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

variable {ν : Measure (Profile ℝ)} {cap t s b W H D δ ε A B : ℝ}
  {i j n J N : ℕ} {T : ℕ → ℝ}

namespace GapRow

variable (Y : X.GapRow ν cap) (G : X.GapSetup ν cap)

variable {β η : ℝ} {pos : Bool}

def signSet (n : ℕ) (β : ℝ) (pos : Bool) : Set (Profile ℝ) :=
  {P | if pos then β < Y.S n P else Y.S n P < -β}

lemma sign_exists [IsProbabilityMeasure ν] (hs : 2*β ≤ ν.real {P | β < |Y.S n P|}) :
    ∃ pos : Bool, β ≤ ν.real (Y.signSet n β pos) := by
  have hu : {P | β < |Y.S n P|} ⊆ Y.signSet n β true ∪ Y.signSet n β false := by
    intro P h
    change β < |Y.S n P| at h
    rcases lt_abs.mp h with hn|hn
    · exact Or.inl hn
    right
    change Y.S n P < -β
    linarith only [hn]
  have he := hs.trans ((measureReal_mono hu).trans (measureReal_union_le _ _))
  rcases le_or_gt β (ν.real (Y.signSet n β true)) with h|h
  · exact ⟨true,h⟩
  exact ⟨false,by linarith only [he,h]⟩

include G in
lemma sign_le {P : Profile ℝ} {x y : ℤ} (hs : P ∈ Y.signSet n β pos)
    (h : if pos then y ≤ x else x ≤ y) :
    β*Y.H n*|(x:ℝ)-y| ≤ Y.S n P*((x:ℝ)-y)*Y.H n := by
  have hH : 0 < Y.H n := G.H_pos (Y.one n)
  cases pos
  · have hxy : (x:ℝ)-y ≤ 0 := sub_nonpos.mpr (Int.cast_le.mpr h)
    rw [abs_of_nonpos hxy,mul_right_comm β,mul_neg,← neg_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonpos_right
      (show Y.S n P < -β from hs).le hxy) hH.le
  · have hxy : 0 ≤ (x:ℝ)-y := sub_nonneg.mpr (Int.cast_le.mpr h)
    rw [abs_of_nonneg hxy,mul_right_comm β]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (show β < Y.S n P from hs).le hxy) hH.le

def penaltyLevel (n : ℕ) (β ε d : ℝ) := Y.time n*X.speed 0 + ε*Y.B n - β*Y.H n*d

def costly (n : ℕ) (A ε δ : ℝ) : Set (Profile ℝ × Ω) :=
  Y.testBad n A (ε/4) δ ∪ {z | ε/4*Y.B n < Y.gain n z}

end GapRow

end

section

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

variable {ν : Measure (Profile ℝ)} {cap t s b W H D δ ε A B : ℝ}
  {i j n J N : ℕ} {T : ℕ → ℝ}

namespace GapRow

variable (Y : X.GapRow ν cap) (G : X.GapSetup ν cap)

variable {β : ℝ} {pos : Bool}

include G in
lemma penalty_fiber {ω : Ω} (hn : good (X.N ω)) (hd : Cell.exactDepth (X.N ω))
    (hs : β ≤ ν.real (Y.signSet n β pos)) (hdA : δ*A ≤ ε/4)
    (hp : ∀ i : ℤ, |(i:ℝ)| ≤ A*Y.W n →
      ν.real {P | ε/4*Y.B n < |Y.dev n P i|} ≤ β/2)
    (he : ω ∈ Signs.signed X 0 (Y.time n) (A*Y.W n) (Y.penaltyLevel n β ε) pos) :
    β/2 ≤ ν.real {P | (P,ω) ∈ Y.costly n A ε δ} := by
  have hν := G.limit.1
  obtain ⟨x,y,hx,hy,hxy,q,hq,hq'⟩ := he
  have hu : ν.real (Y.signSet n β pos) ≤ ν.real {P | ε/4*Y.B n < |Y.dev n P x|} +
      ν.real {P | (P,ω) ∈ Y.costly n A ε δ} := by
    refine le_trans ?_ (measureReal_union_le _ _)
    apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [G.limit.2] with P hP hs'
    refine or_iff_not_imp_left.mpr fun h => or_iff_not_imp_left.mpr fun hb => ?_
    have ho : Y.out n (P,ω) ∉ Y.high n A (ε/4) := fun ho => hb (Or.inl ho)
    have hc : |Y.S n (Y.out n (P,ω)) - Y.S n P| ≤ δ :=
      le_of_not_gt fun h => hb (Or.inr h)
    have ht := Y.path_test G n hn hd hP hq hy (le_of_not_gt h) ho hc hdA
    have hm := Y.sign_le G hs' hxy
    change ε/4*Y.B n < Y.gain n (P,ω)
    unfold penaltyLevel at hq'
    linarith only [ht,hm,hq']
  linarith only [hs,hu,hp x hx]

include G in
lemma penalty_cost (hb : 0 < β) (hs : β ≤ ν.real (Y.signSet n β pos)) (hdA : δ*A ≤ ε/4)
    (hp : ∀ i : ℤ, |(i:ℝ)| ≤ A*Y.W n →
      ν.real {P | ε/4*Y.B n < |Y.dev n P i|} ≤ β/2) :
    β/2 * X.law.real (Signs.signed X 0 (Y.time n) (A*Y.W n) (Y.penaltyLevel n β ε) pos) ≤
      (ν.prod X.law).real (Y.costly n A ε δ) := by
  have hν := G.limit.1
  refine fiber_right (half_pos hb).le
    (gap_signs_null G.kernel le_rfl (zero_le_one.trans (Y.one n)) _ _ _) ?_
  filter_upwards [G.kernel.1] with ω hω
  exact Y.penalty_fiber G hω.1 hω.2 hs hdA hp

end GapRow

end

section

lemma gap_balance {C ε δ : ℝ} (hC : 0 < C) (he : 0 < ε) (hd : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ {Ω : Type v} [MeasurableSpace Ω] {μ : Measure Ω}
      [IsProbabilityMeasure μ] {J R p F : Ω → ℝ} {B : ℝ}, 0 < B →
      Integrable J μ → Integrable R μ → Integrable p μ →
      (∫ x, J x ∂μ) = 0 → (∫ x, R x ∂μ) = 0 → (∫ x, p x ∂μ) = 0 →
      Integrable (fun x => F x ^ 2) μ → (∫ x, F x ^ 2 ∂μ) ≤ C*B^2 →
      (∀ᵐ x ∂μ, 2*F x ≤ J x + R x - p x) →
      μ.real {x | J x < -(η*B)} ≤ η → μ.real {x | R x < -(η*B)} ≤ η →
      μ.real {x | η*B < |p x|} ≤ η → μ.real {x | ε*B < J x} ≤ δ := by
  obtain ⟨η,L,hη,hL,hk⟩ := gap_balance_budget hC he hd
  refine ⟨η,hη,?_⟩
  intro Ω _ μ _ J R p F B hB hJ hR hp hJ' hR' hp' hf hc hA hj hr hq
  let U := {x | J x < -(η*B)} ∪ {x | R x < -(η*B)} ∪ {x | η*B < |p x|}
  let E := toMeasurable μ U
  have hU : μ.real E ≤ 3*η := by
    rw [measureReal_def,show μ E = μ U from measure_toMeasurable _]
    have h₁ := (measureReal_union_le _ _).trans (add_le_add hj hr)
    exact (measureReal_union_le _ _).trans ((add_le_add h₁ hq).trans_eq (by ring))
  let A := fun x => J x + R x - p x
  have hi : Integrable A μ := (hJ.add hR).sub hp
  have ha : Integrable (fun x => J x + R x) μ := hJ.add hR
  have hz : (∫ x, A x ∂μ) = 0 := by
    unfold A
    rw [integral_sub ha hp,integral_add hJ hR,hJ',hR',hp',add_zero,sub_zero]
  let g := fun x => L*B*A x + 3*η*L*B^2 + F x^2 + E.indicator (fun _ => L*(L+ε)*B^2) x
  obtain ⟨hg,hg'⟩ := gap_balance_test he hL hk (measurableSet_toMeasurable _ _) hU hi hz hf hc
  have h₀ : 0 < ε*L*B^2 := by positivity
  have hpos : ∀ᵐ x ∂μ, 0 ≤ g x ∧ (ε*B < J x → ε*L*B^2 ≤ g x) := by
    filter_upwards [hA] with x hx
    have hl := mul_pos hL hB
    unfold g A
    by_cases h : x ∈ E
    · rw [indicator_of_mem h]
      have hh : ε*L*B^2 ≤ L*B*(J x + R x - p x) + 3*η*L*B^2 + F x^2 + L*(L+ε)*B^2 := by
        linarith only [sq_nonneg (F x+L*B),mul_le_mul_of_nonneg_left hx hl.le,
          show 0 ≤ 3*η*L*B^2 by positivity]
      exact ⟨h₀.le.trans hh,fun _ => hh⟩
    rw [indicator_of_notMem h,add_zero]
    have hu : x ∉ U := fun h' => h (subset_toMeasurable μ U h')
    simp only [U,mem_union,mem_ofPred_eq,not_or,not_lt] at hu
    have hm := (le_abs_self _).trans hu.2
    have hy := mul_le_mul_of_nonneg_left hu.1.2 hl.le
    have hw := mul_le_mul_of_nonneg_left hm hl.le
    exact ⟨by linarith only [mul_le_mul_of_nonneg_left hu.1.1 hl.le,hy,hw,sq_nonneg (F x)],
      fun h' => by linarith only [mul_le_mul_of_nonneg_left h'.le hl.le,hy,hw,sq_nonneg (F x),
        show 0 ≤ η*L*B^2 by positivity]⟩
  have hn : 0 ≤ᵐ[μ] g := hpos.mono fun _ h => h.1
  have ht := le_of_mul_le_mul_left
    ((mul_meas_ge_le_integral_of_nonneg hn hg _).trans hg') h₀
  refine le_trans ?_ ht
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hpos] with x hx using hx.2

end

namespace GapSetup

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
  {ν : Measure (Profile ℝ)} {cap : ℝ} {Z : Ω → ℤ}

lemma pin_integral (G : X.GapSetup ν cap) (hm : Measurable Z)
    (hi : Integrable (fun ω => |(Z ω:ℝ)|) X.law) :
    Integrable (fun z : Profile ℝ × Ω => z.1 (Z z.2)) (ν.prod X.law) ∧
    (∫ z : Profile ℝ × Ω, z.1 (Z z.2) ∂ν.prod X.law) = 0 := by
  have hν := G.limit.1
  have he : Measurable (fun p : Profile ℝ × ℤ => p.1 p.2) :=
    measurable_from_prod_countable_left fun i => measurable_pi_apply i
  have hf : Measurable (fun z : Profile ℝ × Ω => z.1 (Z z.2)) :=
    he.comp (measurable_fst.prodMk (hm.comp measurable_snd))
  have hu : Measurable (fun ω => ∫ P, ‖P (Z ω)‖ ∂ν) :=
    (measurable_of_countable (fun i : ℤ => ∫ P, ‖P i‖ ∂ν)).comp hm
  have hs : Integrable (fun ω => G.D*(X.height 1 +
      |(Z ω:ℝ)| * X.tilt 1)) X.law :=
    ((integrable_const _).add (hi.mul_const _)).const_mul _
  have hj : Integrable (fun z : Profile ℝ × Ω => z.1 (Z z.2)) (ν.prod X.law) := by
    refine (integrable_prod_iff' hf.aestronglyMeasurable).mpr
      ⟨Eventually.of_forall fun ω => (G.inv.1 (Z ω)).1,hs.mono' hu.aestronglyMeasurable ?_⟩
    filter_upwards with ω
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simp only [Real.norm_eq_abs]
    exact ((G.stat.2).2 1 le_rfl).1 (Z ω)
  refine ⟨hj,?_⟩
  rw [integral_prod_symm _ hj]
  have hz (ω : Ω) : (∫ P, P (Z ω) ∂ν) = 0 := (G.inv.1 _).2.1
  simp only [hz,integral_zero]

lemma pin_pair_integral (G : X.GapSetup ν cap) (hm : Measurable Z)
    (hi : Integrable (fun ω => |(Z ω:ℝ)|) X.law) :
    let p : Profile ℝ × Ω → ℝ := fun z => z.1 (Z z.2) + z.1 (-(Z z.2))
    Integrable p (ν.prod X.law) ∧ (∫ z, p z ∂ν.prod X.law) = 0 := by
  obtain ⟨h₁,e₁⟩ := G.pin_integral hm hi
  obtain ⟨h₂,e₂⟩ := G.pin_integral (Z := fun ω => -(Z ω)) hm.neg
    (by simpa only [Int.cast_neg,abs_neg] using hi)
  refine ⟨h₁.add h₂,?_⟩
  rw [integral_add h₁ h₂,e₁,e₂,zero_add]

end GapSetup

namespace GapRow

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
  {ν : Measure (Profile ℝ)} {cap ε δ : ℝ}

private lemma pin_cutoff {d : ℝ} (hd : 0 < d) (D : ℝ) (hδ : 0 < δ) :
    ∃ z : ℝ, 1 ≤ z ∧ D*Real.exp (-d*z) ≤ δ := by
  let z := max 1 (D/δ/d)
  have hz : D/δ ≤ d*z := (div_le_iff₀' hd).mp (le_max_right _ _)
  refine ⟨z,le_max_left _ _,?_⟩
  rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  exact (div_le_iff₀' hδ).mp (hz.trans
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)))

private lemma symmetric_sites (Y : X.GapRow ν cap) [IsProbabilityMeasure ν]
    {n : ℕ} {A η : ℝ}
    (hp : ∀ i : ℤ, |(i:ℝ)| ≤ A*Y.W n →
      ν.real {P | ε/2*Y.B n < |Y.dev n P i|} ≤ η/2)
    (i : ℤ) (hi : |(i:ℝ)| ≤ A*Y.W n) :
    ν.real {P | ε*Y.B n < |P i + P (-i)|} ≤ η := by
  have hm := hp (-i) (by simpa only [Int.cast_neg,abs_neg] using hi)
  refine (measureReal_mono ?_).trans
    ((measureReal_union_le _ _).trans ((add_le_add (hp i hi) hm).trans_eq (by ring)))
  intro P h
  have he : P i + P (-i) = Y.dev n P i + Y.dev n P (-i) := by
    rw [dev,dev,affine,affine,Int.cast_neg]
    ring
  have hs := lt_of_lt_of_le h ((congrArg abs he).le.trans (abs_add_le _ _))
  refine or_iff_not_imp_left.mpr fun hn => ?_
  have h₁ : |Y.dev n P i| ≤ ε/2*Y.B n := le_of_not_gt hn
  change ε/2*Y.B n < |Y.dev n P (-i)|
  linarith only [hs,h₁]

lemma pin (Y : X.GapRow ν cap) (G : X.GapSetup ν cap) (hε : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∃ Z : Ω → ℤ,
      (∀ᵐ ω ∂X.law, X.HasScore 0 (Y.time n) 0 (Z ω) 0 ω (X.score 0 (Y.time n) 0 0 ω)) ∧
      (let p : Profile ℝ × Ω → ℝ := fun z => z.1 (Z z.2) + z.1 (-(Z z.2))
       Integrable p (ν.prod X.law) ∧ (∫ z, p z ∂ν.prod X.law) = 0 ∧
       (ν.prod X.law).real {z | ε*Y.B n < |p z|} ≤ δ) := by
  have hν := G.limit.1
  let η := min 1 (δ/2)
  have hη : 0 < η := lt_min zero_lt_one (half_pos hδ)
  obtain ⟨z,hz,hz'⟩ := pin_cutoff G.hd G.D (half_pos hδ)
  have hA : 1 ≤ max 1 (G.D*z) := le_max_left _ _
  filter_upwards [Y.point_small hA (half_pos hε) (half_pos hη) G] with n hp
  obtain ⟨Z,hm,hw,hi,ht⟩ := G.pin_winner (Y.one n)
  obtain ⟨hj,hj'⟩ := G.pin_pair_integral hm hi
  refine ⟨Z,hw,hj,hj',?_⟩
  let E := {ω | |(Z ω:ℝ)| ≤ G.D*z*Y.W n}
  have hu : X.law.real Eᶜ ≤ δ/2 := by
    refine (measureReal_mono ?_).trans ((ht z hz).trans hz')
    intro ω h
    change G.D*z*Y.W n < |(Z ω:ℝ)|
    exact lt_of_not_ge h
  have hsum : δ/2 + η ≤ δ := by linarith only [show η ≤ δ/2 from min_le_right _ _]
  refine le_trans (fiber_upper (show η ≤ 1 from min_le_left _ _) hη.le hu
    (hj.abs.aemeasurable.nullMeasurableSet_preimage (measurableSet_Ioi (a := ε*Y.B n))) ?_) hsum
  filter_upwards with ω hω
  exact Y.symmetric_sites hp (Z ω) (le_trans hω
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (G.W_pos (Y.one n)).le))

end GapRow

section

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

variable {ν : Measure (Profile ℝ)} {cap t s b W H D δ ε A B : ℝ}
  {i j n J N : ℕ} {T : ℕ → ℝ}

namespace GapRow

variable (Y : X.GapRow ν cap) (G : X.GapSetup ν cap)

include G in
lemma gain_upper (he : 0 < ε) (hd : 0 < δ) :
    ∀ᶠ n in atTop, (ν.prod X.law).real {z | ε*Y.B n < Y.gain n z} ≤ δ := by
  have hν := G.limit.1
  obtain ⟨C,hC,hF⟩ := Y.flat_second G
  obtain ⟨η,hη,hb⟩ := gap_balance.{v} (pow_pos hC 2) he hd
  filter_upwards [Y.pin G hη hη,Y.gain_lower G hη hη] with n hp hl
  obtain ⟨Z,hw,hi,hm,hs⟩ := hp
  obtain ⟨R,hR,hR',hr,ht⟩ := Y.mirror G n
  obtain ⟨hJ,hJ'⟩ := (G.inv.2 _ (zero_le_one.trans (Y.one n))).2 0
  let p (z : Profile ℝ × Ω) := z.1 (Z z.2) + z.1 (-(Z z.2))
  have ha : ∀ᵐ z ∂ν.prod X.law, 2*Y.flat n z.2 ≤ Y.gain n z + R z - p z := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae G.limit.2,
      Measure.quasiMeasurePreserving_snd.ae G.kernel.1,
      Measure.quasiMeasurePreserving_snd.ae hw,
      Measure.quasiMeasurePreserving_snd.ae ht] with z hz hg hq hu
    have h₁ := (evolve_output G.line hg.1 hg.2 (Y.time n) z.1 0).1 _ _ hq
    have h₂ := hu z.1 hz _ _ hq
    simp only [flat,gain,current,p,hz]
    linarith only [h₁,h₂]
  refine hb (J:=Y.gain n) (p:=p) (F:=fun z => Y.flat n z.2) (G.B_pos (Y.one n))
    hJ hR hi hJ' hR' hm ((hF n).1.comp_snd ν) ?_ ha hl ((hr _).trans_le hl) hs
  rw [integral_fun_snd (fun ω => Y.flat n ω ^ 2),probReal_univ,one_smul,← mul_pow]
  exact (hF n).2

end GapRow

end

section

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

variable {ν : Measure (Profile ℝ)} {cap t s b W H D δ ε A B : ℝ}
  {i j n J N : ℕ} {T : ℕ → ℝ}

namespace GapRow

variable (Y : X.GapRow ν cap) (G : X.GapSetup ν cap)

include G in
lemma penalty {β : ℝ} (hb : 0 < β)
    (hs : ∀ᶠ n in atTop, 2*β ≤ ν.real {P | β < |Y.S n P|}) : Y.Penalty β := by
  have hν := G.limit.1
  intro A hA ε he δ hd
  have ha := zero_lt_one.trans_le hA
  let η := δ*β/12
  let r := min (ε/4/A) η
  have hη : 0 < η := by unfold η; positivity
  have hr : 0 < r := by unfold r; positivity
  have hrA : r*A ≤ ε/4 := (le_div_iff₀ ha).mp (min_le_left _ _)
  have he' : 0 < ε/4 := by positivity
  filter_upwards [hs,Y.test_prob G hA he' hr hη (min_le_right _ _),
    Y.gain_upper G he' hη,Y.point_small hA he' (half_pos hb) G] with n hs' ht hu hp
  obtain ⟨pos,hpos⟩ := Y.sign_exists hs'
  have hc : (ν.prod X.law).real (Y.costly n A ε r) ≤ 2*η+η :=
    (measureReal_union_le _ _).trans (add_le_add ht hu)
  have h := (Y.penalty_cost G hb hpos hrA hp).trans hc
  intro a ha'
  refine (gap_signs_bound G.kernel ha' (zero_le_one.trans (Y.one n)) (A*Y.W n)
    (Y.penaltyLevel n β ε) pos).trans ?_
  apply le_of_mul_le_mul_left _ hb
  change β * (2 * X.law.real (Signs.signed X 0 (Y.time n) (A*Y.W n)
    (Y.penaltyLevel n β ε) pos)) ≤ β * δ
  unfold η at h
  linarith only [h]

end GapRow

end

end Diagram

end TetrominoDeposition.Sh.UprightSecants.Decay.NoRowProof
