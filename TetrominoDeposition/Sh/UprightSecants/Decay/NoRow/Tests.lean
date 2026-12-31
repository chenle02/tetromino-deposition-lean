/-
Le Chen. I4b, following SQ1 Q5d(c). Propagation and testing on product spaces. Adapted
from this project’s Ages modules, GapSteerHigh, GapFiber, GapHighCost, GapSlopeTimeTest,
GapSlopeTime, GapUniform, GapTest, GapProduct, GapLowerFiber. Adapted from
Sh/Decay/NoRow/Tests.lean for the upright bar (move reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightSecants.Decay.NoRow.Net
public import TetrominoDeposition.Sh.UprightSecants.Decay.NoRow.Steer
public import TetrominoDeposition.Sh.UprightSecants.Decay.NoRow.Evolution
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

section

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

variable {ν : Measure (Profile ℝ)} {cap t s b W H D δ ε A B : ℝ}
  {i j n J N : ℕ} {T : ℕ → ℝ}

namespace GapRow

variable (Y : X.GapRow ν cap) (G : X.GapSetup ν cap)

include G in
lemma affine_bound {x y : ℝ} (n : ℕ) (hx : |x| ≤ A) (hy : |y| ≤ δ*Y.W n) :
    x*y*Y.H n ≤ A*δ*Y.B n := by
  have hA := (abs_nonneg _).trans hx
  have hH := G.H_pos (Y.one n)
  refine (le_abs_self _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos hH,← Y.WH G n,← mul_assoc (A*δ),mul_assoc A δ]
  exact mul_le_mul_of_nonneg_right (mul_le_mul hx hy (abs_nonneg _) hA) hH.le

include G in
lemma steer_high {i j : ℤ} {ω : Ω} {P : Profile ℝ} {η M r : ℝ} (n : ℕ)
    (hω : good (X.N ω)) (hd : Cell.exactDepth (X.N ω)) (hP : P 0 = 0)
    (hi : ε*Y.B n < Y.dev n P i) (hij : |(i:ℝ)-j| ≤ δ*Y.W n)
    (hj : |(j:ℝ)| ≤ (A+1)*Y.W n)
    (hs : ω ∈ X.success 0 t 0 (δ*Y.B n) i j)
    (hM : |Y.S n P| ≤ M) (he : |Y.S n (after X t (P,ω))-Y.S n P| ≤ η)
    (hu : |Y.dev n (after X t (P,ω)) j| ≤ r*Y.B n)
    (hc : |X.current t 0 (P,ω)| ≤ r*Y.B n)
    (hε : 2*r+(1+M)*δ+η*(A+1) ≤ ε) : False := by
  obtain ⟨q,hq,hq'⟩ := hs
  have h₁ := Y.affine_bound G n hM ((abs_sub_comm (j:ℝ) i).le.trans hij)
  have h₂ := Y.affine_bound G n he hj
  have hw := (evolve_output G.line hω hd t P j).1 i q hq
  replace hu := (abs_le.mp hu).2
  replace hc := (abs_le.mp hc).2
  have hscale := mul_le_mul_of_nonneg_right hε (G.B_pos (Y.one n)).le
  simp only [dev,affine,after,repin,current,hP] at hi hu hc h₂
  linarith only [hi,h₁,h₂,hw,hu,hc,hq',hscale]

end GapRow

end

section

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

lemma fiber_lower {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    {μ : Measure S} {ν : Measure T} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {E : Set S} {F : Set (S × T)} {c : ℝ} (hc : 0 ≤ c) (he : NullMeasurableSet E μ)
    (h : ∀ᵐ x ∂μ, x ∈ E → c ≤ ν.real {y | (x,y) ∈ F}) :
    c*μ.real E ≤ (μ.prod ν).real F := by
  let U := toMeasurable (μ.prod ν) F
  have hm : MeasurableSet U := measurableSet_toMeasurable _ _
  have hs : F ⊆ U := subset_toMeasurable _ _
  have hg : ENNReal.ofReal c*μ E ≤ μ.prod ν F := by
    rw [← measure_toMeasurable F,Measure.prod_apply hm,
      ← setLIntegral_const,← lintegral_indicator₀ he]
    refine lintegral_mono_ae ?_
    filter_upwards [h] with x hx
    by_cases hh : x ∈ E
    · rw [Set.indicator_of_mem hh]
      exact (ENNReal.ofReal_le_of_le_toReal (hx hh)).trans
        (measure_mono fun y hy => hs hy)
    rw [Set.indicator_of_notMem hh]
    exact bot_le
  have ht := ENNReal.toReal_mono (measure_ne_top _ _) hg
  rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal hc] at ht

end

section

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

variable {ν : Measure (Profile ℝ)} {cap t s b W H D δ ε A B : ℝ}
  {i j n J N : ℕ} {T : ℕ → ℝ}

namespace GapRow

variable (Y : X.GapRow ν cap) (G : X.GapSetup ν cap)

include G in
lemma high_cost {ρ η M r : ℝ} (n : ℕ) (F : Finset ℤ)
    (hF : ∀ i : ℤ, |(i:ℝ)| ≤ A*Y.W n → ∃ j ∈ F, |(j:ℝ)| ≤ (A+1)*Y.W n ∧
      |(i:ℝ)-j| ≤ ρ*Y.W n)
    (hr : ρ ≤ δ)
    (hε : 2*r+(1+M)*δ+η*(A+1) ≤ ε)
    (hs : ∀ x y : ℤ, |(x:ℝ)-y| ≤ ρ*Y.W n →
      3/4 ≤ X.law.real (X.success 0 t 0 (δ*Y.B n) x y)) :
    3/4*ν.real (Y.high n A ε) ≤
      ν.real {P | M < |Y.S n P|} + ((ν.prod X.law).real
        {z | r*Y.B n < |X.current t 0 z|} + ((ν.prod X.law).real
          {z | η < |Y.S n (after X t z)-Y.S n z.1|} + (ν.prod X.law).real
            {z | ∃ j ∈ F, |(j:ℝ)| ≤ (A+1)*Y.W n ∧ r*Y.B n < |Y.dev n (after X t z) j|})) := by
  have hν := G.limit.1
  have hm : MeasurableSet {P | M < |Y.S n P|} :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp (Y.S_measurable n))
  have hp : (ν.prod X.law).real {z | M < |Y.S n z.1|} = ν.real {P | M < |Y.S n P|} := by
    exact congrArg ENNReal.toReal ((measurePreserving_fst (μ := ν) (ν := X.law)).measure_preimage
      hm.nullMeasurableSet)
  rw [← hp]
  refine le_trans ?_ ((measureReal_union_le _ _).trans (add_le_add le_rfl
    ((measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_union_le _ _)))))
  refine fiber_lower (by norm_num) (Y.high_measurable n A ε).nullMeasurableSet ?_
  filter_upwards [G.limit.2] with P hP h
  obtain ⟨i,hi,hi'⟩ := h
  obtain ⟨j,hj,hj',hij⟩ := hF i hi
  refine (hs i j hij).trans ?_
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [G.kernel.1] with ω hω hs'
  by_contra hbad
  obtain ⟨h₁,h₂⟩ := not_or.mp hbad
  obtain ⟨h₃,h₄⟩ := not_or.mp h₂
  obtain ⟨h₅,h₆⟩ := not_or.mp h₄
  exact Y.steer_high G n hω.1 hω.2 hP hi' (hij.trans (mul_le_mul_of_nonneg_right hr
    (G.W_pos (Y.one n)).le)) hj' hs' (not_lt.mp h₁) (not_lt.mp h₅)
    (le_of_not_gt fun hx => h₆ ⟨j,hj,hj',hx⟩) (not_lt.mp h₃) hε

end GapRow

end

namespace GapRow

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω} {ν : Measure (Profile ℝ)}
  {cap ε t M u : ℝ} {n k : ℕ} {i : ℤ} {z : Profile ℝ × Ω} (Y : X.GapRow ν cap)

lemma time_scale (he : 0 < ε) (M u : ℝ) :
    ∃ k : ℕ, 1 ≤ (k:ℝ) ∧ 2*M+2*u ≤ ε*((k:ℝ)/2) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (max 1 (2*(2*M+2*u)/ε))
  have hh := (div_le_iff₀' he).mp ((le_max_right _ _).trans hk.le)
  exact ⟨k,(le_max_left _ _).trans hk.le,by linarith only [hh]⟩

lemma time_test (hB : 0 < Y.B n) (he : 0 < ε) (hk : 1 ≤ (k:ℝ))
    (hs : 2*M+2*u ≤ ε*((k:ℝ)/2)) (hi : (k:ℝ)/2 * Y.B n ≤ (i:ℝ)*Y.H n)
    (hz : z.1 0 = 0)
    (hc : |X.current t i z| ≤ M*Y.B n) (hc' : |X.current t 0 z| ≤ M*Y.B n)
    (hp : |Y.dev n (repin (X.evolve t z.1 z.2)) i| ≤ u*Y.B n)
    (hq : |Y.dev n z.1 i| ≤ u*Y.B n) :
    |Y.S n (repin (X.evolve t z.1 z.2)) - Y.S n z.1| ≤ ε := by
  let P := repin (X.evolve t z.1 z.2)
  have ha : 0 < (i:ℝ)*Y.H n :=
    (mul_pos (half_pos (zero_lt_one.trans_le hk)) hB).trans_le hi
  have hid : (Y.S n P - Y.S n z.1)*((i:ℝ)*Y.H n) =
      (X.current t i z - X.current t 0 z) - (Y.dev n P i - Y.dev n z.1 i) := by
    unfold dev affine current
    rw [hz]
    change _ = _ - (X.evolve t z.1 z.2 i - X.evolve t z.1 z.2 0 -
      Y.S n P * i * Y.H n - _)
    ring
  have hh : |(Y.S n P - Y.S n z.1)*((i:ℝ)*Y.H n)| ≤ ε*((i:ℝ)*Y.H n) := by
    rw [hid]
    refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add hc hc'))
      ((abs_sub _ _).trans (add_le_add hp hq))).trans ?_)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hi he.le)
    linarith only [mul_le_mul_of_nonneg_right hs hB.le]
  rw [abs_mul,abs_of_pos ha] at hh
  exact le_of_mul_le_mul_right hh ha

end GapRow

namespace GapRow

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω} {ν : Measure (Profile ℝ)}
  {cap : ℝ}

lemma slope_time (Y : X.GapRow ν cap) (G : X.GapSetup ν cap) {A ε : ℝ}
    (hA : 1 ≤ A) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc (0:ℝ) (A*Y.time n),
      (ν.prod X.law).real
        {z | ε < |Y.S n (repin (X.evolve t z.1 z.2)) - Y.S n z.1|} ≤ ε := by
  let _ := G.limit.1
  let u := ε/4
  have hu : 0 < u := by unfold u; positivity
  let M := G.D*(1+G.L*A)/u
  obtain ⟨k,hk,hs⟩ := time_scale he M u
  filter_upwards [Y.point_law hk hu] with n hp
  intro t ht
  obtain ⟨i,hi,hi'⟩ := Y.time_site G hk n
  have hc := G.current_prob (Y.one n) hA ht i hu
  have hc' := G.current_prob (Y.one n) hA ht 0 hu
  have hd := hp i hi _ (G.inv.2 t ht.1).1
  have hd' := hp i hi Prod.fst measurePreserving_fst.hasLaw
  have h₁ := (measureReal_union_le _ _).trans (add_le_add hc hc')
  have h₂ := (measureReal_union_le _ _).trans (add_le_add hd hd')
  refine le_trans ?_ ((measureReal_union_le _ _).trans ((add_le_add h₁ h₂).trans_eq
    (show u+u+(u+u) = ε by unfold u; ring)))
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  have hz : ∀ᵐ z ∂ν.prod X.law, z.1 0 = 0 :=
    Measure.quasiMeasurePreserving_fst.ae G.limit.2
  filter_upwards [hz] with z hz' h
  by_contra hbad
  simp only [mem_union,mem_ofPred_eq,not_or,not_le,not_lt] at hbad
  exact not_lt_of_ge (Y.time_test (G.B_pos (Y.one n)) he hk hs hi' hz'
    hbad.1.1.le hbad.1.2.le hbad.2.1 hbad.2.2) h

end GapRow

section

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

variable {ν : Measure (Profile ℝ)} {cap t s b W H D δ ε A B : ℝ}
  {i j n J N : ℕ} {T : ℕ → ℝ}

namespace GapRow

variable (Y : X.GapRow ν cap) (G : X.GapSetup ν cap)

include G in
lemma uniform_upper (hA : 1 ≤ A) (he : 0 < ε) (hd : 0 < δ) :
    ∀ᶠ n in atTop, ν.real (Y.high n A ε) ≤ δ := by
  let r := ε/4
  let p := δ/8
  have hr : 0 < r := by unfold r; positivity
  have hp : 0 < p := by unfold p; positivity
  obtain ⟨M,hM,hM'⟩ := Y.slope_tight G hp
  let d := min (r*p) (r/(1+M))
  let η := min p (r/(A+1))
  have hA' := zero_lt_one.trans_le hA
  have hη : 0 < η := by unfold η; positivity
  have hd' : 0 < d := by unfold d; positivity
  have h₁ : (1+M)*d ≤ r := (le_div_iff₀' (by positivity)).mp (min_le_right _ _)
  have h₂ : η*(A+1) ≤ r := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have h₃ : 2*r+(1+M)*d+η*(A+1) ≤ ε := by
    unfold r at *
    linarith only [h₁,h₂]
  obtain ⟨ρ,hρ,hρ',ht⟩ := G.small_steer hd'
  have hν := G.limit.1
  filter_upwards [Y.grow.eventually ht,Y.slope_time G (A := 1) le_rfl hη,
    Y.window_net G hρ.1 hA hr hp] with n hn he' hw
  obtain ⟨τ,hτ,hs,hc⟩ := hn
  obtain ⟨F,hF,hnet⟩ := hw
  have h₄ := Y.high_cost G n F hF hρ' h₃ hs
  have hi := ((G.inv.2 τ hτ.1).2 0).1
  have hB : 0 < Y.B n := G.B_pos (Y.one n)
  have hcur : (ν.prod X.law).real {z | r*Y.B n < |X.current τ 0 z|} ≤ p := by
    refine gap_markov hi (by positivity) (hc.trans ?_)
    exact (mul_le_mul_of_nonneg_right (show d ≤ r*p from min_le_left _ _) hB.le).trans_eq
      (by ring)
  rw [one_mul] at he'
  have hslope := (he' τ hτ).trans (show η ≤ p from min_le_left _ _)
  have he₅ := h₄.trans (add_le_add (hM' n)
    (add_le_add hcur (add_le_add hslope (hnet τ hτ.1))))
  unfold p at he₅
  linarith only [he₅,hd]

end GapRow

end

section

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

variable {ν : Measure (Profile ℝ)} {cap t s b W H D δ ε A B : ℝ}
  {i j n J N : ℕ} {T : ℕ → ℝ}

namespace GapRow

variable (Y : X.GapRow ν cap) (G : X.GapSetup ν cap)

include G in
lemma path_test {P : Profile ℝ} {ω : Ω} {x y : ℤ} {q : ℝ}
    (n : ℕ) (hn : good (X.N ω)) (hd : Cell.exactDepth (X.N ω))
    (hP : P 0 = 0) (hp : X.HasScore 0 (Y.time n) 0 x y ω q)
    (hy : |(y:ℝ)| ≤ A*Y.W n)
    (hi : |Y.dev n P x| ≤ ε*Y.B n)
    (ho : Y.out n (P,ω) ∉ Y.high n A ε)
    (hs : |Y.S n (Y.out n (P,ω)) - Y.S n P| ≤ δ) (hA : δ*A ≤ ε) :
    q-Y.time n*X.speed 0+Y.S n P*((x:ℝ)-y)*Y.H n ≤
      Y.gain n (P,ω)+3*ε*Y.B n := by
  have h₁ := (evolve_output G.line hn hd _ P _).1 _ _ hp
  have h₂ : Y.dev n (Y.out n (P,ω)) y ≤ ε*Y.B n :=
    le_of_not_gt fun h => ho ⟨y,hy,h⟩
  have he := (Y.affine_bound G n hs hy).trans
    (mul_le_mul_of_nonneg_right hA (G.B_pos (Y.one n)).le)
  have h₃ := (abs_le.mp hi).1
  simp only [dev,affine,gain,current,out,repin,hP] at h₂ he h₃ ⊢
  linarith only [h₁,h₂,he,h₃]

def testBad (n : ℕ) (A ε δ : ℝ) : Set (Profile ℝ × Ω) :=
  {z | Y.out n z ∈ Y.high n A ε} ∪ {z | δ < |Y.S n (Y.out n z) - Y.S n z.1|}

lemma out_measurable (n : ℕ) : Measurable (Y.out n) :=
  Measurable.of_eval fun i => (X.evolve_joint (Y.time n) i).sub (X.evolve_joint (Y.time n) 0)

lemma testBad_measurable (n : ℕ) (A ε δ : ℝ) : MeasurableSet (Y.testBad n A ε δ) :=
  ((Y.high_measurable n A ε).preimage (Y.out_measurable n)).union
    (measurableSet_lt measurable_const (continuous_abs.measurable.comp
      (((Y.S_measurable n).comp (Y.out_measurable n)).sub ((Y.S_measurable n).comp measurable_fst))))

include G in
lemma test_prob {η : ℝ} (hA : 1 ≤ A) (he : 0 < ε) (hd : 0 < δ)
    (hη : 0 < η) (hle : δ ≤ η) :
    ∀ᶠ n in atTop, (ν.prod X.law).real (Y.testBad n A ε δ) ≤ 2*η := by
  have hν := G.limit.1
  filter_upwards [Y.uniform_upper G hA he hη,Y.slope_time G le_rfl hd] with n hn hs
  have ht := zero_le_one.trans (Y.one n)
  have hm := ((G.inv.2 _ ht).1).measureReal_eq (Y.high_measurable n A ε)
  rw [two_mul]
  exact (measureReal_union_le _ _).trans (add_le_add (hm.trans_le hn)
    ((hs _ ⟨ht,(one_mul _).ge⟩).trans hle))

end GapRow

end

section

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

variable {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
  {μ : Measure S} {ν : Measure T} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {E : Set T} {F : Set (S × T)} {c δ : ℝ}

lemma fiber_right (hc : 0 ≤ c) (he : NullMeasurableSet E ν)
    (h : ∀ᵐ y ∂ν, y ∈ E → c ≤ μ.real {x | (x,y) ∈ F}) :
    c*ν.real E ≤ (μ.prod ν).real F := by
  let U := toMeasurable (μ.prod ν) F
  have hm : NullMeasurableSet U (μ.prod ν) := (measurableSet_toMeasurable _ _).nullMeasurableSet
  have hs : F ⊆ U := subset_toMeasurable _ _
  have hU : (ν.prod μ).real (Prod.swap ⁻¹' U) = (μ.prod ν).real F := by
    unfold Measure.real
    rw [Measure.measurePreserving_swap.measure_preimage hm]
    exact congrArg ENNReal.toReal (measure_toMeasurable _)
  refine le_trans ?_ hU.le
  refine fiber_lower hc he ?_
  filter_upwards [h] with y hy he'
  exact (hy he').trans (measureReal_mono fun _ hx => hs hx)

lemma fiber_upper (hc : c ≤ 1) (hc' : 0 ≤ c) (he : ν.real Eᶜ ≤ δ)
    (hf : NullMeasurableSet F (μ.prod ν))
    (h : ∀ᵐ y ∂ν, y ∈ E → μ.real {x | (x,y) ∈ F} ≤ c) :
    (μ.prod ν).real F ≤ δ+c := by
  let U := toMeasurable ν Eᶜ
  have hm : MeasurableSet U := measurableSet_toMeasurable _ _
  have hu : ν.real U ≤ δ := by
    simpa only [U,Measure.real,measure_toMeasurable] using he
  have hp : (1-c)*ν.real Uᶜ ≤ (μ.prod ν).real Fᶜ := by
    refine fiber_right (sub_nonneg.mpr hc) hm.compl.nullMeasurableSet ?_
    filter_upwards [h] with y hy hy'
    have he' : y ∈ E := not_not.mp fun hn => hy' (subset_toMeasurable _ _ hn)
    have h₁ := hy he'
    let R := {x | (x,y) ∈ F}
    have h₂ : μ.real univ ≤ μ.real (R ∪ Rᶜ) := by rw [union_compl_self]
    rw [probReal_univ] at h₂
    change 1-c ≤ μ.real Rᶜ
    exact sub_le_iff_le_add'.mpr ((h₂.trans (measureReal_union_le _ _)).trans
      (add_le_add h₁ le_rfl))
  rw [probReal_compl_eq_one_sub₀ hf,probReal_compl_eq_one_sub hm] at hp
  linarith only [hu,hp,mul_nonneg hc' (measureReal_nonneg (μ:=ν) (s:=U))]

end

section

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

variable {ν : Measure (Profile ℝ)} {cap t s b W H D δ ε A B : ℝ}
  {i j n J N : ℕ} {T : ℕ → ℝ}

namespace GapRow

variable (Y : X.GapRow ν cap) (G : X.GapSetup ν cap)

def richEvent (n : ℕ) (A ε : ℝ) (pos : Bool) : Set Ω :=
  {ω | ∃ x y : ℤ, |(x:ℝ)| ≤ A*Y.W n ∧ |(y:ℝ)| ≤ A*Y.W n ∧
    (if pos then y ≤ x else x ≤ y) ∧ ∃ q, X.HasScore 0 (Y.time n) 0 x y ω q ∧
      Y.time n*X.speed 0-ε*Y.B n ≤ q}

def lowTest (n : ℕ) (A ε : ℝ) : Set (Profile ℝ × Ω) :=
  {z | Y.gain n z < -(4*ε*Y.B n)} \ Y.testBad n A ε (ε/A)

lemma gain_measurable (n : ℕ) : Measurable (Y.gain n) :=
  ((X.evolve_joint _ 0).sub ((measurable_pi_apply 0).comp measurable_fst)).sub_const _

lemma lowTest_measurable (n : ℕ) (A ε : ℝ) : MeasurableSet (Y.lowTest n A ε) :=
  (measurableSet_lt (Y.gain_measurable n) measurable_const).diff (Y.testBad_measurable _ _ _ _)

include G in
lemma low_fiber {ω : Ω} (hn : good (X.N ω)) (hd : Cell.exactDepth (X.N ω))
    (hA : 1 ≤ A) (hp : ∀ i : ℤ, |(i:ℝ)| ≤ A*Y.W n →
      ν.real {P | ε*Y.B n < |Y.dev n P i|} ≤ ε)
    (he : ω ∈ Y.richEvent n A ε true ∩ Y.richEvent n A ε false) :
    ν.real {P | (P,ω) ∈ Y.lowTest n A ε} ≤ 2*ε := by
  have hν := G.limit.1
  obtain ⟨⟨x,y,hx,hy,hxy,q,hq,hq'⟩,⟨u,v,hu,hv,huv,r,hr,hr'⟩⟩ := he
  rw [two_mul]
  refine le_trans ?_ ((measureReal_union_le _ _).trans (add_le_add (hp x hx) (hp u hu)))
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [G.limit.2] with P hP h
  obtain ⟨hl,hb⟩ := h
  have ho : Y.out n (P,ω) ∉ Y.high n A ε := fun h => hb (Or.inl h)
  have hs : |Y.S n (Y.out n (P,ω)) - Y.S n P| ≤ ε/A :=
    le_of_not_gt fun h => hb (Or.inr h)
  have heA := (div_mul_cancel₀ ε (zero_lt_one.trans_le hA).ne').le
  change Y.gain n (P,ω) < -(4*ε*Y.B n) at hl
  rcases le_total 0 (Y.S n P) with hS | hS
  · left
    change ε*Y.B n < |Y.dev n P x|
    refine lt_of_not_ge fun hi => ?_
    have htest := Y.path_test G n hn hd hP hq hy hi ho hs heA
    have hz := mul_nonneg (mul_nonneg hS (sub_nonneg.mpr
      (Int.cast_le.mpr (show y ≤ x from hxy) : (y:ℝ) ≤ x))) (G.H_pos (Y.one n)).le
    linarith only [htest,hz,hq',hl]
  · right
    change ε*Y.B n < |Y.dev n P u|
    refine lt_of_not_ge fun hi => ?_
    have htest := Y.path_test G n hn hd hP hr hv hi ho hs heA
    have hz := mul_nonneg (mul_nonneg_of_nonpos_of_nonpos hS (sub_nonpos.mpr
      (Int.cast_le.mpr (show u ≤ v from huv) : (u:ℝ) ≤ v))) (G.H_pos (Y.one n)).le
    linarith only [htest,hz,hr',hl]

end GapRow

end

end Diagram

end TetrominoDeposition.Sh.UprightSecants.Decay.NoRowProof
