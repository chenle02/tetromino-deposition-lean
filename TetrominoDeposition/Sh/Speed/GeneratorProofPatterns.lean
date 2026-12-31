/-
T:sh-order K2b2. Zero and one launch in a finite anchor set. Adapted from the project's
Cell/LocalCounts, FuturePattern, PatternCases, PatternIntegral and PastObservation. Book,
Chapter 14. Physical time on the line.
-/
module

public import TetrominoDeposition.Sh.Speed.GeneratorProofControl

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.Speed.GeneratorProof
open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark} [IsProbabilityMeasure μ]
  {A K : Finset ℤ} {p : ℤ × Mark}

variable {a : Time}

/-- Rates are per physical unit of time, one in total at each anchor. -/
abbrev events (K : Finset ℤ) := K ×ˢ (Finset.univ : Finset Mark)

lemma rate_sum (μ : Measure Mark) [IsProbabilityMeasure μ] (K : Finset ℤ) :
    ∑ p ∈ events K, μ.real {p.2} = K.card := by
  have mass : ∑ g : Mark, μ.real {g} = 1 := by
    rw [sum_measureReal_singleton, Finset.coe_univ, probReal_univ]
  simp only [events, Finset.sum_product, mass, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- The mark on the first arrival in a fresh record has occurrence number zero. -/
def single (K : Finset ℤ) (a : Time) (p : ℤ × Mark) : Set Catalogue :=
  (Prod.fst ⁻¹' patternOn K a (spikeCount p.1)) ∩ {v | v.2 (p.1,0) = p.2}

lemma meas_single (K : Finset ℤ) (a : Time) (p : ℤ × Mark) :
    MeasurableSet (single K a p) :=
  ((pattern_meas _ _ _).preimage measurable_fst).inter
    ((show Measurable (fun v : Catalogue => v.2 (p.1,0)) by fun_prop)
      (measurableSet_singleton _))

omit [IsProbabilityMeasure P] [IsProbabilityMeasure μ] in
lemma meas_after (h : Inputs μ P N B) (b : Time) :
    Measurable (afterRecord N B b) := (resume_meas b).comp (record_meas h)

omit [IsProbabilityMeasure μ] in
lemma prob_quiet (h : Inputs μ P N B) (K : Finset ℤ) (a b : Time) :
    P.real (afterRecord N B b ⁻¹' quietSet K a) = voidProb K a :=
  (fresh_mass h _ _ (quiet_meas _ _)).trans (zero_pattern h.1 _ _)

omit [IsProbabilityMeasure μ] in
lemma prob_single (h : Inputs μ P N B) (hp : p ∈ events K) (a b : Time) :
    P.real (afterRecord N B b ⁻¹' single K a p) =
      voidProb K a * a * μ.real {p.2} := by
  have hi : p.1 ∈ K := (Finset.mem_product.mp hp).1
  rw [afterRecord,fresh_mass h _ _ (meas_single _ _ _)]
  have hm : MeasurableSet {m : Marks | m (p.1,0) = p.2} :=
    (measurable_pi_apply _ (measurableSet_singleton _))
  change P.real ((N ⁻¹' patternOn K a (spikeCount p.1)) ∩
    B ⁻¹' {m | m (p.1,0) = p.2}) = _
  rw [independent_test h.2.2.1 (pattern_meas _ _ _) hm,one_pattern h.1 hi]
  have hM : Measurable (fun ω => B ω (p.1,0)) := h.2.1.eval
  have he : P.map (fun ω => B ω (p.1,0)) = μ := (h.2.2.2.2 _).map_eq
  rw [measureReal_def,measureReal_def μ,← he,Measure.map_apply hM
    (measurableSet_singleton _)]
  rfl

def remainder (K : Finset ℤ) (a : Time) : Set Catalogue :=
  {v | v ∉ quietSet K a ∧ ∀ p ∈ events K, v ∉ single K a p}

lemma meas_remainder (K : Finset ℤ) (a : Time) : MeasurableSet (remainder K a) :=
  (quiet_meas K a).compl.inter (test_forall fun p : ℤ × Mark =>
    test_imp (test_const (p ∈ events K)) (meas_single K a p).compl)

variable {x : Catalogue} {q : ℤ × Mark}

lemma single_not_quiet (hp : p ∈ events K) (hx : x ∈ single K a p) :
    x ∉ quietSet K a := by
  intro he
  have hi := (Finset.mem_product.mp hp).1
  have hs := pattern_iff.mp hx.1 p.1 hi
  have hq := pattern_iff.mp he p.1 hi
  simp [spikeCount] at hs
  exact one_ne_zero (hs.symm.trans hq)

lemma unique_single (hp : p ∈ events K) (hx : x ∈ single K a p)
    (hy : x ∈ single K a q) : p = q := by
  obtain ⟨i,e⟩ := p
  obtain ⟨j,d⟩ := q
  have hi : i ∈ K := (Finset.mem_product.mp hp).1
  have he := (pattern_iff.mp hx.1 i hi).symm.trans (pattern_iff.mp hy.1 i hi)
  have hij : j = i := by
    by_contra hne
    simp [spikeCount,hne] at he
  subst j
  have hd : e = d := hx.2.symm.trans hy.2
  exact congrArg (Prod.mk i) hd

lemma cases_indicator (K : Finset ℤ) (a : Time) (x : Catalogue) (v : ℝ) :
    v = (remainder K a).indicator (fun _ => v) x +
      (quietSet K a).indicator (fun _ => v) x +
      ∑ p ∈ events K, (single K a p).indicator (fun _ => v) x := by
  by_cases hs : ∃ p ∈ events K, x ∈ single K a p
  · obtain ⟨p,hp,hx⟩ := hs
    have hm : x ∉ remainder K a := fun h => h.2 p hp hx
    rw [indicator_of_notMem hm,indicator_of_notMem (single_not_quiet hp hx),
      Finset.sum_eq_single_of_mem p hp,indicator_of_mem hx,zero_add,zero_add]
    exact fun q _ hq => indicator_of_notMem
      (fun hy => hq (unique_single hp hx hy).symm) _
  push Not at hs
  rw [Finset.sum_eq_zero (fun p hp => indicator_of_notMem (hs p hp) _),add_zero]
  by_cases hq : x ∈ quietSet K a
  · rw [indicator_of_mem hq,indicator_of_notMem
      (show x ∉ remainder K a from fun h => h.1 hq),zero_add]
  · rw [indicator_of_notMem hq,indicator_of_mem
      (show x ∈ remainder K a from ⟨hq,hs⟩),add_zero]

omit [IsProbabilityMeasure P] in
lemma integral_cases {R : Ω → Catalogue} {Y : Ω → ℝ}
    (mr : Measurable R) (hi : Integrable Y P) (K : Finset ℤ) (a : Time) :
    (∫ ω, Y ω ∂P) =
      (∫ ω in R ⁻¹' remainder K a, Y ω ∂P) +
      (∫ ω in R ⁻¹' quietSet K a, Y ω ∂P) +
      ∑ p ∈ events K, ∫ ω in R ⁻¹' single K a p, Y ω ∂P := by
  let Z := fun (s : Set Catalogue) => (R ⁻¹' s).indicator Y
  have e : Y = fun ω => Z (remainder K a) ω + Z (quietSet K a) ω +
      ∑ p ∈ events K, Z (single K a p) ω := by
    funext ω
    have h (s : Set Catalogue) : Z s ω = s.indicator (fun _ => Y ω) (R ω) := by
      by_cases hx : R ω ∈ s <;> simp [Z,hx]
    simp only [h]
    exact cases_indicator _ _ _ _
  have hm := (meas_remainder K a).preimage mr
  have hq := (quiet_meas K a).preimage mr
  have hs (p : ℤ × Mark) := (meas_single K a p).preimage mr
  have hm' : Integrable (fun ω => Z (remainder K a) ω + Z (quietSet K a) ω) P :=
    (hi.indicator hm).add (hi.indicator hq)
  have hs' (p : ℤ × Mark) (_ : p ∈ events K) : Integrable (Z (single K a p)) P :=
    hi.indicator (hs p)
  conv_lhs => rw [e]
  rw [integral_add hm' (integrable_finsetSum _ hs'),
    integral_finsetSum _ hs']
  unfold Z
  rw [integral_add (hi.indicator hm) (hi.indicator hq),integral_indicator hm,
    integral_indicator hq]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun p _ => integral_indicator (hs p))

lemma prob_remainder (h : Inputs μ P N B) (K : Finset ℤ) (a b : Time) :
    P.real (afterRecord N B b ⁻¹' remainder K a) =
      1 - voidProb K a * (1 + K.card * (a:ℝ)) := by
  have e := integral_cases (meas_after h b) (integrable_const (1:ℝ) (μ:=P)) K a
  rw [integral_const,probReal_univ,one_smul] at e
  simp only [setIntegral_const,smul_eq_mul,mul_one,prob_quiet h] at e
  have hs := Finset.sum_congr (s₁:=events K) rfl fun _ hp => prob_single h hp a b
  rw [hs,← Finset.mul_sum,rate_sum] at e
  linarith

lemma bound_remainder (h : Inputs μ P N B) (K : Finset ℤ) (a b : Time) :
    P.real (afterRecord N B b ⁻¹' remainder K a) ≤ (K.card * (a:ℝ)) ^ 2 := by
  rw [prob_remainder h,voidProb,neg_mul]
  have hl := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-((K.card:ℝ) * a)))
    (show 0 ≤ 1 + K.card * (a:ℝ) by positivity)
  linarith

lemma indep_profile (h : Inputs μ P N B) (u t : ℝ) :
    IndepFun (afterRecord N B t.toNNReal) (profile N B u t) P := by
  have e := (split_records h t.toNNReal).1.symm.comp
    measurable_fst ((sampleProfile_meas u t).comp measurable_snd)
  have he : (sampleProfile u t ∘ Prod.snd) ∘ pastRecord t.toNNReal ∘
      sampleRecord N B = profile N B u t := by
    funext ω i
    simp only [comp_apply,sampleProfile,pastRecord,sampleRecord,past_score]
    rfl
  rw [he] at e
  exact e

lemma factor {G : Profile ℝ → ℝ} (hg : LocalTest A G)
    (h : Inputs μ P N B) {D : Set Catalogue} (hd : MeasurableSet D) (u t : ℝ) :
    let S := afterRecord N B t.toNNReal ⁻¹' D
    (∫ ω in S, G (profile N B u t ω) ∂P) =
      P.real S * mean P N B u G t := by
  let R := afterRecord N B t.toNNReal
  let Z := (R ⁻¹' D).indicator fun _ => (1:ℝ)
  let Y := G ∘ profile N B u t
  have hz := hd.preimage (meas_after h t.toNNReal)
  have hz' : Integrable Z P := (integrable_const _).indicator hz
  have hZ : D.indicator (fun _ => (1:ℝ)) ∘ R = Z := by
    funext ω
    by_cases hx : R ω ∈ D <;> simp [Z,hx]
  have hi : IndepFun Z Y P := by
    rw [← hZ]
    exact (indep_profile h u t).comp (measurable_const.indicator hd) hg.measurable
  have he (ω) : Z ω * Y ω = (R ⁻¹' D).indicator Y ω := by
    by_cases hx : R ω ∈ D <;> simp [Z,hx]
  have e := hi.integral_fun_mul_eq_mul_integral hz'.aestronglyMeasurable
    (integrable_test hg h u t).aestronglyMeasurable
  simp only [he] at e
  unfold Z at e
  rw [integral_indicator hz,integral_indicator hz,setIntegral_const,smul_eq_mul,mul_one] at e
  exact e

end TetrominoDeposition.Sh.Speed.GeneratorProof
