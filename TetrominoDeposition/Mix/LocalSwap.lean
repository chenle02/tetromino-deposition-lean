/-
Le Chen. Replacing a fixed box by an independent copy gives a noise of
the same kind (`BoxSwap`).
-/
module

public import TetrominoDeposition.Mix.LocalSplit
public import TetrominoDeposition.Mix.PathSumNoise
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Distributions.Poisson.Basic

@[expose] public section
noncomputable section

open Function Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Mix

open Graphical (Counts Time)

variable {A B : Time}

lemma clamp_low {t : Time} (hAB : A ≤ B) (h : t ≤ A) : clampTime A B t = A := by
  rw [clampTime,max_eq_left h,min_eq_left hAB]

lemma clamp_mid {t : Time} (h : A ≤ t) (h' : t ≤ B) : clampTime A B t = t := by
  rw [clampTime,max_eq_right h,min_eq_left h']

lemma clamp_high {t : Time} (h : B ≤ t) : clampTime A B t = B := by
  rw [clampTime,min_eq_right (h.trans (le_max_right _ _))]

/-- A quantity read at the three cut times. -/
lemma cut_sum (hAB : A ≤ B) (f : Time → ℝ) (t : Time) :
    f (min t A) + f (clampTime A B t) + f (max t B) = f t + f A + f B := by
  rcases le_total t A with h | h
  · rw [clamp_low hAB h,min_eq_left h,max_eq_right (h.trans hAB)]
  rcases le_total t B with h' | h'
  · rw [clamp_mid h h',min_eq_right h,max_eq_right h']
    ring
  · rw [clamp_high h',min_eq_right h,max_eq_left h']
    ring

lemma cut_length (hAB : A ≤ B) (s t : Time) :
    (((min t A : Time) : ℝ) - (min s A : Time)) + ((clampTime A B t : ℝ) - clampTime A B s) +
      (((max t B : Time) : ℝ) - (max s B : Time)) = t - s := by
  have h1 := cut_sum hAB (fun t => (t : ℝ)) t
  have h2 := cut_sum hAB (fun t => (t : ℝ)) s
  linarith

lemma cut_rate (hAB : A ≤ B) {s t : Time} (hst : s ≤ t) :
    (min t A - min s A) + (clampTime A B t - clampTime A B s) + (max t B - max s B) = t - s := by
  apply NNReal.coe_injective
  rw [NNReal.coe_add,NNReal.coe_add,NNReal.coe_sub (min_le_min_right A hst),
    NNReal.coe_sub (clamp_mono A B hst),NNReal.coe_sub (max_le_max_right B hst),
    NNReal.coe_sub hst]
  exact cut_length hAB s t

/-- Stopping a path at the ends of the box keeps it cadlag. -/
lemma clamp_cadlag {E : Type*} [TopologicalSpace E] {f : Time → E} (hf : IsCadlag f)
    (hAB : A ≤ B) : IsCadlag fun t => f (clampTime A B t) := by
  refine ⟨fun t => ?_,fun t => ?_⟩
  · change Tendsto _ (𝓝[>] t) (𝓝 (f (clampTime A B t)))
    rcases lt_or_ge t A with h | h
    · rw [clamp_low hAB h.le]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT h] with s hs
      rw [clamp_low hAB hs.2.le]
    rcases lt_or_ge t B with h' | h'
    · rw [clamp_mid h h'.le]
      have c : Tendsto f (𝓝[>] t) (𝓝 (f t)) := hf.1 t
      refine c.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT h'] with s hs
      rw [clamp_mid (h.trans hs.1.le) hs.2.le]
    · rw [clamp_high h']
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [clamp_high (h'.trans (le_of_lt hs))]
  · rcases le_or_gt t A with h | h
    · refine ⟨f A,tendsto_const_nhds.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [clamp_low hAB ((le_of_lt hs).trans h)]
    rcases le_or_gt t B with h' | h'
    · obtain ⟨l,hl⟩ := hf.2 t
      refine ⟨l,hl.congr' ?_⟩
      filter_upwards [Ioo_mem_nhdsLT h] with s hs
      rw [clamp_mid hs.1.le (hs.2.le.trans h')]
    · refine ⟨f B,tendsto_const_nhds.congr' ?_⟩
      filter_upwards [Ioo_mem_nhdsLT h'] with s hs
      rw [clamp_high hs.1.le]

variable {Z : Set ℤ} {z : ℤ} {n m : Counts} {w u : Noise}

lemma swapNoise_in (hz : z ∈ Z) (t : Time) : swapNoise Z A B w u z t =
    w z t + (u z (clampTime A B t) - u z A) - (w z (clampTime A B t) - w z A) := by
  simp [swapNoise,hz]

lemma swapNoise_out (hz : z ∉ Z) : swapNoise Z A B w u z = w z := by
  funext t
  simp [swapNoise,hz]

lemma swapCounts_in (hz : z ∈ Z) (t : Time) : swapCounts Z A B n m z t =
    n z t + (m z (clampTime A B t) - m z A) - (n z (clampTime A B t) - n z A) := by
  simp [swapCounts,hz]

lemma swapCounts_out (hz : z ∉ Z) : swapCounts Z A B n m z = n z := by
  funext t
  simp [swapCounts,hz]

lemma swapNoise_cadlag (hAB : A ≤ B) (hw : IsCadlag (w z)) (hu : IsCadlag (u z)) :
    IsCadlag (swapNoise Z A B w u z) := by
  by_cases hz : z ∈ Z
  · rw [show swapNoise Z A B w u z = fun t => w z t + (u z (clampTime A B t) - u z A) -
      (w z (clampTime A B t) - w z A) from funext (swapNoise_in hz)]
    have h1 := (clamp_cadlag hu hAB).continuous_comp (g := fun x => x - u z A) (by fun_prop)
    have h2 := (clamp_cadlag hw hAB).continuous_comp (g := fun x => x - w z A) (by fun_prop)
    exact (hw.continuous_comp₂ (φ := fun a b => a + b) h1 (by fun_prop)).continuous_comp₂
      (φ := fun a b => a - b) h2 (by fun_prop)
  · rwa [swapNoise_out hz]

lemma swapCounts_cadlag (hAB : A ≤ B) (hn : IsCadlag (n z)) (hm : IsCadlag (m z)) :
    IsCadlag (swapCounts Z A B n m z) := by
  by_cases hz : z ∈ Z
  · rw [show swapCounts Z A B n m z = fun t => n z t + (m z (clampTime A B t) - m z A) -
      (n z (clampTime A B t) - n z A) from funext (swapCounts_in hz)]
    have h1 := (clamp_cadlag hm hAB).continuous_comp (g := fun x => x - m z A)
      continuous_of_discreteTopology
    have h2 := (clamp_cadlag hn hAB).continuous_comp (g := fun x => x - n z A)
      continuous_of_discreteTopology
    exact (hn.continuous_comp₂ (φ := fun a b => a + b) h1
      continuous_of_discreteTopology).continuous_comp₂ (φ := fun a b => a - b) h2
      continuous_of_discreteTopology
  · rwa [swapCounts_out hz]

/-- The truncated differences in `swapCounts` lose nothing. -/
lemma swapCounts_cast (hz : z ∈ Z) (hAB : A ≤ B) (hn : Monotone (n z)) (hm : Monotone (m z))
    (t : Time) : (swapCounts Z A B n m z t : ℤ) =
      n z t + (m z (clampTime A B t) - m z A) - (n z (clampTime A B t) - n z A) := by
  have hA : A ≤ clampTime A B t := le_min (le_max_left _ _) hAB
  have h1 := hn hA
  have h2 := hm hA
  have h3 : n z (clampTime A B t) ≤ n z t + n z A := by
    rcases le_total t A with h | h
    · rw [clamp_low hAB h]; omega
    rcases le_total t B with h' | h'
    · rw [clamp_mid h h']; omega
    · rw [clamp_high h']; exact (hn h').trans (by omega)
  rw [swapCounts_in hz]
  omega

lemma cut_int (hAB : A ≤ B) (f : Time → ℤ) (t : Time) :
    f (min t A) + f (clampTime A B t) + f (max t B) = f t + f A + f B := by
  have := cut_sum hAB (fun t => (f t : ℝ)) t
  exact_mod_cast this

lemma swapNoise_step (hz : z ∈ Z) (hAB : A ≤ B) (s t : Time) :
    swapNoise Z A B w u z t - swapNoise Z A B w u z s =
      (w z (min t A) - w z (min s A)) + (u z (clampTime A B t) - u z (clampTime A B s)) +
        (w z (max t B) - w z (max s B)) := by
  have h1 := cut_sum hAB (w z) t
  have h2 := cut_sum hAB (w z) s
  rw [swapNoise_in hz,swapNoise_in hz]
  linarith

lemma swapCounts_step (hz : z ∈ Z) (hAB : A ≤ B) (hn : Monotone (n z)) (hm : Monotone (m z))
    {s t : Time} (hst : s ≤ t) :
    swapCounts Z A B n m z t - swapCounts Z A B n m z s =
      (n z (min t A) - n z (min s A)) + (m z (clampTime A B t) - m z (clampTime A B s)) +
        (n z (max t B) - n z (max s B)) := by
  have h1 := cut_int hAB (fun t => (n z t : ℤ)) t
  have h2 := cut_int hAB (fun t => (n z t : ℤ)) s
  have h3 := swapCounts_cast hz hAB hn hm t
  have h4 := swapCounts_cast hz hAB hn hm s
  have h5 := hn (min_le_min_right A hst)
  have h6 := hm (clamp_mono A B hst)
  have h7 := hn (max_le_max_right B hst)
  omega

lemma swapCounts_mono (hAB : A ≤ B) (hn : Monotone (n z)) (hm : Monotone (m z)) :
    Monotone (swapCounts Z A B n m z) := by
  by_cases hz : z ∈ Z
  · intro s t hst
    have h1 := cut_int hAB (fun t => (n z t : ℤ)) t
    have h2 := cut_int hAB (fun t => (n z t : ℤ)) s
    have h3 := swapCounts_cast hz hAB hn hm t
    have h4 := swapCounts_cast hz hAB hn hm s
    have h5 := hn (min_le_min_right A hst)
    have h6 := hm (clamp_mono A B hst)
    have h7 := hn (max_le_max_right B hst)
    omega
  · rwa [swapCounts_out hz]

/-- The two middle factors of a product of four may be exchanged. -/
lemma four_swap {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    [MeasurableSpace δ] (a : Measure α) (b : Measure β) (c : Measure γ) (d : Measure δ)
    [IsProbabilityMeasure a] [IsProbabilityMeasure b] [IsProbabilityMeasure c]
    [IsProbabilityMeasure d] :
    MeasurePreserving (fun p : (α × β) × (γ × δ) => ((p.1.1,p.2.1),(p.1.2,p.2.2)))
      ((a.prod b).prod (c.prod d)) ((a.prod c).prod (b.prod d)) := by
  have h1 := measurePreserving_prodAssoc a b (c.prod d)
  have h2 := (measurePreserving_prodAssoc b c d).symm
  have h3 := (Measure.measurePreserving_swap (μ := b) (ν := c)).prod (MeasurePreserving.id d)
  have h4 := measurePreserving_prodAssoc c b d
  have h5 := (measurePreserving_prodAssoc a c (b.prod d)).symm
  exact h5.comp (((MeasurePreserving.id a).prod (h4.comp (h3.comp h2))).comp h1)

section Law

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N M : Ω → Counts} {W U : Ω → Noise}

lemma swapNoise_measurable (Z : Set ℤ) (A B : Time) :
    Measurable fun p : Noise × Noise => swapNoise Z A B p.1 p.2 := by
  refine Measurable.of_eval fun z => Measurable.of_eval fun t => ?_
  by_cases hz : z ∈ Z
  · simp only [swapNoise_in hz]
    fun_prop
  · simp only [swapNoise_out hz]
    fun_prop

lemma swapCounts_measurable (Z : Set ℤ) (A B : Time) :
    Measurable fun p : Counts × Counts => swapCounts Z A B p.1 p.2 := by
  refine Measurable.of_eval fun z => Measurable.of_eval fun t => ?_
  by_cases hz : z ∈ Z
  · simp only [swapCounts_in hz]
    fun_prop
  · simp only [swapCounts_out hz]
    fun_prop

/-- One site of the swap, as a function of the two paths at this site. -/
lemma swapNoise_site (Z : Set ℤ) (A B : Time) (z : ℤ) : ∃ g : (Time → ℝ) × (Time → ℝ) → Time → ℝ,
    Measurable g ∧ ∀ w u : Noise, swapNoise Z A B w u z = g (w z,u z) := by
  by_cases hz : z ∈ Z
  · refine ⟨fun p t => p.1 t + (p.2 (clampTime A B t) - p.2 A) -
      (p.1 (clampTime A B t) - p.1 A),?_,fun w u => funext (swapNoise_in hz)⟩
    exact Measurable.of_eval fun t => by fun_prop
  · exact ⟨Prod.fst,measurable_fst,fun w u => swapNoise_out hz⟩

lemma swapCounts_site (Z : Set ℤ) (A B : Time) (z : ℤ) : ∃ g : (Time → ℕ) × (Time → ℕ) → Time → ℕ,
    Measurable g ∧ ∀ n m : Counts, swapCounts Z A B n m z = g (n z,m z) := by
  by_cases hz : z ∈ Z
  · refine ⟨fun p t => p.1 t + (p.2 (clampTime A B t) - p.2 A) -
      (p.1 (clampTime A B t) - p.1 A),?_,fun w u => funext (swapCounts_in hz)⟩
    exact Measurable.of_eval fun t => by fun_prop
  · exact ⟨Prod.fst,measurable_fst,fun w u => swapCounts_out hz⟩

omit [IsProbabilityMeasure P] in
lemma site_indep {E : Type*} [MeasurableSpace E] {X X' : Ω → ℤ → Time → E}
    (hi : IndepFun X X' P) (z : ℤ) : IndepFun (fun ω t => X ω z t) (fun ω t => X' ω z t) P :=
  hi.comp (measurable_pi_apply z) (measurable_pi_apply z)

omit [IsProbabilityMeasure P] in
lemma swap_clocks (hAB : A ≤ B) (hN : RateOne P N) (hM : RateOne P M) (hi : IndepFun N M P) :
    RateOne P fun ω => swapCounts Z A B (N ω) (M ω) := by
  obtain ⟨n1,n2,n3,n4,n5⟩ := hN
  obtain ⟨m1,m2,m3,m4,m5⟩ := hM
  have vN (i : ℤ) (t : Time) : Measurable fun ω => N ω i t :=
    (measurable_pi_apply t).comp ((measurable_pi_apply i).comp n1)
  have vM (i : ℤ) (t : Time) : Measurable fun ω => M ω i t :=
    (measurable_pi_apply t).comp ((measurable_pi_apply i).comp m1)
  have step (i : ℤ) (hz : i ∈ Z) (s t : Time) (hst : s ≤ t) :
      (fun ω => swapCounts Z A B (N ω) (M ω) i t - swapCounts Z A B (N ω) (M ω) i s) =ᵐ[P]
        fun ω => piece A B (fun t ω => N ω i t) (fun t ω => M ω i t) s t 0 ω +
          piece A B (fun t ω => N ω i t) (fun t ω => M ω i t) s t 1 ω +
          piece A B (fun t ω => N ω i t) (fun t ω => M ω i t) s t 2 ω := by
    filter_upwards [n2,m2] with ω h1 h2
    exact swapCounts_step hz hAB (h1 i).2.1 (h2 i).2.1 hst
  refine ⟨(swapCounts_measurable Z A B).comp (n1.prodMk m1),?_,?_,fun i => ?_,fun i s t hst => ?_⟩
  · filter_upwards [n2,m2] with ω h1 h2 i
    refine ⟨?_,swapCounts_mono hAB (h1 i).2.1 (h2 i).2.1,
      swapCounts_cadlag hAB (h1 i).2.2 (h2 i).2.2⟩
    by_cases hz : i ∈ Z
    · rw [swapCounts_in hz,clamp_low hAB zero_le,(h1 i).1]
      simp
    · rw [swapCounts_out hz,(h1 i).1]
  · choose g hg e using swapCounts_site Z A B
    simp only [e]
    exact sites_indep (X := fun i ω => N ω i) (X' := fun i ω => M ω i)
      (fun i => (measurable_pi_apply i).comp n1) (fun i => (measurable_pi_apply i).comp m1)
      n3 m3 hi hg
  · by_cases hz : i ∈ Z
    · exact pieces_increments hAB (vN i) (vM i) (n4 i) (m4 i) (site_indep hi i) (step i hz)
    · simp only [swapCounts_out hz]
      exact n4 i
  · by_cases hz : i ∈ Z
    · have h3 := piece_three hAB (vN i) (vM i) (n4 i) (m4 i) (site_indep hi i) hst
      have hp := piece_measurable (A := A) (B := B) (vN i) (vM i) s t
      have l0 := n5 i _ _ (min_le_min_right A hst)
      have l1 := m5 i _ _ (clamp_mono A B hst)
      have l2 := n5 i _ _ (max_le_max_right B hst)
      have h01 := (h3.indepFun (show (0 : Fin 3) ≠ 1 by decide)).hasLaw_add_poissonMeasure l0 l1
      have h012 := (h3.indepFun_add_left hp 0 1 2 (by decide)
        (by decide)).hasLaw_add_poissonMeasure h01 l2
      rw [cut_rate hAB hst] at h012
      exact h012.congr (step i hz s t hst)
    · simp only [swapCounts_out hz]
      exact n5 i s t hst

/-- Exponents add over the three pieces. -/
lemma swap_exp (hAB : A ≤ B) (hW : StickyNoise P N W) (hU : StickyNoise P M U)
    (hi : IndepFun W U P) {i : ℤ} (hz : i ∈ Z) {s t : Time} (hst : s ≤ t) {θ c : ℝ}
    (h1 : ∀ s t, s ≤ t → Integrable (fun ω => Real.exp (θ * (W ω i t - W ω i s))) P ∧
      (∫ ω, Real.exp (θ * (W ω i t - W ω i s)) ∂P) ≤ Real.exp (((t : ℝ) - s) * c))
    (h2 : ∀ s t, s ≤ t → Integrable (fun ω => Real.exp (θ * (U ω i t - U ω i s))) P ∧
      (∫ ω, Real.exp (θ * (U ω i t - U ω i s)) ∂P) ≤ Real.exp (((t : ℝ) - s) * c)) :
    Integrable (fun ω => Real.exp (θ * (swapNoise Z A B (W ω) (U ω) i t -
        swapNoise Z A B (W ω) (U ω) i s))) P ∧
      (∫ ω, Real.exp (θ * (swapNoise Z A B (W ω) (U ω) i t -
        swapNoise Z A B (W ω) (U ω) i s)) ∂P) ≤ Real.exp (((t : ℝ) - s) * c) := by
  let D := piece A B (fun t ω => W ω i t) (fun t ω => U ω i t) s t
  have hD : iIndepFun D P := piece_three hAB (noise_value hW i) (noise_value hU i)
    (hW.increments i) (hU.increments i) (site_indep hi i) hst
  have hm : ∀ j, Measurable (D j) := piece_measurable (noise_value hW i) (noise_value hU i) s t
  have p0 := h1 _ _ (min_le_min_right A hst)
  have p1 := h2 _ _ (clamp_mono A B hst)
  have p2 := h1 _ _ (max_le_max_right B hst)
  have e : (fun ω => Real.exp (θ * (swapNoise Z A B (W ω) (U ω) i t -
      swapNoise Z A B (W ω) (U ω) i s))) =
      fun ω => Real.exp (θ * (∑ j ∈ Finset.univ, D j) ω) := by
    funext ω
    rw [swapNoise_step hz hAB,Finset.sum_apply,Fin.sum_univ_three]
    rfl
  rw [e]
  refine ⟨hD.integrable_exp_mul_sum hm fun j _ => ?_,?_⟩
  · fin_cases j
    · exact p0.1
    · exact p1.1
    · exact p2.1
  · have := hD.mgf_sum (t := θ) hm Finset.univ
    rw [Fin.prod_univ_three] at this
    change mgf _ P θ ≤ _
    rw [this,← cut_length hAB s t,add_mul,add_mul,Real.exp_add,Real.exp_add]
    have q (j : Fin 3) : 0 ≤ mgf (D j) P θ := mgf_nonneg
    exact mul_le_mul (mul_le_mul p0.2 p1.2 (q 1) (Real.exp_pos _).le) p2.2 (q 2) (by positivity)

lemma swap_sticky (hAB : A ≤ B) (hi : IndepFun (fun ω => (N ω,W ω)) (fun ω => (M ω,U ω)) P)
    (hW : StickyNoise P N W) (hU : StickyNoise P M U) :
    StickyNoise P (fun ω => swapCounts Z A B (N ω) (M ω))
      (fun ω => swapNoise Z A B (W ω) (U ω)) := by
  have hNM : IndepFun N M P := hi.comp measurable_fst measurable_fst
  have hWU : IndepFun W U P := hi.comp measurable_snd measurable_snd
  have n1 : Measurable N := hW.clocks.1
  have m1 : Measurable M := hU.clocks.1
  refine ⟨swap_clocks hAB hW.clocks hU.clocks hNM,
    (swapNoise_measurable Z A B).comp (hW.measurable.prodMk hU.measurable),?_,?_,?_,
    fun i => ?_,fun i s t hst θ hθ => ?_⟩
  · -- the counts read N and M, the noise reads W and U
    have h4 : IndepFun (fun ω => (N ω,M ω)) (fun ω => (W ω,U ω)) P := by
      rw [indepFun_iff_map_prod_eq_prod_map_map (n1.prodMk m1).aemeasurable
        (hW.measurable.prodMk hU.measurable).aemeasurable]
      have a := (indepFun_iff_map_prod_eq_prod_map_map (n1.prodMk hW.measurable).aemeasurable
        (m1.prodMk hU.measurable).aemeasurable).mp hi
      have b := (indepFun_iff_map_prod_eq_prod_map_map n1.aemeasurable
        hW.measurable.aemeasurable).mp hW.indep
      have c := (indepFun_iff_map_prod_eq_prod_map_map m1.aemeasurable
        hU.measurable.aemeasurable).mp hU.indep
      have d := (indepFun_iff_map_prod_eq_prod_map_map n1.aemeasurable m1.aemeasurable).mp hNM
      have d' := (indepFun_iff_map_prod_eq_prod_map_map hW.measurable.aemeasurable
        hU.measurable.aemeasurable).mp hWU
      have := (Measure.isProbabilityMeasure_map_iff (μ := P)
        n1.aemeasurable).mpr inferInstance
      have := (Measure.isProbabilityMeasure_map_iff (μ := P)
        m1.aemeasurable).mpr inferInstance
      have := (Measure.isProbabilityMeasure_map_iff (μ := P)
        hW.measurable.aemeasurable).mpr inferInstance
      have := (Measure.isProbabilityMeasure_map_iff (μ := P)
        hU.measurable.aemeasurable).mpr inferInstance
      rw [b,c] at a
      rw [d,d']
      let σ : (Counts × Noise) × (Counts × Noise) → (Counts × Counts) × (Noise × Noise) :=
        fun p => ((p.1.1,p.2.1),(p.1.2,p.2.2))
      have hσ : Measurable σ := by fun_prop
      have q := congrArg (Measure.map σ) a
      rw [Measure.map_map hσ ((n1.prodMk hW.measurable).prodMk (m1.prodMk hU.measurable))] at q
      refine q.trans ?_
      exact (four_swap _ _ _ _).map_eq
    exact h4.comp (swapCounts_measurable Z A B) (swapNoise_measurable Z A B)
  · choose g hg e using swapNoise_site Z A B
    simp only [e]
    exact sites_indep (X := fun i ω => W ω i) (X' := fun i ω => U ω i)
      (fun i => (measurable_pi_apply i).comp hW.measurable)
      (fun i => (measurable_pi_apply i).comp hU.measurable) hW.sites hU.sites hWU hg
  · filter_upwards [hW.cadlag,hU.cadlag] with ω h1 h2 i
    exact swapNoise_cadlag hAB (h1 i) (h2 i)
  · by_cases hz : i ∈ Z
    · refine pieces_increments hAB (noise_value hW i) (noise_value hU i) (hW.increments i)
        (hU.increments i) (site_indep hWU i) fun s t _ => ae_of_all _ fun ω => ?_
      exact swapNoise_step hz hAB s t
    · simp only [swapNoise_out hz]
      exact hW.increments i
  · by_cases hz : i ∈ Z
    · have f (s t : Time) : Real.exp 1 / 2 * θ ^ 2 * ((t : ℝ) - s) =
          ((t : ℝ) - s) * (Real.exp 1 / 2 * θ ^ 2) := mul_comm _ _
      rw [f]
      exact swap_exp hAB hW hU hWU hz hst (fun s t h => f s t ▸ hW.exponential i s t h θ hθ)
        fun s t h => f s t ▸ hU.exponential i s t h θ hθ
    · simp only [swapNoise_out hz]
      exact hW.exponential i s t hst θ hθ

lemma swap_centred {v : ℝ} (hAB : A ≤ B)
    (hi : IndepFun (fun ω => (N ω,W ω)) (fun ω => (M ω,U ω)) P)
    (hW : CentredNoise v P N W) (hU : CentredNoise v P M U) :
    CentredNoise v P (fun ω => swapCounts Z A B (N ω) (M ω))
      (fun ω => swapNoise Z A B (W ω) (U ω)) := by
  have hWU : IndepFun W U P := hi.comp measurable_snd measurable_snd
  have key (i : ℤ) (hz : i ∈ Z) (s t : Time) (hst : s ≤ t) :
      MemLp (fun ω => swapNoise Z A B (W ω) (U ω) i t - swapNoise Z A B (W ω) (U ω) i s) 2 P ∧
      (∫ ω, (swapNoise Z A B (W ω) (U ω) i t - swapNoise Z A B (W ω) (U ω) i s) ∂P) = 0 ∧
      (∫ ω, (swapNoise Z A B (W ω) (U ω) i t - swapNoise Z A B (W ω) (U ω) i s) ^ 2 ∂P) =
        v * ((t : ℝ) - s) := by
    let D := piece A B (fun t ω => W ω i t) (fun t ω => U ω i t) s t
    have hD : iIndepFun D P := piece_three hAB (noise_value hW.toStickyNoise i)
      (noise_value hU.toStickyNoise i) (hW.increments i) (hU.increments i) (site_indep hWU i) hst
    have s0 := min_le_min_right A hst
    have s1 := clamp_mono A B hst
    have s2 := max_le_max_right B hst
    have sq (j : Fin 3) : MemLp (D j) 2 P := by
      fin_cases j
      · exact hW.square i _ _ s0
      · exact hU.square i _ _ s1
      · exact hW.square i _ _ s2
    have me (j : Fin 3) : ∫ ω, D j ω ∂P = 0 := by
      fin_cases j
      · exact hW.mean i _ _ s0
      · exact hU.mean i _ _ s1
      · exact hW.mean i _ _ s2
    have e : (fun ω => swapNoise Z A B (W ω) (U ω) i t - swapNoise Z A B (W ω) (U ω) i s) =
        ∑ j ∈ Finset.univ, D j := by
      funext ω
      rw [swapNoise_step hz hAB,Finset.sum_apply,Fin.sum_univ_three]
      rfl
    have hsum : MemLp (∑ j ∈ Finset.univ, D j) 2 P := memLp_finsetSum' _ fun j _ => sq j
    have hmean : ∫ ω, (∑ j ∈ Finset.univ, D j) ω ∂P = 0 := by
      simp only [Finset.sum_apply]
      rw [integral_finsetSum _ fun j _ => (sq j).integrable one_le_two]
      exact Finset.sum_eq_zero fun j _ => me j
    refine ⟨e ▸ hsum,by simpa only [← e] using hmean,?_⟩
    have hvar := IndepFun.variance_sum (s := Finset.univ) (fun j _ => sq j)
      fun j _ k _ hjk => hD.indepFun hjk
    have lhs := variance_of_integral_eq_zero hsum.aestronglyMeasurable.aemeasurable hmean
    have rhs : ∑ j, variance (D j) P = ∑ j, ∫ ω, D j ω ^ 2 ∂P := Finset.sum_congr rfl fun j _ =>
      variance_of_integral_eq_zero (sq j).aestronglyMeasurable.aemeasurable (me j)
    rw [Fin.sum_univ_three fun j => ∫ ω, D j ω ^ 2 ∂P] at rhs
    have tot := lhs.symm.trans (hvar.trans rhs)
    have v0 : ∫ ω, D 0 ω ^ 2 ∂P = _ := hW.second i _ _ s0
    have v1 : ∫ ω, D 1 ω ^ 2 ∂P = _ := hU.second i _ _ s1
    have v2 : ∫ ω, D 2 ω ^ 2 ∂P = _ := hW.second i _ _ s2
    rw [← cut_length hAB s t,mul_add,mul_add,← v0,← v1,← v2,← tot]
    exact integral_congr_ae (ae_of_all _ fun ω => congrArg (· ^ 2) (congrFun e ω))
  refine ⟨swap_sticky hAB hi hW.toStickyNoise hU.toStickyNoise,fun i s t hst => ?_,
    fun i s t hst => ?_,fun i s t hst => ?_,fun i s t hst θ => ?_⟩
  all_goals by_cases hz : i ∈ Z
  · exact (key i hz s t hst).1
  · simp only [swapNoise_out hz]
    exact hW.square i s t hst
  · exact (key i hz s t hst).2.1
  · simp only [swapNoise_out hz]
    exact hW.mean i s t hst
  · exact (key i hz s t hst).2.2
  · simp only [swapNoise_out hz]
    exact hW.second i s t hst
  · exact swap_exp hAB hW.toStickyNoise hU.toStickyNoise hWU hz hst
      (fun s t h => hW.moments i s t h θ) fun s t h => hU.moments i s t h θ
  · simp only [swapNoise_out hz]
    exact hW.moments i s t hst θ

end Law

/-- **Unit F0a, third statement.** -/
theorem boxSwap.{v} : BoxSwap.{v} := by
  intro Ω _ P _ N M W U hi Z A B hAB
  exact ⟨swap_sticky hAB hi,fun v => swap_centred hAB hi⟩

end TetrominoDeposition.Mix
