/-
Le Chen. The bound given other information (`RedrawGiven`), and the
three theorems of the unit in one place. The failure of the test is not known to be
measurable. The box is therefore put into an independent copy, whose sigma-algebra is that of
the box alone; a section of a measurable hull of the failures is then an event of the box.
-/
module

public import TetrominoDeposition.Mix.LocalRoute
public import TetrominoDeposition.Mix.LocalNoJump
public import TetrominoDeposition.Mix.RedrawClosure

@[expose] public section
noncomputable section

open Function Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Mix

open Graphical (Counts Time good)

universe v

variable {A B : Time} {R : ℝ} {Y : Finset ℤ}

/-- Paths on which `RedrawLocal` applies, without a jump of the noise at the age A. -/
def NicePath (A : Time) (n : Counts) (w : Noise) : Prop :=
  good n ∧ (∀ i, IsCadlag (w i)) ∧ ∀ i, leftLim (w i) A = w i A

lemma NicePath.counts {n : Counts} {w : Noise} (h : NicePath A n w) (i : ℤ) :
    n i 0 = 0 ∧ Monotone (n i) ∧ IsCadlag (n i) :=
  ⟨(h.1.1 i).1,(h.1.1 i).2.1,(h.1.1 i).2.2.1⟩

/-- The box of a swap is the box of the second input. -/
lemma swap_same {Z : Set ℤ} (hAB : A ≤ B) {n m : Counts} {w u : Noise} (h : NicePath A n w)
    (h' : NicePath A m u) : SameInBox Z A B (swapCounts Z A B n m) m (swapNoise Z A B w u) u := by
  intro z hz
  refine ⟨fun t ht => ⟨?_,?_⟩,?_⟩
  · have h1 := swapCounts_cast hz hAB (h.counts z).2.1 (h'.counts z).2.1 t
    have h2 := swapCounts_cast hz hAB (h.counts z).2.1 (h'.counts z).2.1 A
    rw [clamp_mid ht.1 ht.2] at h1
    rw [clamp_mid le_rfl hAB] at h2
    omega
  · rw [swapNoise_in hz,swapNoise_in hz,clamp_mid ht.1 ht.2,clamp_mid le_rfl hAB]
    ring
  · have e : swapNoise Z A B w u z A = w z A := by
      rw [swapNoise_in hz,clamp_mid le_rfl hAB]
      ring
    have l : leftLim (swapNoise Z A B w u z) A = w z A := by
      rcases eq_or_ne A 0 with h0 | h0
      · rw [leftLim_eq_of_isBot fun t => h0 ▸ bot_le,e]
      have hA : 0 < A := pos_iff_ne_zero.mpr h0
      have ne : (𝓝[<] A).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,hA⟩
      refine leftLim_eq_of_tendsto ?_
      have t := left_tendsto (h.2.1 z) A
      rw [h.2.2 z] at t
      refine t.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [swapNoise_in hz,clamp_low hAB (le_of_lt hs)]
      ring
    rw [l,e,h'.2.2 z,sub_self,sub_self]

/-- An event of the box alone contains every failure and has the probability of the bound. The
second space carries only the sigma-algebra of the box. -/
lemma box_hull {S S' : Type v} [MeasurableSpace S] [MeasurableSpace S'] {μ : Measure S}
    [IsProbabilityMeasure μ] {κ : S → S'} (hκ : Measurable κ) {N : S → Counts} {W : S → Noise}
    {N' : S' → Counts} {W' : S' → Noise} (h : StickyNoise μ N W)
    (hp : ∀ s, NicePath A (N s) (W s)) (hp' : ∀ s, NicePath A (N' s) (W' s))
    (eN : ∀ s, N' (κ s) = N s) (eW : ∀ s, W' (κ s) = W s)
    (hbox : Measurable (boxInput N' W' (nearSites R Y) A B)) (hR : 1 ≤ R) (hAB : A ≤ B)
    (hT : (B : ℝ) - A ≤ 2 * R) :
    ∃ K : Set S', MeasurableSet K ∧ (∀ s, ¬ RedrawTest R A B Y (N' s) (W' s) → s ∈ K) ∧
      μ (κ ⁻¹' K) ≤ ENNReal.ofReal (3 * Y.card * Real.exp (-3 * R)) := by
  let Z := nearSites R Y
  let ν := μ.map κ
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hκ.aemeasurable).mpr inferInstance
  have hgκ : MeasurePreserving κ μ ν := ⟨hκ,rfl⟩
  have hg : MeasurePreserving (Prod.map id κ) (μ.prod μ) (μ.prod ν) :=
    (MeasurePreserving.id μ).prod hgκ
  let N₂ : S × S' → Counts := fun p => swapCounts Z A B (N p.1) (N' p.2)
  let W₂ : S × S' → Noise := fun p => swapNoise Z A B (W p.1) (W' p.2)
  have vN (z : ℤ) (t : Time) : Measurable fun s => N s z t :=
    (measurable_pi_apply t).comp ((measurable_pi_apply z).comp h.clocks.1)
  have vb (z : Z) (t : Time) : Measurable fun s => boxInput N' W' Z A B s z t :=
    (measurable_pi_apply t).comp ((measurable_pi_apply z).comp hbox)
  have mN : Measurable N₂ := by
    refine Measurable.of_eval fun z => Measurable.of_eval fun t => ?_
    by_cases hz : z ∈ Z
    · have e : (fun p : S × S' => N₂ p z t) = fun p => N p.1 z t +
          (boxInput N' W' Z A B p.2 ⟨z,hz⟩ t).1 - (N p.1 z (clampTime A B t) - N p.1 z A) :=
        funext fun p => swapCounts_in hz t
      rw [e]
      exact (((vN z t).comp measurable_fst).add
        ((vb ⟨z,hz⟩ t).comp measurable_snd).fst).sub
        (((vN z _).comp measurable_fst).sub ((vN z _).comp measurable_fst))
    · have e : (fun p : S × S' => N₂ p z t) = fun p => N p.1 z t :=
        funext fun p => congrFun (swapCounts_out hz) t
      rw [e]
      exact (vN z t).comp measurable_fst
  have mW : Measurable W₂ := by
    refine Measurable.of_eval fun z => Measurable.of_eval fun t => ?_
    by_cases hz : z ∈ Z
    · have e : (fun p : S × S' => W₂ p z t) = fun p => W p.1 z t +
          (boxInput N' W' Z A B p.2 ⟨z,hz⟩ t).2 - (W p.1 z (clampTime A B t) - W p.1 z A) :=
        funext fun p => swapNoise_in hz t
      rw [e]
      exact (((noise_value h z t).comp measurable_fst).add
        ((vb ⟨z,hz⟩ t).comp measurable_snd).snd).sub
        (((noise_value h z _).comp measurable_fst).sub ((noise_value h z _).comp measurable_fst))
    · have e : (fun p : S × S' => W₂ p z t) = fun p => W p.1 z t :=
        funext fun p => congrFun (swapNoise_out hz) t
      rw [e]
      exact (noise_value h z t).comp measurable_fst
  -- the swap is a noise, first on the product with the full second factor
  have pN : ∀ᵐ s ∂μ, ∀ i, N s i 0 = 0 ∧ Monotone (N s i) ∧ IsCadlag (N s i) :=
    ae_of_all _ fun s => (hp s).counts
  have pW : ∀ᵐ s ∂μ, ∀ i, IsCadlag (W s i) := ae_of_all _ fun s => (hp s).2.1
  have h1 := (sticky_through (measurePreserving_fst (μ := μ) (ν := μ)) h.clocks.1 h.measurable
    pN pW).mpr h
  have h2 := (sticky_through (measurePreserving_snd (μ := μ) (ν := μ)) h.clocks.1 h.measurable
    pN pW).mpr h
  have hi : IndepFun (fun p : S × S => (N p.1,W p.1)) (fun p : S × S => (N p.2,W p.2))
      (μ.prod μ) :=
    indepFun_prod (h.clocks.1.prodMk h.measurable) (h.clocks.1.prodMk h.measurable)
  have h3 := swap_sticky (Z := Z) hAB hi h1 h2
  have e3 : (fun p : S × S => swapCounts Z A B (N p.1) (N p.2)) =
      fun p => N₂ (Prod.map id κ p) := funext fun p => by simp [N₂,eN]
  have e4 : (fun p : S × S => swapNoise Z A B (W p.1) (W p.2)) =
      fun p => W₂ (Prod.map id κ p) := funext fun p => by simp [W₂,eW]
  rw [e3,e4] at h3
  have h4 : StickyNoise (μ.prod ν) N₂ W₂ := by
    refine (sticky_through hg mN mW (ae_of_all _ fun p i => ?_) (ae_of_all _ fun p i => ?_)).mp h3
    · have a := (hp p.1).counts i
      have b := (hp' p.2).counts i
      refine ⟨?_,swapCounts_mono hAB a.2.1 b.2.1,swapCounts_cadlag hAB a.2.2 b.2.2⟩
      by_cases hz : i ∈ Z
      · change swapCounts Z A B (N p.1) (N' p.2) i 0 = 0
        rw [swapCounts_in hz,clamp_low hAB zero_le,a.1]
        simp
      · exact (congrFun (swapCounts_out hz) 0).trans a.1
    · exact swapNoise_cadlag hAB ((hp p.1).2.1 i) ((hp' p.2).2.1 i)
  have b0 : 0 ≤ 3 * (Y.card : ℝ) * Real.exp (-3 * R) := by positivity
  have h5 : (μ.prod ν) {p | ¬ RedrawTest R A B Y (N₂ p) (W₂ p)} ≤
      ENNReal.ofReal (3 * Y.card * Real.exp (-3 * R)) :=
    (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) b0).mpr
      (redrawBound _ _ _ _ h4 R A B Y hR hAB hT)
  have h6 : (μ.prod ν) {p | ¬ good (N₂ p)} = 0 := (Graphical.depth_and_good h4.clocks).2
  let D := {p | ¬ RedrawTest R A B Y (N₂ p) (W₂ p)} ∪ {p | ¬ good (N₂ p)}
  let H := toMeasurable (μ.prod ν) D
  have mH : MeasurableSet H := measurableSet_toMeasurable _ _
  have hH : (μ.prod ν) H ≤ ENNReal.ofReal (3 * Y.card * Real.exp (-3 * R)) := by
    rw [measure_toMeasurable]
    refine (measure_union_le _ _).trans ?_
    rw [h6,add_zero]
    exact h5
  rw [Measure.prod_apply mH] at hH
  obtain ⟨s,hs⟩ := exists_le_lintegral (μ := μ)
    (measurable_measure_prodMk_left (ν := ν) mH).aemeasurable
  refine ⟨Prod.mk s ⁻¹' H,measurable_prodMk_left mH,fun s' hs' => ?_,?_⟩
  · refine subset_toMeasurable _ _ ?_
    by_contra hD
    simp only [D,mem_union,mem_ofPred_eq,not_or,not_not] at hD
    exact hs' ((redrawLocal R A B Y hR hAB _ _ _ _ hD.2 (hp' s').1
      (fun i => swapNoise_cadlag hAB ((hp s).2.1 i) ((hp' s').2.1 i)) (hp' s').2.1
      (swap_same hAB (hp s) (hp' s'))).mp hD.1)
  · rw [← hgκ.measure_preimage (measurable_prodMk_left mH).nullMeasurableSet] at hs
    exact hs.trans hH

lemma box_measurable {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Counts}
    {W : Ω → Noise} (h : StickyNoise P N W) (Z : Set ℤ) (A B : Time) :
    Measurable (boxInput N W Z A B) := by
  refine Measurable.of_eval fun z => Measurable.of_eval fun t => ?_
  have vN (t : Time) : Measurable fun ω => N ω z t :=
    (measurable_pi_apply t).comp ((measurable_pi_apply (z : ℤ)).comp h.clocks.1)
  exact ((vN _).sub (vN _)).prodMk ((noise_value h z _).sub (noise_value h z _))

/-- Up to a null set the failures lie in an event of the box, with the probability of the
bound. -/
lemma redraw_event {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} {W : Ω → Noise} (h : StickyNoise P N W) (hR : 1 ≤ R) (hAB : A ≤ B)
    (hT : (B : ℝ) - A ≤ 2 * R) :
    ∃ K₀ : Set (nearSites R Y → Time → ℕ × ℝ), MeasurableSet K₀ ∧
      (∀ᵐ ω ∂P, ¬ RedrawTest R A B Y (N ω) (W ω) →
        ω ∈ boxInput N W (nearSites R Y) A B ⁻¹' K₀) ∧
      P.real (boxInput N W (nearSites R Y) A B ⁻¹' K₀) ≤ 3 * Y.card * Real.exp (-3 * R) := by
  let box := boxInput N W (nearSites R Y) A B
  have nice : ∀ᵐ ω ∂P, NicePath A (N ω) (W ω) := by
    filter_upwards [(Graphical.depth_and_good h.clocks).2,h.cadlag,
      ae_all_iff.mpr fun i => sticky_left h i A] with ω h1 h2 h3
    exact ⟨h1,h2,h3⟩
  -- a measurable set of full measure on which every path is nice
  obtain ⟨C,hC,mC,zC⟩ := exists_measurable_superset_of_null (ae_iff.mp nice)
  let T := Cᶜ
  have mT : MeasurableSet T := mC.compl
  have aT : ∀ᵐ ω ∂P, ω ∈ T := by
    rw [ae_iff]
    simpa [T] using zC
  have pT (ω : T) : NicePath A (N ω) (W ω) := by
    by_contra hn
    exact ω.2 (hC hn)
  let μ : Measure T := P.comap Subtype.val
  have hv : MeasurePreserving (Subtype.val : T → Ω) μ P :=
    ⟨measurable_subtypeVal,(map_comap_subtypeVal mT P).trans
      (Measure.restrict_eq_self_of_ae_mem aT)⟩
  have : IsProbabilityMeasure μ := ⟨by
    rw [← preimage_univ (f := (Subtype.val : T → Ω)),
      hv.measure_preimage MeasurableSet.univ.nullMeasurableSet,measure_univ]⟩
  have hs := (sticky_through hv h.clocks.1 h.measurable
    (nice.mono fun ω hω => hω.counts) h.cadlag).mpr h
  have hb : Measurable box := box_measurable h _ A B
  let boxT : T → (nearSites R Y → Time → ℕ × ℝ) := fun ω => box ω
  have hbT : Measurable boxT := hb.comp measurable_subtypeVal
  -- the same set with the sigma-algebra of the box only
  obtain ⟨K,⟨K₀,mK₀,rfl⟩,sub,bound⟩ := @box_hull.{v} A B R Y T T _
    (MeasurableSpace.comap boxT inferInstance) μ _ id
    (measurable_id'' hbT.comap_le) (fun ω => N ω) (fun ω => W ω) (fun ω => N ω) (fun ω => W ω)
    hs pT pT (fun _ => rfl) (fun _ => rfl) (comap_measurable boxT) hR hAB hT
  have hK : P (box ⁻¹' K₀) ≤ ENNReal.ofReal (3 * Y.card * Real.exp (-3 * R)) := by
    rw [← hv.measure_preimage (hb mK₀).nullMeasurableSet]
    exact bound
  have b0 : 0 ≤ 3 * (Y.card : ℝ) * Real.exp (-3 * R) := by positivity
  refine ⟨K₀,mK₀,?_,(ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) b0).mp hK⟩
  filter_upwards [aT] with ω hω hE
  exact sub ⟨ω,hω⟩ hE

/-- **Unit F0a, second statement.** -/
theorem redrawGiven : RedrawGiven.{v} := by
  intro Ω mΩ P _ N W h R A B Y hR hAB hT F hF hi E hE
  obtain ⟨K₀,mK₀,sub,bound⟩ := @redraw_event.{v} A B R Y Ω mΩ P _ N W h hR hAB hT
  have hprod := (Indep_iff _ _ _).mp hi E _ hE ⟨K₀,mK₀,rfl⟩
  have hle : P (E ∩ {ω | ¬ RedrawTest R A B Y (N ω) (W ω)}) ≤
      P (E ∩ boxInput N W (nearSites R Y) A B ⁻¹' K₀) :=
    measure_mono_ae (sub.mono fun ω hω hE => ⟨hE.1,hω hE.2⟩)
  rw [hprod] at hle
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (measure_ne_top P E) (measure_ne_top P _)) hle
  rw [ENNReal.toReal_mul] at hreal
  exact hreal.trans (mul_le_mul_of_nonneg_left bound ENNReal.toReal_nonneg)

end TetrominoDeposition.Mix
