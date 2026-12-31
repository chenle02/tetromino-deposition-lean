/-
Le Chen. The join J2. The bad set at one cut: too many radii at which the original
system, or the system filled in the box of that radius, is likely to fail the tests of S1.
Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.OptionsFilledCount
public import TetrominoDeposition.Exchange.OptionsFilmGood

@[expose] public section
noncomputable section

open MeasureTheory Filter

namespace TetrominoDeposition.Exchange

open Cell (Copies AxisZ)
open Shells
open Shells.Variables

/-- At the radius j the system X passes the tests with a random partner, and so does the filled
system under the fresh clocks, each with failure at most p. -/
def Likely (μ : Measure AxisZ) (U : Readers) (r Z D p lo hi : ℝ) (F : Set ℤ) (j : ℕ)
    (X : AxisZ) : Prop :=
  μ.real {Y | (X,Y) ∉ good U r Z D j} ≤ p ∧
    (μ.prod μ).real {w | (fillBox lo hi F X w.1,w.2) ∉ good U r Z D j} ≤ p

open scoped Classical in
/-- More than a fraction η of the radii in R is not `Likely`. -/
def BadCut (μ : Measure AxisZ) (U : Readers) (r Z D p η : ℝ) (lo hi : ℕ → ℝ) (F : ℕ → Set ℤ)
    (R : Finset ℕ) : Set AxisZ :=
  {X | η * (R.card : ℝ) <
    ((R.filter fun j => ¬ Likely μ U r Z D p (lo j) (hi j) (F j) j X).card : ℝ)}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Graphical.Counts} {B : Ω → Cell.Bits}

theorem badCut_small (h : MarkedClocks α P N B) {b : ℝ → ℝ} {U : Readers} {r d e : ℝ}
    (hr : 0 < r) (hd : 0 < d) (hde : d < e) :
    let Q := P.map (Cell.stored N B)
    let μ := Q.prod Q
    LocalTests b (μ.prod μ) U → Exponential (μ.prod μ) U → Frequency (μ.prod μ) U r d e →
    ∀ p η J : ℝ, 0 < p → 0 < η → 0 < J → ∃ Z₀ K : ℝ, 1 ≤ Z₀ ∧ 0 < K ∧ ∀ᶠ n : ℝ in atTop,
      ∀ Z, Z₀ ≤ Z → ∀ D, 1 ≤ D → ∀ (lo hi : ℕ → ℝ) (F : ℕ → Set ℤ),
        μ.real (BadCut μ U r Z D p η lo hi F (indices d e n)) ≤ K * n ^ (-J) := by
  classical
  intro Q μ hl he hf p η J hp hη hJ
  have : IsProbabilityMeasure Q := stored_probability h
  obtain ⟨Z₁,K₁,hZ₁,hK₁,h1⟩ := hf (p*(η/2)/2) J (by positivity) hJ
  obtain ⟨Z₂,K₂,-,hK₂,h2⟩ := filled_fresh h hr hd hde hl he p (η/2) J hp (by positivity) hJ
  refine ⟨max Z₁ Z₂,2/(p*(η/2))*K₁+K₂,hZ₁.trans (le_max_left _ _),by positivity,?_⟩
  filter_upwards [h1,h2] with n h1 h2 Z hZ D hD lo hi F
  let R := indices d e n
  let a (X : AxisZ) := R.filter fun j => p < μ.real {Y | (X,Y) ∉ good U r Z D j}
  let c (X : AxisZ) := R.filter fun j => p < (μ.prod μ).real
    {w | (fillBox (lo j) (hi j) (F j) X w.1,w.2) ∉ good U r Z D j}
  have hs : BadCut μ U r Z D p η lo hi F R ⊆
      {X | η/2 * (R.card:ℝ) < ((a X).card : ℝ)} ∪ {X | η/2 * (R.card:ℝ) < ((c X).card : ℝ)} := by
    intro X hX
    by_contra hn
    simp only [Set.mem_union,Set.mem_ofPred_eq,not_or,not_lt] at hn
    have hu : (R.filter fun j => ¬ Likely μ U r Z D p (lo j) (hi j) (F j) j X) ⊆ a X ∪ c X := by
      intro j hj
      obtain ⟨hR,hb⟩ := Finset.mem_filter.mp hj
      rw [Likely,not_and_or,not_le,not_le] at hb
      exact Finset.mem_union.mpr (hb.imp (fun k => Finset.mem_filter.mpr ⟨hR,k⟩)
        fun k => Finset.mem_filter.mpr ⟨hR,k⟩)
    have hc : ((R.filter fun j => ¬ Likely μ U r Z D p (lo j) (hi j) (F j) j X).card : ℝ) ≤
        (a X).card + (c X).card := by
      exact_mod_cast (Finset.card_le_card hu).trans (Finset.card_union_le _ _)
    have hX' : η * (R.card:ℝ) <
        ((R.filter fun j => ¬ Likely μ U r Z D p (lo j) (hi j) (F j) j X).card : ℝ) := by
      unfold BadCut at hX
      rw [Set.mem_ofPred_eq] at hX
      convert hX
    linarith [hn.1,hn.2]
  have ha : μ.real {X | η/2 * (R.card:ℝ) < ((a X).card : ℝ)} ≤ 2/(p*(η/2))*(K₁*n^(-J)) := by
    have hg := freshCountSupply AxisZ AxisZ μ μ R (fun j => (good U r Z D j)ᶜ)
      (fun j => (hl.split D hD r Z 1 j).2.2.2.1.compl) p (η/2) hp (by positivity)
    refine le_trans (le_of_eq ?_) (hg.trans (mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_)
      (h1 Z ((le_max_left _ _).trans hZ) D hD).2) (by positivity)))
    · congr!
    · unfold excess
      congr!
  have hb : μ.real {X | η/2 * (R.card:ℝ) < ((c X).card : ℝ)} ≤ K₂*n^(-J) := by
    refine le_trans (le_of_eq ?_) (h2 Z ((le_max_right _ _).trans hZ) D hD lo hi F)
    congr!
  calc _ ≤ _ := measureReal_mono hs
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ _ := add_le_add ha hb
    _ = _ := by ring

/-- A property that holds almost surely and a measurable test, read through a map which keeps the
law. The test fails with probability at most p. -/
lemma fails_with {E A : Type*} [MeasurableSpace E] [MeasurableSpace A] {κ : Measure E}
    {μ : Measure A} {f : E → A} (hf : MeasurePreserving f κ μ) {S : Set A} (hS : MeasurableSet S)
    {p : ℝ} (h : μ.real {y | y ∉ S} ≤ p) {H : E → Prop} (hH : ∀ᵐ u ∂κ, H u) :
    κ.real {u | ¬ (H u ∧ f u ∈ S)} ≤ p := by
  have e : κ.real (f ⁻¹' Sᶜ) = μ.real Sᶜ :=
    congrArg ENNReal.toReal (hf.measure_preimage hS.compl.nullMeasurableSet)
  refine le_trans (le_of_eq ((measureReal_congr ?_).trans e)) h
  refine Filter.eventuallyEqSet_iff.mpr ?_
  filter_upwards [hH] with u hu
  exact not_congr (and_iff_right hu)

lemma holds_somewhere {E : Type*} [MeasurableSpace E] {κ : Measure E} [IsProbabilityMeasure κ]
    {H : E → Prop} {p : ℝ} (h : κ.real {u | ¬ H u} ≤ p) (hp : p < 1) : ∃ u, H u := by
  by_contra hc
  push Not at hc
  have hu : {u | ¬ H u} = Set.univ := Set.eq_univ_of_forall hc
  rw [hu,probReal_univ] at h
  linarith

open Cell.Chord (Film frames flags)

lemma fillBox_meas (lo hi : ℝ) (F : Set ℤ) :
    Measurable fun q : AxisZ × AxisZ => fillBox lo hi F q.1 q.2 :=
  ((measurable_fst.comp ((Selected.patchChain_meas (boxCuts lo hi F)).comp
      ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)))).prodMk
    (measurable_fst.comp ((Selected.patchChain_meas (boxCuts (-hi) (-lo) F)).comp
      ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)))))

/-- On films, for an original x with the two conclusions of `film_good`: at a `Likely` radius some
partner is good for x, and new clocks fail with probability at most p. G is the good set of S1. -/
theorem likely_film {ρ : Measure Film} [IsProbabilityMeasure ρ]
    (hρ : MarkedClocks α ρ frames flags) {U : Readers} {r Z D p lo hi : ℝ} {F : Set ℤ} {j : ℕ}
    (hU : MeasurableSet (good U r Z D j)) (hp : p < 1) {G : Set Copies} {x : Film × Film}
    (h1 : ∀ᵐ z ∂ρ.prod ρ, (axis x,axis z) ∈ G)
    (h2 : ∀ᵐ u ∂(ρ.prod ρ).prod (ρ.prod ρ),
      (fillBox lo hi F (axis x) (axis u.1),axis u.2) ∈ G)
    (hL : Likely ((ρ.map half).prod (ρ.map half)) U r Z D p lo hi F j (axis x)) :
    (∃ z, (axis x,axis z) ∈ G ∧ (axis x,axis z) ∈ good U r Z D j) ∧
      ((ρ.prod ρ).prod (ρ.prod ρ)).real {u |
        ¬ ((fillBox lo hi F (axis x) (axis u.1),axis u.2) ∈ G ∧
          (fillBox lo hi F (axis x) (axis u.1),axis u.2) ∈ good U r Z D j)} ≤ p := by
  have : IsProbabilityMeasure (ρ.map half) := stored_probability hρ
  have hh : MeasurePreserving half ρ (ρ.map half) := ⟨Cell.stored_meas hρ,rfl⟩
  have ha : MeasurePreserving axis (ρ.prod ρ) ((ρ.map half).prod (ρ.map half)) := hh.prod hh
  have m1 : MeasurableSet {Y | (axis x,Y) ∈ good U r Z D j} := measurable_prodMk_left hU
  have mf : Measurable fun w : AxisZ × AxisZ => (fillBox lo hi F (axis x) w.1,w.2) :=
    ((fillBox_meas lo hi F).comp (measurable_const.prodMk measurable_fst)).prodMk measurable_snd
  have k1 := fails_with ha m1 hL.1 h1
  have k2 := fails_with (κ := (ρ.prod ρ).prod (ρ.prod ρ)) (ha.prod ha) (mf hU) hL.2 h2
  refine ⟨holds_somewhere k1 hp,?_⟩
  exact k2

/-- A set read through a map which keeps the law is no larger. The set need not be measurable. -/
lemma preimage_le {E A : Type*} [MeasurableSpace E] [MeasurableSpace A] {κ : Measure E}
    {μ : Measure A} {f : E → A} (hf : MeasurePreserving f κ μ) (T : Set A) :
    κ (f ⁻¹' T) ≤ μ T := by
  calc _ ≤ κ (f ⁻¹' toMeasurable μ T) := measure_mono (Set.preimage_mono (subset_toMeasurable _ _))
    _ = μ T := by
      rw [hf.measure_preimage (measurableSet_toMeasurable _ _).nullMeasurableSet,
        measure_toMeasurable]

/-- The bad set of m families of boxes, on films. Each family is a function of the radius, fixed
before the clocks; the families may depend on the rounded cut, never on the witnesses. -/
theorem badCut_films {ρ : Measure Film} [IsProbabilityMeasure ρ]
    (hρ : MarkedClocks α ρ frames flags) {b : ℝ → ℝ} {U : Readers} {r d e : ℝ}
    (hr : 0 < r) (hd : 0 < d) (hde : d < e) :
    let μ := (ρ.map half).prod (ρ.map half)
    LocalTests b (μ.prod μ) U → Exponential (μ.prod μ) U → Frequency (μ.prod μ) U r d e →
    ∀ (m : ℕ) (p η J : ℝ), 0 < p → 0 < η → 0 < J → ∃ Z₀ K : ℝ, 1 ≤ Z₀ ∧ 0 ≤ K ∧
      ∀ᶠ n : ℝ in atTop, ∀ Z, Z₀ ≤ Z → ∀ D, 1 ≤ D →
        ∀ (lo hi : Fin m → ℕ → ℝ) (F : Fin m → ℕ → Set ℤ),
          (ρ.prod ρ) (⋃ i, axis ⁻¹' BadCut μ U r Z D p η (lo i) (hi i) (F i) (indices d e n)) ≤
            ENNReal.ofReal (K * n ^ (-J)) := by
  intro μ hl he hf m p η J hp hη hJ
  have : IsProbabilityMeasure (ρ.map half) := stored_probability hρ
  have hh : MeasurePreserving half ρ (ρ.map half) := ⟨Cell.stored_meas hρ,rfl⟩
  have ha : MeasurePreserving axis (ρ.prod ρ) μ := hh.prod hh
  obtain ⟨Z₀,K,hZ,hK,hn⟩ := badCut_small hρ hr hd hde hl he hf p η J hp hη hJ
  refine ⟨Z₀,m*K,hZ,by positivity,?_⟩
  filter_upwards [hn] with n hn Z hz D hD lo hi F
  have hb (i : Fin m) : (ρ.prod ρ)
      (axis ⁻¹' BadCut μ U r Z D p η (lo i) (hi i) (F i) (indices d e n)) ≤
        ENNReal.ofReal (K * n ^ (-J)) :=
    (preimage_le ha _).trans ((ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _)
      (measureReal_nonneg.trans (hn Z hz D hD (lo i) (hi i) (F i)))).mpr
        (hn Z hz D hD (lo i) (hi i) (F i)))
  refine (measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_sum fun i _ => hb i).trans ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_assoc,
    ENNReal.ofReal_mul (Nat.cast_nonneg m),ENNReal.ofReal_natCast]

end TetrominoDeposition.Exchange
