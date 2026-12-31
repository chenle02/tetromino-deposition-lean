/-
Le Chen. L:mix-a52. The film seen from another origin of time and space has
the same law, so a bound for one window and one centre holds for every translate.
-/
module

public import TetrominoDeposition.Mix.DiameterTarget
public import TetrominoDeposition.Exchange.CutsCarry
public import TetrominoDeposition.Shells.Diameter.Joint
import TetrominoDeposition.Shells.AxisShift.Closure
import TetrominoDeposition.Shells.LineInput.Closure
import TetrominoDeposition.Cell.ReadBack
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped NNReal

namespace TetrominoDeposition.Mix.Spread

open Ages (Diagram)
open Cell (AxisZ)
open Shells Shells.Diameter
open Graphical (Counts Clocks regular)
open Exchange (moveLayer moveLayer_before moveLayer_after)
open Exchange.Moments (Rel carry carry_across carry_site carry_reward carry_on)

/-! ### Lists and paths -/

section Paths

variable {X Y : AxisZ} {s a T b w u : ℝ} {d : ℤ} {m : ℕ} {l : Layout m} {r : Fin m → ℝ}
  {p : History} {c : Layer}

/-- The list seen from the site d. -/
def moved (d : ℤ) : Layout m → Layout m
  | .free site => .free fun k => site k - d
  | .pairs ends => .pairs fun k => ((ends k).1 - d, (ends k).2 - d)

lemma moved_back (d : ℤ) (l : Layout m) : moved (-d) (moved d l) = l := by
  cases l <;> simp [moved]

lemma moved_price {i y : ℤ} {x : ℝ} (h : l.price r i y x) :
    (moved d l).price r (i - d) (y - d) x := by
  cases l with
  | free site =>
    obtain ⟨r1, r2, ⟨k, hk, hr⟩, h2, h3⟩ := h
    exact ⟨r1, r2, ⟨k, congrArg (· - d) hk, hr⟩, h2, h3⟩
  | pairs ends =>
    obtain ⟨k, hk, hr⟩ := h
    exact ⟨k, congrArg (fun e : ℤ × ℤ => (e.1 - d, e.2 - d)) hk, hr⟩

lemma carry_slab (h : Rel s d X Y) (hp : slab a T X p) : slab (a + s) T Y (carry s d p) := by
  have := carry_across h hp
  rw [moveLayer_before, moveLayer_after] at this
  rw [slab, show a + s + T = a + T + s by ring]
  exact this

lemma carry_priced (h : Rel s d X Y) (hp : Scores (slab a T X) (l.price r) p u) :
    Scores (slab (a + s) T Y) ((moved d l).price r) (carry s d p) u := by
  obtain ⟨h1, x, h2, rfl⟩ := hp
  refine ⟨carry_slab h h1, x, ?_, by rw [carry_reward]⟩
  have e : (carry s d p).finish = p.finish - d := carry_site p.last
  rw [e]
  exact moved_price h2

lemma carry_top (h : Rel s d X Y) (hm : Maximum (slab a T X) (l.price r) ↑u) :
    Maximum (slab (a + s) T Y) ((moved d l).price r) ↑u := by
  obtain ⟨⟨q, hq⟩, hu⟩ := maximum_iff.mp hm
  refine maximum_iff.mpr ⟨⟨_, carry_priced h hq⟩, fun q x hx => ?_⟩
  have := carry_priced h.symm hx
  rw [moved_back, add_neg_cancel_right] at this
  exact hu _ _ this

lemma carry_near (h : Rel s d X Y) (hp : Contender (slab a T X) (l.price r) b p) :
    Contender (slab (a + s) T Y) ((moved d l).price r) b (carry s d p) := by
  obtain ⟨_, ⟨_, _, h1, h2, rfl⟩, h3⟩ := hp
  exact ⟨_, ⟨_, _, carry_top h h1, carry_priced h h2, rfl⟩, h3⟩

lemma carry_hits {r : (Fin m → ℝ) × ℝ} (h : Rel s d X Y) (hp : Hits a T b l r X) :
    Hits (a + s) T b (moved d l) r Y := by
  obtain ⟨z, h1, h2⟩ := hp
  exact ⟨z, carry_top h h1, h2⟩

lemma carry_wide_at (h : Rel s d X Y) (hp : WideAt a T b w c l r X) :
    WideAt (a + s) T b w (moveLayer s c) (moved d l) r Y := by
  obtain ⟨p, q, h1, h2, h3, h4, h5⟩ := hp
  refine ⟨_, _, carry_near h h1, carry_near h h2, carry_on h3, carry_on h4, ?_⟩
  rw [carry_site, carry_site]
  push_cast
  rwa [sub_sub_sub_cancel_right]

lemma carry_wide (h : Rel s d X Y) (hp : Wide a T b w l r X) :
    Wide (a + s) T b w (moved d l) r Y := by
  obtain ⟨c, hc⟩ := hp
  exact ⟨_, carry_wide_at h hc⟩

end Paths

/-! ### Clocks with a given law -/

section Laws

variable {Ω Ω' E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace E]
  {P : Measure Ω} {Q : Measure Ω'} {f : Ω → E} {g : Ω' → E}

lemma indep_transfer {ι : Type*} {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
    {F : ∀ i, E → β i} (hF : ∀ i, Measurable (F i)) (hf : Measurable f) (hg : Measurable g)
    (e : Q.map g = P.map f) (h : iIndepFun (fun i ω => F i (f ω)) P) :
    iIndepFun (fun i ω => F i (g ω)) Q := by
  have key (A : Set E) (hA : MeasurableSet A) : Q (g ⁻¹' A) = P (f ⁻¹' A) := by
    rw [← Measure.map_apply hg hA, e, Measure.map_apply hf hA]
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at h ⊢
  intro I A hA
  have hp : ∀ i ∈ I, MeasurableSet (F i ⁻¹' A i) := fun i hi => hF i (hA i hi)
  have h1 := h I hA
  have e1 := key (⋂ i ∈ I, F i ⁻¹' A i) (Finset.measurableSet_biInter I hp)
  simp only [preimage_iInter] at e1
  refine e1.trans (h1.trans (Finset.prod_congr rfl fun i hi => (key _ (hp i hi)).symm))

/-- Counts with the law of clocks, almost surely regular, are clocks. -/
lemma clocks_transfer {N : Ω → Counts} {N' : Ω' → Counts} (h : Clocks P N) (hm : Measurable N')
    (hr : ∀ᵐ ω ∂Q, regular (N' ω)) (e : Q.map N' = P.map N) : Clocks Q N' := by
  obtain ⟨h1, -, h3, h4, h5⟩ := h
  have ev (a : ℤ) (t : ℝ≥0) : Measurable fun n : Counts => n a t :=
    (measurable_pi_apply t).comp (measurable_pi_apply a)
  refine ⟨hm, hr.mono fun ω h a => ⟨(h a).1, (h a).2.1, (h a).2.2.1⟩,
    indep_transfer (F := fun a (n : Counts) => n a) (fun a => measurable_pi_apply a) h1 hm e h3,
    fun a n t ht => ?_, fun a s t hst => ⟨?_, ?_⟩⟩
  · exact indep_transfer (F := fun (i : Fin n) (c : Counts) => c a (t i.succ) - c a (t i.castSucc))
      (fun i => (ev a _).sub (ev a _)) h1 hm e (h4 a n t ht)
  · exact (((ev a t).sub (ev a s)).comp hm).aemeasurable
  · have hd : Measurable fun c : Counts => c a t - c a s := (ev a t).sub (ev a s)
    have h6 := (h5 a s t hst).map_eq
    change Q.map ((fun c : Counts => c a t - c a s) ∘ N') = _
    rw [← Measure.map_map hd hm, e, Measure.map_map hd h1]
    exact h6

end Laws

/-! ### The film from another origin -/

section Film

variable {S : Type*} [MeasurableSpace S] (X : Diagram S)

lemma film_meas : Measurable (film X) :=
  (Cell.stored_meas X.clocks).prodMap (Cell.stored_meas X.clocks)

instance filmLaw_prob : IsProbabilityMeasure (filmLaw X) :=
  have := X.prob
  (Measure.isProbabilityMeasure_map_iff (film_meas X).aemeasurable).mpr inferInstance

lemma film_support : ∀ᵐ w ∂X.law.prod X.law, RegularAxis (film X w) ∧ FiniteSearch (film X w) :=
  have := X.prob
  LineInput.stored_pair X.clocks

/-- An axis with the law of the film has finite searches. -/
lemma search_of_law {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {Y : Ω → AxisZ} (hY : MeasurePreserving Y Q (filmLaw X)) (hr : ∀ᵐ ω ∂Q, RegularAxis (Y ω)) :
    ∀ᵐ ω ∂Q, FiniteSearch (Y ω) := by
  have := X.prob
  have hN : X.law.map (fun ω => Cell.readCounts (Cell.stored X.N X.B ω)) = X.law.map X.N :=
    Measure.map_congr ((Graphical.regular_ae X.clocks.1).mono fun ω h =>
      Cell.readCounts_store h _)
  have hs := Cell.stored_meas X.clocks
  have hc := Cell.readCounts_meas
  have hcs : Measurable fun ω => Cell.readCounts (Cell.stored X.N X.B ω) := hc.comp hs
  have e₁ : Q.map (fun ω => Cell.readCounts (Y ω).1) = X.law.map X.N := by
    have : (fun ω => Cell.readCounts (Y ω).1) = (Cell.readCounts ∘ Prod.fst) ∘ Y := rfl
    rw [this, ← Measure.map_map (hc.comp measurable_fst) hY.measurable, hY.map_eq, filmLaw,
      Measure.map_map (hc.comp measurable_fst) (film_meas X), ← hN]
    change (X.law.prod X.law).map ((fun ω => Cell.readCounts (Cell.stored X.N X.B ω)) ∘ Prod.fst)
      = _
    rw [← Measure.map_map hcs measurable_fst, measurePreserving_fst.map_eq]
  have e₂ : Q.map (fun ω => Cell.readCounts (Y ω).2) = X.law.map X.N := by
    have : (fun ω => Cell.readCounts (Y ω).2) = (Cell.readCounts ∘ Prod.snd) ∘ Y := rfl
    rw [this, ← Measure.map_map (hc.comp measurable_snd) hY.measurable, hY.map_eq, filmLaw,
      Measure.map_map (hc.comp measurable_snd) (film_meas X), ← hN]
    change (X.law.prod X.law).map ((fun ω => Cell.readCounts (Cell.stored X.N X.B ω)) ∘ Prod.snd)
      = _
    rw [← Measure.map_map hcs measurable_snd, measurePreserving_snd.map_eq]
  have c₁ : Clocks Q fun ω => Cell.readCounts (Y ω).1 := by
    refine clocks_transfer X.clocks.1 (hc.comp (measurable_fst.comp hY.measurable)) ?_ e₁
    filter_upwards [hr] with ω ⟨n, m, k, l, hn, _, h⟩
    rw [h]
    change regular (Cell.readCounts (Cell.storeField (Cell.fieldOf n k)))
    rwa [Cell.readCounts_store hn]
  have c₂ : Clocks Q fun ω => Cell.readCounts (Y ω).2 := by
    refine clocks_transfer X.clocks.1 (hc.comp (measurable_snd.comp hY.measurable)) ?_ e₂
    filter_upwards [hr] with ω ⟨n, m, k, l, _, hm, h⟩
    rw [h]
    change regular (Cell.readCounts (Cell.storeField (Cell.fieldOf m l)))
    rwa [Cell.readCounts_store hm]
  filter_upwards [hr, (Cell.twoSearches.2 Ω Q _ c₁).2, (Cell.twoSearches.2 Ω Q _ c₂).2]
    with ω ⟨n, m, k, l, hn, hm, h⟩ ⟨_, d₁, _⟩ ⟨_, d₂, _⟩
  rw [h] at d₁ d₂ ⊢
  change Cell.exactDepth (Cell.readCounts (Cell.storeField (Cell.fieldOf n k))) at d₁
  change Cell.exactDepth (Cell.readCounts (Cell.storeField (Cell.fieldOf m l))) at d₂
  rw [Cell.readCounts_store hn] at d₁
  rw [Cell.readCounts_store hm] at d₂
  exact LineInput.finite_pair hn hm d₁ d₂

/-- **The shift.** The film seen from the origin (-s, d) has the law of the film. -/
theorem film_shifted (s : ℝ) (d : ℤ) : ∃ Y : S × S → AxisZ,
    MeasurePreserving Y (X.law.prod X.law) (filmLaw X) ∧
      ∀ᵐ w ∂X.law.prod X.law,
        RegularAxis (Y w) ∧ FiniteSearch (Y w) ∧ Rel s d (film X w) (Y w) := by
  have := X.prob
  obtain ⟨C, -, hC, hP⟩ := axisShift
  obtain ⟨h1, h2⟩ := hP X.α S X.law X.N X.B X.clocks (-s) d
  have hs := Cell.stored_meas X.clocks
  have hf : MeasurePreserving (Cell.stored X.N X.B) X.law (X.law.map (Cell.stored X.N X.B)) :=
    ⟨hs, rfl⟩
  have : IsProbabilityMeasure (X.law.map (Cell.stored X.N X.B)) :=
    (Measure.isProbabilityMeasure_map_iff hs.aemeasurable).mpr inferInstance
  have e : filmLaw X = (X.law.map (Cell.stored X.N X.B)).prod (X.law.map (Cell.stored X.N X.B)) :=
    (hf.prod hf).map_eq
  have hY : MeasurePreserving (fun w => C (-s) d (film X w)) (X.law.prod X.law) (filmLaw X) := by
    rw [e]
    exact h1.comp (hf.prod hf)
  have hr : ∀ᵐ w ∂X.law.prod X.law, RegularAxis (C (-s) d (film X w)) :=
    (film_support X).mono fun w hw => (hC _ _ _ hw.1).1
  refine ⟨_, hY, ?_⟩
  filter_upwards [hr, search_of_law X hY hr, h2] with w a1 a2 a3
  refine ⟨a1, a2, fun t i e => ?_⟩
  have := a3 (t + s) i e
  rw [add_neg_cancel_right] at this
  exact this

/-- A bound for the shifted event gives the bound for the event. -/
theorem uniform_shift {R : Type} [MeasurableSpace R] {E E' : R → AxisZ → Prop} {c s : ℝ} {d : ℤ}
    (hE : Joint E) (hc : 0 ≤ c) (h : ∀ r Y Y', Rel s d Y Y' → E r Y → E' r Y')
    (hu : Uniform (filmLaw X) c E') : Uniform (filmLaw X) c E := by
  have := X.prob
  obtain ⟨A, hA, ha⟩ := hE
  obtain ⟨A', hA', ha', hb, -⟩ := hu
  obtain ⟨Y, hY, hw⟩ := film_shifted X s d
  have key (r : R) : (filmLaw X).real {Z | (r, Z) ∈ A} ≤ c := by
    refine le_trans ?_ (hb r)
    have m₁ : MeasurableSet {Z | (r, Z) ∈ A} := hA.preimage measurable_prodMk_left
    have m₂ : MeasurableSet {Z | (r, Z) ∈ A'} := hA'.preimage measurable_prodMk_left
    refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
    rw [← hY.measure_preimage m₂.nullMeasurableSet, filmLaw, Measure.map_apply (film_meas X) m₁]
    refine measure_mono_ae ?_
    filter_upwards [film_support X, hw] with w h1 h2 h3
    exact (ha' _ h2.1 h2.2.1 r).mpr (h r _ _ h2.2.2 ((ha _ h1.1 h1.2 r).mp h3))
  exact ⟨A, hA, ha, key, fun ν _ => joint_product hA hc key ν⟩

end Film

end TetrominoDeposition.Mix.Spread
