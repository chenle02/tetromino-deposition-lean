/-
Le Chen. Read independent source rows in chronological order. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.SplitTarget
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Filter

namespace TetrominoDeposition.Ring

variable {D E : Type} [DecidableEq D]

/-- Two occurrences of the same label read strictly increasing entries. -/
lemma earlier_lt (a : ℕ → D) {j k : ℕ} (hjk : j < k) (he : a j = a k) :
    earlier a j < earlier a k := by
  unfold earlier
  apply Finset.card_lt_card
  constructor
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
    exact ⟨hi.1.trans hjk, hi.2.trans he⟩
  · intro h
    have hj := h (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjk, he⟩)
    exact (Nat.lt_irrefl j) (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)

lemma readRow_injective (a : ℕ → D) :
    Injective (fun k => (a k, earlier a k)) := by
  intro j k h
  obtain ⟨he,hc⟩ := Prod.mk.inj h
  rcases lt_trichotomy j k with hlt|heq|hgt
  · exact ((earlier_lt a hlt he).ne hc).elim
  · exact heq
  · exact ((earlier_lt a hgt he.symm).ne hc.symm).elim

variable [MeasurableSpace D] [Countable D] [MeasurableSingletonClass D] [MeasurableSpace E]

lemma earlier_meas (k : ℕ) : Measurable (fun a : ℕ → D => earlier a k) := by
  simp only [earlier, Finset.card_filter]
  refine Finset.measurable_fun_sum (Finset.range k)
    (f := fun j (a : ℕ → D) => if a j = a k then (1 : ℕ) else 0) ?_
  intro j _
  exact Measurable.ite (measurableSet_eq_fun (measurable_pi_apply j) (measurable_pi_apply k))
    measurable_const measurable_const

lemma readRow_meas :
    Measurable (fun p : (ℕ → D) × (D × ℕ → E) => readRow p.1 p.2) := by
  have ev : Measurable (fun z : (D × ℕ → E) × (D × ℕ) => z.1 z.2) :=
    measurable_from_prod_countable_left fun i => measurable_pi_apply i
  refine Measurable.of_eval fun k => ?_
  exact ev.comp (measurable_snd.prodMk
    (((measurable_pi_apply k).prodMk (earlier_meas k)).comp measurable_fst))

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
  {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → S} {a : S → ℕ → D}
  {U : Ω → D × ℕ → E} {ν : Measure E} [IsProbabilityMeasure ν]

/-- For each input record the selected indices are distinct. The ordered
stream therefore has the same product law for every record, including
records in which some labels occur only finitely many times. -/
lemma readRow_law (hx : Measurable X) (ha : Measurable a) (hu : Measurable U)
    (hh : iIndepFun (fun i ω => U ω i) P) (hl : ∀ i, HasLaw (fun ω => U ω i) ν P)
    (hi : IndepFun X U P) :
    let W := fun ω => readRow (a (X ω)) (U ω)
    IID P ν W ∧ IndepFun X W P := by
  let W := fun ω => readRow (a (X ω)) (U ω)
  let Q := P.map X
  let R := Measure.infinitePi fun _ : D × ℕ => ν
  let V := Measure.infinitePi fun _ : ℕ => ν
  have : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff hx.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure R := by unfold R; infer_instance
  have : IsProbabilityMeasure V := by unfold V; infer_instance
  have lx : HasLaw X Q P := hasLaw_map hx.aemeasurable
  have lu : HasLaw U R P := hh.hasLaw_infinitePi hl hu.aemeasurable
  let g (x : S) := readRow (E := E) (a x)
  have mg : Measurable (uncurry g) :=
    (readRow_meas (D := D) (E := E)).comp ((ha.comp measurable_fst).prodMk measurable_snd)
  have hp : MeasurePreserving (fun p : S × (D × ℕ → E) => (p.1, g p.1 p.2))
      (Q.prod R) (Q.prod V) := by
    refine (MeasurePreserving.id Q).skew_product (g := g) mg ?_
    exact Eventually.of_forall fun x =>
      Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : D × ℕ => ν)
        (readRow_injective (a x))
  have lwx : HasLaw (fun ω => (X ω,W ω)) (Q.prod V) P :=
    hp.hasLaw.comp (hi.hasLaw_prod lx lu)
  have lw : HasLaw W V P :=
    (show MeasurePreserving Prod.snd (Q.prod V) V from measurePreserving_snd).hasLaw.comp lwx
  have lk (k : ℕ) : HasLaw (fun ω => W ω k) ν P :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ => ν) k).hasLaw.comp lw
  have mw : Measurable W := mg.comp (hx.prodMk hu)
  exact ⟨⟨mw, (iIndepFun_iff_hasLaw_Pi_infinitePi lk mw.aemeasurable).mpr lw, lk⟩,
    (indepFun_iff_hasLaw_prodMk_prod lx lw).mpr lwx⟩

end TetrominoDeposition.Ring
