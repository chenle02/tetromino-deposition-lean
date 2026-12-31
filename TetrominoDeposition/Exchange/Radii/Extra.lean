/-
Le Chen. Two clauses of `Ordered.Matching` from X10. The test G of X10, read about the
cuts, less any null set, is the event `extra`: so the statements that hold almost everywhere
can be used at every point that passes it. The output has a density at every pair of cuts.
Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.Radii.Trust

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set

namespace TetrominoDeposition.Exchange.Radii

open Shells
open Cell (AxisZ Horizon)
open Graphical (Counts)
open Match (SameStrips)

/-- A property of full measure holds on a measurable set of full measure. -/
lemma conull_meas {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : Ω → Prop}
    (h : ∀ᵐ x ∂P, p x) : ∃ Z : Set Ω, MeasurableSet Z ∧ (∀ᵐ x ∂P, x ∈ Z) ∧ ∀ x ∈ Z, p x := by
  obtain ⟨t, h1, h2, h3⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  refine ⟨tᶜ, h2.compl, measure_eq_zero_iff_ae_notMem.mp h3, fun x hx => ?_⟩
  by_contra hn
  exact hx (h1 hn)

variable {α : unitInterval} {μ : Measure Clock} [IsProbabilityMeasure μ]
  {N : Clock → Counts} {B : Clock → Cell.Bits} {C : ℝ → ℤ → AxisZ → AxisZ} {A : ℝ}
  {τ : Measure Cut}

/-- The test G about the cuts fails, or the point is in the null set. -/
def missed (hC : Translates C) (A : ℝ) (G : Set (Clock × Clock)) (Z : Set Pairs) : Set Pairs :=
  ({z | lens hC A z.1 z.2 ∈ G} ∩ Z)ᶜ

/-- The clause `extra`. -/
theorem extra_clause [IsProbabilityMeasure τ] (hP : ParitySupply) (Rd : Reads α μ N B)
    (hC : Translates C)
    (hm : Measurable (fun w : ℝ × ℤ × AxisZ => C w.1 w.2.1 w.2.2)) {m : ℕ}
    {l : Fin m → ℕ} (hl : StrictAnti l) {G : Fin m → Set (Clock × Clock)}
    (hG : ∀ i, MeasurableSet (G i))
    (hr : ∀ i X Y, SameStrips (Variables.radius (l i)) X Y → (X ∈ G i ↔ Y ∈ G i)) {ε : ℝ}
    (hε : ∀ i, 1 - ε^200 ≤ (μ.prod μ).real (G i)) {Z : Fin m → Set Pairs}
    (hZ : ∀ i, MeasurableSet (Z i)) (hZ' : ∀ i, ∀ᵐ z ∂Ordered.jointLaw τ μ, z ∈ Z i) :
    Ordered.CutTest (τ.prod τ) (μ.prod μ) ε fun i => missed hC A (G i) (Z i) := by
  have mE (i : Fin m) : MeasurableSet (missed hC A (G i) (Z i)) :=
    (((lens_meas hC hm (A := A)) (hG i)).inter (hZ i)).compl
  refine ⟨mE, ?_⟩
  filter_upwards [ae_all_iff.2 fun i => Measure.ae_ae_of_ae_prod (hZ' i)] with o ho
  have hv := lens_law (A := A) Rd hC hm o
  have key (i : Fin m) : ∀ᵐ X ∂μ.prod μ,
      X ∈ Prod.mk o ⁻¹' missed hC A (G i) (Z i) ↔ lens hC A o X ∈ (G i)ᶜ := by
    filter_upwards [ho i] with X hX
    exact not_congr ⟨fun h => h.1, fun h => ⟨h, hX⟩⟩
  refine ⟨fun i => ?_, fun e => ?_⟩
  · have h1 : (μ.prod μ) (Prod.mk o ⁻¹' missed hC A (G i) (Z i)) = (μ.prod μ) (G i)ᶜ := by
      rw [← hv.measure_preimage (hG i).compl.nullMeasurableSet]
      exact measure_congr ((key i).mono fun x hx => hx)
    rw [measureReal_def, h1, ← measureReal_def, probReal_compl_eq_one_sub (hG i)]
    linarith [hε i]
  · have hi := hP α μ N B Rd m l (fun i => (G i)ᶜ) hl (fun i => (hG i).compl)
      (fun i X Y hs => not_congr (hr i X Y hs)) e
    refine indep_carry hv (fun i => ?_) (fun i => ?_) (fun i => ?_) hi
    · split_ifs
      exacts [(hG i).compl, MeasurableSet.empty]
    · split_ifs
      exacts [measurable_prodMk_left (mE i), MeasurableSet.empty]
    · filter_upwards [key i] with X hX
      split_ifs
      · exact hX
      · exact Iff.rfl

variable {G : Set Pairs} {swap : Horizon → Pairs → Pairs}
  {fill : Horizon → Pairs → Clock × Clock → Pairs} {R : Type} [MeasurableSpace R]
  {ρ : Measure R} [IsProbabilityMeasure ρ] {c : Clock × Clock → R → Clock × Clock}
  {b b' : Horizon}

/-- The clause `density`, at every pair of cuts. -/
theorem density_clause (Rd : Reads α μ N B) (hC : Translates C)
    (hm : Measurable (fun w : ℝ × ℤ × AxisZ => C w.1 w.2.1 w.2.2))
    (op : Operations C A G swap fill) (hc : Measurable (uncurry c)) {K : ENNReal}
    (hK : ((μ.prod μ).prod ρ).map (uncurry c) ≤ K • μ.prod μ) {T : Set Pairs}
    (hT : MeasurableSet T) (o : Cut × Cut) :
    ((μ.prod μ).prod ρ).map (fun z : (Clock × Clock) × R =>
      renewed (μ.prod μ) (fill b) T (output hC A fill b' c) ((o,z.1),z.2)) ≤
        (K+1) • (μ.prod μ).map (Prod.mk o) := by
  obtain ⟨C', -, hC', hl⟩ := axisShift.{0}
  have h (a : ℝ) (d : ℤ) : MeasurePreserving (C' a d) (μ.map Subtype.val) (μ.map Subtype.val) := by
    rw [Rd.law]; exact (hl α Clock μ N B Rd.clocks a d).1
  have hn := renewed_meas (ν := μ.prod μ) (op.fill_meas b) hT
    (output_meas (A := A) hC hm op (b := b') hc)
  have key := kept_law (τ := Measure.dirac o) hn (lens_meas (A := A) hC hm)
    (back_meas (A := A) hC hm) hc
    (fun _ => (shift_law hC hC' hm _ _ (h _ _)).prod (shift_law hC hC' hm _ _ (h _ _)))
    (fun _ => (shift_law hC hC' hm _ _ (h _ _)).prod (shift_law hC hC' hm _ _ (h _ _))) hK
    fun z => (renewed_or z).elim .inl fun e => by rw [e]; exact output_or hC op z
  have e1 : ((μ.prod μ).map (Prod.mk o)).prod ρ =
      ((μ.prod μ).prod ρ).map (Prod.map (Prod.mk o) id) := by
    rw [← Measure.map_prod_map _ _ measurable_prodMk_left measurable_id, Measure.map_id]
  rw [Measure.dirac_prod, e1,
    Measure.map_map hn (measurable_prodMk_left.prodMap measurable_id)] at key
  exact key

end TetrominoDeposition.Exchange.Radii
