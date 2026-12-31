/-
Le Chen. The guard test E:tt-guard at fixed cuts. For almost every pair of clocks it is a
test of the clocks about the cuts that reads the four strips only. So the parity statement
gives the clause `Locality.parity`. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.Radii.Scarce
public import TetrominoDeposition.Exchange.Radii.ParityTarget
import TetrominoDeposition.Exchange.OperationsTests

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set

namespace TetrominoDeposition.Exchange.Radii

open Shells
open Shells.Variables (Readers LocalTests side)
open Cell (AxisZ Copies Horizon Tag)
open Graphical (Counts)
open Match (hole Adds SameStrips)

section General

variable {Ω Ω' ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
  {P' : Measure Ω'}

/-- Independence passes to events that are almost surely those of a map preserving the law. -/
lemma indep_carry {f : Ω → Ω'} (hf : MeasurePreserving f P P') {E : ι → Set Ω'} {F : ι → Set Ω}
    (hE : ∀ i, MeasurableSet (E i)) (hF : ∀ i, MeasurableSet (F i))
    (h : ∀ i, ∀ᵐ x ∂P, x ∈ F i ↔ f x ∈ E i) (hi : iIndepSet E P') : iIndepSet F P := by
  rw [iIndepSet_iff_meas_biInter hE] at hi
  rw [iIndepSet_iff_meas_biInter hF]
  intro s
  have h1 (i : ι) : P (F i) = P' (E i) := by
    rw [← hf.measure_preimage (hE i).nullMeasurableSet]
    exact measure_congr ((h i).mono fun x hx => hx)
  have h2 : P (⋂ i ∈ s, F i) = P' (⋂ i ∈ s, E i) := by
    rw [← hf.measure_preimage (s.measurableSet_biInter fun i _ => hE i).nullMeasurableSet]
    refine measure_congr (((Finset.eventually_all s).2 fun i _ => h i).mono fun x hx => ?_)
    change x ∈ ⋂ i ∈ s, F i ↔ f x ∈ ⋂ i ∈ s, E i
    simp only [mem_iInter]
    exact forall₂_congr hx
  rw [h2, hi s]
  exact Finset.prod_congr rfl fun i _ => (h1 i).symm

end General

variable {R : Type} [MeasurableSpace R] {ρ : Measure R} {T : Set Copies} {q : ℝ}
  {c : Clock × Clock → R → Clock × Clock}

/-- The test T holds, and with probability at most q it fails after the change. -/
def trusted (ρ : Measure R) (c : Clock × Clock → R → Clock × Clock) (T : Set Copies) (q : ℝ) :
    Set (Clock × Clock) :=
  {V | values V ∈ T ∧ ρ {a | values (c V a) ∉ T} ≤ ENNReal.ofReal q}

lemma values_meas' : Measurable values :=
  (measurable_subtypeVal.comp measurable_fst).prodMk (measurable_subtypeVal.comp measurable_snd)

theorem trusted_meas [SFinite ρ] (hc : Measurable (uncurry c)) (hT : MeasurableSet T) :
    MeasurableSet (trusted ρ c T q) := by
  have h : MeasurableSet {p : (Clock × Clock) × R | values (c p.1 p.2) ∉ T} :=
    (values_meas'.comp hc) hT.compl
  exact (values_meas' hT).inter (measurable_measure_prodMk_left (ν := ρ) h measurableSet_Iic)

/-- For the guard this reads the four strips only, at every point. -/
theorem trusted_reads {U : Readers} {σ Z D : ℝ} {l : ℕ} {J : Set ℕ}
    {S : Shells.Variables.Scales} {pts : Clock × Clock → R → Bool → Set (ℝ × Tag)}
    (hl : 1 ≤ l) (H : Adds S (Variables.radius l) D pts c) {V V' : Clock × Clock}
    (hs : SameStrips (Variables.radius l) V V') :
    V ∈ trusted ρ c (strips U σ Z D l J) q ↔ V' ∈ trusted ρ c (strips U σ Z D l J) q := by
  have reg (V : Clock × Clock) (k : Bool) : RegularAxis (side k (values V)) := by
    cases k
    · exact V.2.2
    · exact V.1.2
  have key {X Y : Clock × Clock} (h : SameStrips (Variables.radius l) X Y) :
      values X ∈ strips U σ Z D l J ↔ values Y ∈ strips U σ Z D l J := by
    refine strips_reads hl (reg X) (reg Y) fun k t p h1 h2 => ?_
    have := h k t h1.le h2 p
    cases k <;> exact this
  have h2 (a : R) : SameStrips (Variables.radius l) (c V a) (c V' a) := fun k t h1 h2 p => by
    rw [H.adds, H.adds, hs k t h1 h2 p, H.reads V V' hs a]
  unfold trusted
  simp only [mem_ofPred_eq, key hs, key (h2 _)]

section Cuts

variable {α : unitInterval} {μ : Measure Clock} [IsProbabilityMeasure μ]
  {N : Clock → Counts} {B : Clock → Cell.Bits} {C : ℝ → ℤ → AxisZ → AxisZ} {A : ℝ}
  {G : Set Pairs} {swap : Horizon → Pairs → Pairs}
  {fill : Horizon → Pairs → Clock × Clock → Pairs} {τ : Measure Cut} [IsProbabilityMeasure τ]

omit [IsProbabilityMeasure τ] in
/-- The clocks about two fixed cuts have the law of the clocks. -/
theorem lens_law (Rd : Reads α μ N B) (hC : Translates C)
    (hm : Measurable (fun w : ℝ × ℤ × AxisZ => C w.1 w.2.1 w.2.2)) (o : Cut × Cut) :
    MeasurePreserving (lens hC A o) (μ.prod μ) (μ.prod μ) := by
  obtain ⟨C', -, hC', hl⟩ := axisShift.{0}
  have h (a : ℝ) (d : ℤ) : MeasurePreserving (C' a d) (μ.map Subtype.val) (μ.map Subtype.val) := by
    rw [Rd.law]; exact (hl α Clock μ N B Rd.clocks a d).1
  exact (shift_law hC hC' hm _ _ (h _ _)).prod (shift_law hC hC' hm _ _ (h _ _))

omit [IsProbabilityMeasure τ] in
/-- Almost every pair of clocks is clean for almost all cuts. -/
theorem clean_ae (Rd : Reads α μ N B) (hC : Translates C)
    (hm : Measurable (fun w : ℝ × ℤ × AxisZ => C w.1 w.2.1 w.2.2))
    (op : Operations C A G swap fill) (law : OperationLaws C A G swap fill μ τ) :
    ∀ᵐ o ∂τ.prod τ, ∀ᵐ V ∂μ.prod μ, Clean (o.1.1-A) (o.2.1-A) (values V) := by
  filter_upwards [Measure.ae_ae_of_ae_prod law.full] with o ho
  have e (V : Clock × Clock) : Ops.Test (o.1.1-A) (o.2.1-A) (values V) ↔
      Clean (o.1.1-A) (o.2.1-A) (values V) :=
    (Ops.test_iff (Ops.loose_axis V.1.2) (Ops.loose_axis V.2.2)).trans
      ⟨fun h => h.2, fun h => ⟨⟨V.1.2, V.2.2⟩, h⟩⟩
  have hT : MeasurableSet {V : Clock × Clock | Ops.Test (o.1.1-A) (o.2.1-A) (values V)} :=
    Ops.test_meas values_meas' measurable_const measurable_const
  have hv := lens_law (A := A) Rd hC hm o
  have h1 : ∀ᵐ V ∂μ.prod μ, Ops.Test (o.1.1-A) (o.2.1-A) (values V) := by
    rw [← hv.map_eq, ae_map_iff hv.measurable.aemeasurable hT]
    filter_upwards [ho] with X hX
    exact (e _).2 ((op.clean (o,X)).1 hX).2
  exact h1.mono fun V hV => (e V).1 hV

omit [IsProbabilityMeasure τ] in
/-- For almost all cuts, clocks and changes the output is seen as the changed clocks. -/
theorem output_plain [IsProbabilityMeasure ρ] (Rd : Reads α μ N B) (hC : Translates C)
    (hm : Measurable (fun w : ℝ × ℤ × AxisZ => C w.1 w.2.1 w.2.2))
    (op : Operations C A G swap fill) (law : OperationLaws C A G swap fill μ τ)
    {S : Shells.Variables.Scales} {r D h : ℝ} (hr : 0 < r) (hh : h < 1/2) (hW : 0 ≤ S.W r)
    {pts : Clock × Clock → R → Bool → Set (ℝ × Tag)} (H : Adds S r D pts c) {K : ENNReal}
    (hK : ((μ.prod μ).prod ρ).map (uncurry c) ≤ K • μ.prod μ) {E : Set Pairs}
    (hren : ∀ᵐ z ∂(Ordered.jointLaw τ μ).prod ρ,
      Renews (μ.prod μ) (fill (hole S r D h)) E (output hC A fill (hole S r D 2) c) z) :
    ∀ᵐ o ∂τ.prod τ, ∀ᵐ X ∂μ.prod μ, ∀ᵐ a ∂ρ,
      view C A (renewed (μ.prod μ) (fill (hole S r D h)) E
        (output hC A fill (hole S r D 2) c) ((o,X),a)) = values (c (lens hC A o X) a) := by
  have h1 := Measure.ae_ae_of_ae_prod (Measure.ae_ae_of_ae_prod hren)
  filter_upwards [clean_ae Rd hC hm op law, Measure.ae_ae_of_ae_prod law.full,
    h1] with o ho hG hn
  have hc := ae_of_ae_map H.meas.aemeasurable
    ((Measure.absolutelyContinuous_of_le_smul hK).ae_le ho)
  have h2 := (lens_law (A := A) Rd hC hm o).quasiMeasurePreserving.ae
    (Measure.ae_ae_of_ae_prod hc)
  filter_upwards [hG, hn, h2] with X h3 h4 h5
  filter_upwards [h4, h5] with a h6 h7
  have hk : ((o,X),a) ∈ Kept hC A fill (hole S r D 2) c :=
    (kept_iff (b := hole S r D h) hC op h3 (adds_added hr hh hW H _ a)).2 h7
  have e : renewed (μ.prod μ) (fill (hole S r D h)) E (output hC A fill (hole S r D 2) c)
      ((o,X),a) = trial hC A fill (hole S r D 2) c ((o,X),a) := by
    unfold renewed
    rw [ite_eq_left h6, output, ite_eq_left hk]
  rw [e]
  exact congrArg values hk

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure τ] in
/-- The guard test of an attempt with such an output, at fixed cuts. -/
theorem guard_trusted (hC : Translates C) {d : Ordered.Attempt Pairs R}
    (hg : d.guard = view C A ⁻¹' T) {o : Cut × Cut} {X : Clock × Clock}
    (h : ∀ᵐ a ∂ρ, view C A (d.output ((o,X),a)) = values (c (lens hC A o X) a)) :
    (o,X) ∈ d.guardTest ρ q ↔ lens hC A o X ∈ trusted ρ c T q := by
  have e : Ordered.chance ρ (d.output ⁻¹' d.guardᶜ) (o,X) =
      ρ {a | values (c (lens hC A o X) a) ∉ T} := by
    refine measure_congr (h.mono fun a ha => ?_)
    change d.output ((o,X),a) ∈ d.guardᶜ ↔ values (c (lens hC A o X) a) ∉ T
    rw [hg, ← ha]
    rfl
  unfold Ordered.Attempt.guardTest trusted
  simp only [mem_inter_iff, mem_ofPred_eq, e]
  rw [hg]
  rfl

omit [IsProbabilityMeasure τ] in
/-- The clause `Locality.parity` from the parity statement. -/
theorem parity_clause (hP : ParitySupply) (Rd : Reads α μ N B) (hC : Translates C)
    (hm : Measurable (fun w : ℝ × ℤ × AxisZ => C w.1 w.2.1 w.2.2)) [SFinite ρ] {m : ℕ}
    {l : Fin m → ℕ} (hl : StrictAnti l) (h1 : ∀ i, 1 ≤ l i) {U : Readers} {σ Z D : ℝ}
    {b₀ : ℝ → ℝ} {M : Measure Copies} (hU : LocalTests b₀ M U) (hD : 1 ≤ D)
    {S : Shells.Variables.Scales} {J : Fin m → Set ℕ}
    {pts : Fin m → Clock × Clock → R → Bool → Set (ℝ × Tag)}
    {c : Fin m → Clock × Clock → R → Clock × Clock}
    (H : ∀ i, Adds S (Variables.radius (l i)) D (pts i) (c i))
    {d : Fin m → Ordered.Attempt Pairs R}
    (hg : ∀ i, (d i).guard = view C A ⁻¹' strips U σ Z D (l i) (J i))
    (ho : ∀ i, Measurable (d i).output)
    (h : ∀ i, ∀ᵐ o ∂τ.prod τ, ∀ᵐ X ∂μ.prod μ, ∀ᵐ a ∂ρ,
      view C A ((d i).output ((o,X),a)) = values (c i (lens hC A o X) a)) :
    ∀ᵐ o ∂τ.prod τ, ∀ e : Fin 2, iIndepSet (fun i : Fin m => if i.val % 2 = e.val then
      Prod.mk o ⁻¹' ((d i).guardTest ρ q)ᶜ else ∅) (μ.prod μ) := by
  filter_upwards [ae_all_iff.2 h] with o hX e
  let E (i : Fin m) : Set (Clock × Clock) := (trusted ρ (c i) (strips U σ Z D (l i) (J i)) q)ᶜ
  have mE (i : Fin m) : MeasurableSet (E i) :=
    (trusted_meas (H i).meas (strips_meas hU hD)).compl
  have mG (i : Fin m) : MeasurableSet (d i).guard := by
    rw [hg i]; exact Ops.view_meas hm A (strips_meas hU hD)
  have mT (i : Fin m) : MeasurableSet ((d i).guardTest ρ q)ᶜ :=
    ((mG i).inter (measurable_measure_prodMk_left (ν := ρ) (ho i (mG i).compl)
      measurableSet_Iic)).compl
  have hi := hP α μ N B Rd m l E hl mE
    (fun i X Y hs => not_congr (trusted_reads (h1 i) (H i) hs)) e
  refine indep_carry (lens_law (A := A) Rd hC hm o) (fun i => ?_) (fun i => ?_) (fun i => ?_) hi
  · split_ifs
    exacts [mE i, MeasurableSet.empty]
  · split_ifs
    exacts [measurable_prodMk_left (mT i), MeasurableSet.empty]
  · filter_upwards [hX i] with X ha
    split_ifs
    · exact not_congr (guard_trusted hC (hg i) ha)
    · exact Iff.rfl

end Cuts

end TetrominoDeposition.Exchange.Radii
