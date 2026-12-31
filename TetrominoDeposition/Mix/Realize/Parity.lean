/-
Le Chen. Independence of the events of the four strips, for radii of one
parity that need not be powers of 2. At the fraction α the physical radii are 2^j/α. Book,
Chapter 19. The proof is that of `Exchange/Radii/Parity`.
-/
module

public import TetrominoDeposition.Exchange.Radii.Parity

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set
open scoped NNReal

namespace TetrominoDeposition.Mix.Realize

open Exchange Exchange.Radii
open Shells Shells.Selected
open Cell (AxisZ RecordZ Tag Copies ClockField Observation region clocksOf stored)
open Graphical (Counts Time regular regular_ae ring)

/-- The events E i of one parity are independent if E i reads the two clocks only at the times
s i / 2 ≤ |t| ≤ 2 s i and the radii fall at least by the factor 4 in two steps. This is
`Exchange.Radii.paritySupply` for radii that need not be powers of 2. -/
theorem parity {α : unitInterval} {μ : Measure Clock} [IsProbabilityMeasure μ] {N : Clock → Counts}
    {B : Clock → Cell.Bits} (h : Reads α μ N B) {m : ℕ} {s : Fin m → ℝ} (hr : ∀ i, 0 < s i)
    (hl : ∀ i j : Fin m, i.val + 2 ≤ j.val → 4 * s j ≤ s i) {E : Fin m → Set (Clock × Clock)}
    (hE : ∀ i, MeasurableSet (E i))
    (hs : ∀ i X Y, Match.SameStrips (s i) X Y → (X ∈ E i ↔ Y ∈ E i)) (c : Fin 2) :
    iIndepSet (fun i : Fin m => if i.val % 2 = c.val then E i else ∅) (μ.prod μ) := by
  classical
  let a i := (s i/2).toNNReal
  let b i := (2*s i).toNNReal
  let p (i : Fin m) : Prop := i.val % 2 = c.val
  let A (i : Fin m) (_ : Tag) : Set Time := if p i then Ioc (a i) (b i) else ∅
  have hA (z : Tag) : Pairwise fun i j => Disjoint (A i z) (A j z) := by
    have key {i j : Fin m} (hij : i < j) (hi : p i) (hj : p j) :
        Disjoint (Ioc (a i) (b i)) (Ioc (a j) (b j)) := by
      have h₀ : i.val < j.val := hij
      have h₃ : i.val % 2 = c.val := hi
      have h₄ : j.val % 2 = c.val := hj
      have h₁ := hl i j (by omega)
      have h₂ : b j ≤ a i := Real.toNNReal_le_toNNReal (by linarith)
      exact disjoint_left.mpr fun t ht hu => (ht.1.trans_le (hu.2.trans h₂)).false
    intro i j hij
    change Disjoint (ite _ _ _) (ite _ _ _)
    split_ifs with hi hj
    · rcases lt_or_gt_of_ne hij with hlt | hlt
      exacts [key hlt hi hj,(key hlt hj hi).symm]
    all_goals simp
  let D (i : Fin m) := region (A i) ∘ clocksOf N B
  have mD i : Measurable (D i) := (Cell.region_meas _).comp (Cell.clocks_meas h.clocks)
  have iD : iIndepFun D μ := Cell.regions_independent h.clocks hA
  let D₂ (i : Fin m) (w : Clock × Clock) := (D i w.1,D i w.2)
  have mD₂ i : Measurable (D₂ i) := (mD i).prodMap (mD i)
  have iD₂ : iIndepFun D₂ (μ.prod μ) := indep_prod mD mD iD iD
  let D₄ (i : Fin m) (w : (Clock × Clock) × Clock × Clock) := (D₂ i w.1,D₂ i w.2)
  have mD₄ i : Measurable (D₄ i) := (mD₂ i).prodMap (mD₂ i)
  have iD₄ : iIndepFun D₄ ((μ.prod μ).prod (μ.prod μ)) := indep_prod mD₂ mD₂ iD₂ iD₂
  let f := Prod.map (stored N B) (stored N B)
  have hst := Cell.stored_meas h.clocks
  have mf : Measurable f := hst.prodMap hst
  let V : Clock × Clock → Copies := Prod.map Subtype.val Subtype.val
  have mV : Measurable V := measurable_subtypeVal.prodMap measurable_subtypeVal
  have hlaw : (μ.prod μ).map V = ((μ.prod μ).prod (μ.prod μ)).map (Prod.map f f) := by
    rw [← Measure.map_prod_map _ _ measurable_subtypeVal measurable_subtypeVal,h.law,
      Measure.map_prod_map _ _ hst hst,Measure.map_prod_map _ _ mf mf]
  choose T mT hT using fun i => event_trace (hE i)
  let U (i : Fin m) : Set Copies := if p i then T i else ∅
  have mU i : MeasurableSet (U i) := by
    change MeasurableSet (ite _ _ _)
    split_ifs
    exacts [mT i,MeasurableSet.empty]
  have hU i : V ⁻¹' U i = if p i then E i else ∅ := by
    change V ⁻¹' (ite _ _ _) = _
    split_ifs
    exacts [hT i,preimage_empty]
  let G (i : Fin m) : Halves × Halves → Copies :=
    Prod.map (thinAxis (a i) (b i)) (thinAxis (a i) (b i))
  have mG i : Measurable (G i) := by
    have hh := (thin_meas (a i) (b i)).prodMap (thin_meas (a i) (b i))
    exact hh.prodMap hh
  have hq : ∀ᵐ x ∂μ, regular (N x) ∧ ∀ i z, ¬ ring (N x) z (a i) :=
    (regular_ae h.clocks.1).and (ae_all_iff.mpr fun i => ae_all_iff.mpr fun z =>
      Cell.quiet_at h.clocks.1 z _)
  have hq₂ : ∀ᵐ w ∂μ.prod μ, (regular (N w.1) ∧ ∀ i z, ¬ ring (N w.1) z (a i)) ∧
      regular (N w.2) ∧ ∀ i z, ¬ ring (N w.2) z (a i) :=
    (Measure.quasiMeasurePreserving_fst.ae hq).and (Measure.quasiMeasurePreserving_snd.ae hq)
  have hae : ∀ᵐ w ∂(μ.prod μ).prod (μ.prod μ), ∀ i,
      Prod.map f f w ∈ U i ↔ D₄ i w ∈ G i ⁻¹' U i := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hq₂,
      Measure.quasiMeasurePreserving_snd.ae hq₂] with w h₁ h₂ i
    by_cases hi : p i
    swap
    · have h₀ : U i = ∅ := ite_eq_right hi
      rw [h₀]
      exact Iff.rfl
    have h₀ : U i = T i := ite_eq_left hi
    have hAi : A i = fun _ => Ioc (a i) (b i) := funext fun _ => ite_eq_left hi
    have k₁ := thin_strip (hr i) h₁.1.1 h₁.2.1 (B w.1.1) (B w.1.2) (h₁.1.2 i) (h₁.2.2 i)
    have k₂ := thin_strip (hr i) h₂.1.1 h₂.2.1 (B w.2.1) (B w.2.2) (h₂.1.2 i) (h₂.2.2 i)
    let X₁ : Clock := ⟨f w.1,N w.1.1,N w.1.2,B w.1.1,B w.1.2,h₁.1.1,h₁.2.1,rfl⟩
    let X₂ : Clock := ⟨f w.2,N w.2.1,N w.2.2,B w.2.1,B w.2.2,h₂.1.1,h₂.2.1,rfl⟩
    have he := hs i (X₁,X₂) (⟨_,k₁.1⟩,⟨_,k₂.1⟩) fun k t u v z => by
      cases k
      exacts [k₂.2 t u v z,k₁.2 t u v z]
    rw [h₀]
    rw [← hT i] at he
    simp only [D₄,D₂,D,hAi]
    exact he
  have mW i : MeasurableSet (if p i then E i else ∅) := hU i ▸ mV (mU i)
  have hset (u : Finset (Fin m)) : (μ.prod μ) (⋂ i ∈ u,if p i then E i else ∅) =
      ((μ.prod μ).prod (μ.prod μ)) (⋂ i ∈ u,D₄ i ⁻¹' (G i ⁻¹' U i)) := by
    simp only [← hU]
    rw [← preimage_iInter₂,← Measure.map_apply mV (Finset.measurableSet_biInter u fun i _ => mU i),
      hlaw,Measure.map_apply (mf.prodMap mf) (Finset.measurableSet_biInter u fun i _ => mU i)]
    refine measure_congr ?_
    filter_upwards [hae] with w hw
    change Prod.map f f w ∈ ⋂ i ∈ u,U i ↔ w ∈ ⋂ i ∈ u,D₄ i ⁻¹' (G i ⁻¹' U i)
    simp only [mem_iInter]
    exact forall₂_congr fun i _ => hw i
  refine (iIndepSet_iff_meas_biInter mW).mpr fun u => ?_
  have hone (i : Fin m) := hset {i}
  simp only [Finset.mem_singleton,iInter_iInter_eq_left] at hone
  change (μ.prod μ) (⋂ i ∈ u,if p i then E i else ∅) =
    ∏ i ∈ u,(μ.prod μ) (if p i then E i else ∅)
  rw [hset u,iIndepFun_iff_measure_inter_preimage_eq_mul.mp iD₄ u fun i _ => mG i (mU i)]
  exact Finset.prod_congr rfl fun i _ => (hone i).symm

end TetrominoDeposition.Mix.Realize
