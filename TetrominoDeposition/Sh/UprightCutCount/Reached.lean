/- Le Chen. I12b sharp. Attainment for A4 from finite search, and its one-scale moment. Adapted from Exchange.CutsPack and CutsSum. -/
module

public import TetrominoDeposition.Sh.UprightCutCount.Carry
public import TetrominoDeposition.Mix.PathSumCount

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Upright.Cuts.B2

open Shells Shells.Count
open Exchange Exchange.Moments
open Graphical (Clocks Counts Time)
open Cell (AxisZ)
open Anchor (axis pre post Span layer)
open Shells.Variables (Scales)

universe u

open scoped ENNReal

lemma best {X : AxisZ} (hX : RegularAxis X) (hf : FiniteSearch X) (hc : Cutting X)
    {N : ℝ} (hN : 0 ≤ N) {m : ℕ} (k : Fin m) (site : Fin m → ℤ) (offer : Fin m → ℝ) :
    ∃ M, IsGreatest {z | ∃ p, whole N X p ∧
      scored (Faces (Moments.top site offer) fun _ => ↑(0:ℝ)) p z} M := by
  have hfin : {s | ∃ p, whole N X p ∧ scored (Free site offer) p s}.Finite := by
    refine (Set.finite_iUnion fun k : Fin m =>
      (hf none (before 0) (after N) (site k)).image fun p => offer k+pay p).subset ?_
    rintro s ⟨p,hp,_,⟨r1,r2,⟨k,hk,rfl⟩,h2,rfl⟩,rfl⟩
    have : r2 = 0 := (WithBot.coe_injective h2).symm
    exact Set.mem_iUnion.mpr ⟨k,p,⟨hp,hk.symm⟩,by rw [this,add_zero]⟩
  obtain ⟨p,hp,-,-⟩ := read_stay (J := univ) hX hc (a := before 0) (b := after N) (.inl rfl)
    (.inr (.inl rfl)) (Prod.Lex.le_iff.mpr (by
      rcases hN.lt_or_eq with h | h
      · exact .inl h
      · exact .inr ⟨h,Fin.zero_le _⟩)) (mem_univ (site k))
  have hs : scored (Free site offer) p (offer k+0+pay p) :=
    ⟨_,⟨offer k,0,⟨k,hp.2.1.symm,rfl⟩,rfl,rfl⟩,rfl⟩
  obtain ⟨z,hz,hm⟩ := hfin.toFinset.exists_max_image id ⟨_,hfin.mem_toFinset.mpr ⟨p,hp.1,hs⟩⟩
  obtain ⟨q,hq,hv⟩ := hfin.mem_toFinset.mp hz
  obtain ⟨y,hy,hw⟩ := score_top hv
  refine ⟨y,⟨q,hq,hw⟩,?_⟩
  rintro x ⟨s,hs',hu⟩
  exact le_trans (hm x (hfin.mem_toFinset.mpr ⟨s,hs',top_score hu⟩)) hy

abbrev recOf {Ω : Type*} (N : Ω → Counts) := Cell.stored N (fun _ => full)
abbrev pairLaw {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (N : Ω → Counts) :=
  (P.map (recOf N)).prod (P.map (recOf N))

lemma scale_bound {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Ω → Counts} (hN : Clocks P N)
    {v r B W C : ℝ} {k D : ℕ} {K : ℝ≥0∞} {G : Centre → Set AxisZ}
    (hG : ∀ z, MeasurableSet (G z)) (hU : Counting.Uniform.{u} P N v r B W C k D K G)
    (T : Time) (l : Ordered.Offers) :
    ∃ E : Centre → Set AxisZ, (∀ z, MeasurableSet (E z)) ∧
      (∀ z X, RegularAxis X → (X ∈ E z ↔ Counting.Evidence v T r B W C z X (lists l).rewards)) ∧
      ∀ Z : Finset Centre, Packed T r W D (Subtype.val : ↥Z → Centre) →
        ∫⁻ X, passed E G Z X ^ k ∂pairLaw P N ≤ K := by
  have hr : ∀ᵐ w ∂P.prod P, Counting.Reached T (Prod.map (recOf N) (recOf N) w)
      (lists l).rewards := by
    filter_upwards [LineInput.stored_pair (Mix.plain_clocks hN)] with w hw
    rintro (_ | _)
    · exact best hw.1 hw.2 (cuttingPlanarity _ hw.1).1 T.2 ⟨0,l.nonempty⟩ l.site l.offer
    · exact best hw.1 hw.2 (cuttingPlanarity _ hw.1).1 T.2 ⟨0,(single l).nonempty⟩
        (single l).site (single l).offer
  let μ := pairLaw P N
  have : IsProbabilityMeasure (P.map (recOf N)) :=
    (Measure.isProbabilityMeasure_map_iff (Cell.stored_meas (Mix.plain_clocks hN)).aemeasurable).mpr
      inferInstance

  let y : PUnit.{u+1} := PUnit.unit
  obtain ⟨E,hE,hM⟩ := hU PUnit.{u+1} (Measure.dirac y) T (Lists.read.{u} (lists l)) (Lists.read_meas.{u} (lists l))
  have hy : Measurable fun X : AxisZ => (X,y) := measurable_id.prodMk measurable_const
  refine ⟨fun z => {X | (X,y) ∈ E z},fun z => (hE z).1.preimage hy,
    fun z X hX => (hE z).2 (X,y) hX,fun Z hZ => ?_⟩
  have h1 := (hM ↥Z Subtype.val hZ (fun _ _ _ _ _ _ => rfl)
    (Measure.quasiMeasurePreserving_fst.ae hr)).1 univ MeasurableSet.univ fun _ _ _ _ _ _ => rfl
  rw [measure_univ,mul_one,Measure.restrict_univ] at h1
  have hp : MeasurePreserving (fun X : AxisZ => (X,y)) μ (μ.prod (Measure.dirac y)) :=
    ⟨hy,(Measure.prod_dirac y).symm⟩
  have hm := (tally_meas (I := ↥Z) (z := Subtype.val) hG fun z => (hE z).1).pow_const k
  rw [← hp.lintegral_comp hm] at h1
  refine le_trans (le_of_eq (lintegral_congr fun X => ?_)) h1
  congr 1
  rw [passed,tally,Finset.card_filter,← Finset.sum_coe_sort Z]
  push_cast
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases h : (X,y) ∈ E z ∧ X ∈ G z
  · rw [ite_eq_left (show X ∈ {X | (X,y) ∈ E z} ∧ X ∈ G z from h),indicator_of_mem (show (X,y) ∈ E z ∩ Prod.fst ⁻¹' G z from h)]
  · rw [ite_eq_right (show ¬(X ∈ {X | (X,y) ∈ E z} ∧ X ∈ G z) from h),indicator_of_notMem (show (X,y) ∉ E z ∩ Prod.fst ⁻¹' G z from h)]

end TetrominoDeposition.Sh.Upright.Cuts.B2
