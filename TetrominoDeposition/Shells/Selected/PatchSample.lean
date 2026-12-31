/-
Le Chen. Disjoint jump times of two independently stored clock halves. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Selected.PatchDef
public import TetrominoDeposition.Cell.QuietCut

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Shells.Selected

open Graphical (Counts Time regular regular_ae ring arrival arrival_of_ring arrival_spec)
open Cell (Bits stored)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}

lemma good_half_ae (h : MarkedClocks α P N B) : ∀ᵐ ω ∂P, GoodHalf (stored N B ω) :=
  (regular_ae h.1).mono fun ω hn => ⟨N ω,B ω,hn,rfl⟩

lemma half_quiet_ae (h : MarkedClocks α P N B) (t : Time) :
    ∀ᵐ ω ∂P, ∀ z, ¬ HalfJump (stored N B ω) t z := by
  refine ae_all_iff.mpr fun z => ?_
  filter_upwards [regular_ae h.1,Cell.quiet_at h.1 z.1 t] with ω hn hq hj
  exact hq ((patch_jump hn (B ω) t z).mp hj).1

private lemma quiet_other (h : RateOne P N) (i : ℤ) {f : Ω → Time} (hf : Measurable f) :
    ∀ᵐ w ∂P.prod P, ¬ ring (N w.2) i (f w.1) := by
  have hcut (k l : ℕ) : ∀ᵐ w ∂P.prod P,
      l < N w.2 i k → arrival (N w.2) i k l ≠ f w.1 := by
    have hs : MeasurableSet {w : Ω × Ω |
        l < N w.2 i k → arrival (N w.2) i k l ≠ f w.1} :=
      MeasurableSet.imp (measurableSet_lt measurable_const (h.1.comp measurable_snd).eval.eval)
        (measurableSet_eq_fun ((Graphical.measurable_arrival i k l).comp
          (h.1.comp measurable_snd)) (hf.comp measurable_fst)).compl
    apply (Measure.ae_prod_iff_ae_ae hs).mpr
    refine Eventually.of_forall fun x => ?_
    filter_upwards [regular_ae h,Cell.quiet_at h i (f x)] with y hy hq hl he
    exact hq (he ▸ (arrival_spec hy hl).1)
  have hh := ae_all_iff.mpr fun k => ae_all_iff.mpr (hcut k)
  filter_upwards [hh,Measure.quasiMeasurePreserving_snd.ae (regular_ae h)]
    with w hw hn hr
  obtain ⟨k,hk⟩ := exists_nat_ge (f w.1)
  obtain ⟨hl,he⟩ := arrival_of_ring hn hr hk
  exact hw k _ hl he

lemma safe_pair_ae (h : MarkedClocks α P N B) :
    ∀ᵐ w ∂P.prod P, SafePair (stored N B w.1) (stored N B w.2) := by
  have hh (i j : ℤ) (k l : ℕ) := quiet_other h.1 j ((Graphical.measurable_arrival i k l).comp h.1.1)
  have ha := ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
    ae_all_iff.mpr fun k => ae_all_iff.mpr (hh i j k)
  filter_upwards [ha,Measure.quasiMeasurePreserving_fst.ae (regular_ae h.1),
    Measure.quasiMeasurePreserving_snd.ae (regular_ae h.1)] with w hw hx hy
  refine ⟨⟨N w.1,B w.1,hx,rfl⟩,⟨N w.2,B w.2,hy,rfl⟩,?_⟩
  intro t z v hz hv
  have hi := ((patch_jump hx (B w.1) t z).mp hz).1
  have hj := ((patch_jump hy (B w.2) t v).mp hv).1
  obtain ⟨k,hk⟩ := exists_nat_ge t
  obtain ⟨_,he⟩ := arrival_of_ring hx hi hk
  exact hw z.1 v.1 k _ (he.symm ▸ hj)

end TetrominoDeposition.Shells.Selected
