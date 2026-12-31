/-
Le Chen. T:line-variance (c), E:jar-mass and E:jar-ancestors. Book, Chapter 13.
-/
module

public import TetrominoDeposition.EveryJar.Ancestry.MassTransport
public import TetrominoDeposition.EveryJar.Ancestry.Range
public import Mathlib.Order.Interval.Set.OrdConnectedLinear
public import Mathlib.Order.Interval.Set.Card
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.EveryJar.Ancestry

open Graphical

/- The integer interval calculation of Cell/FiniteDescendants.lean, localized here to keep the
one-cell priority model out of the import closure. -/
private lemma count_sum (D : Set ℤ) :
    (∑' i : ℤ, D.indicator (fun _ => (1 : ℝ≥0∞)) i) = D.encard := by
  rw [← tsum_subtype, ENNReal.tsum_set_one]

private def edge (D : Set ℤ) (d : ℕ) := {i ∈ D | i + (d : ℤ) ∉ D}

private lemma edge_size {D : Set ℤ} (hf : D.Finite) (ho : OrdConnected D) (d : ℕ) :
    (edge D d).ncard = min D.ncard d := by
  rcases D.eq_empty_or_nonempty with he | he
  · simp [he, edge]
  have interval (a b : ℤ) : edge (Icc a b) d = Icc (max a (b+1-d)) b := by
    ext i
    simp only [edge, mem_ofPred_eq, mem_Icc]
    omega
  rw [(he.ordConnected_iff_of_bdd hf.bddBelow hf.bddAbove).mp ho, interval,
    Set.ncard_Icc, Set.ncard_Icc, Int.card_Icc, Int.card_Icc]
  omega

private lemma count_real {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ≥0∞} (size : Ω → ℕ) (hm : AEMeasurable f P)
    {a : ℝ≥0∞} (ha : a ≠ ∞) (hi : (∫⁻ ω, f ω ∂P) = a)
    (he : ∀ᵐ ω ∂P, f ω = (size ω : ℝ≥0∞)) :
    Integrable (fun ω => (size ω : ℝ)) P ∧ (∫ ω, (size ω : ℝ) ∂P) = a.toReal := by
  have hf : (∫⁻ ω, f ω ∂P) ≠ ∞ := by rw [hi]; exact ha
  have eq : (fun ω => (f ω).toReal) =ᵐ[P] fun ω => (size ω : ℝ) := by
    filter_upwards [he] with ω hw
    exact (congrArg ENNReal.toReal hw).trans (ENNReal.toReal_natCast _)
  refine ⟨(integrable_toReal_of_lintegral_ne_top hm hf).congr eq, ?_⟩
  rw [← integral_congr_ae eq, integral_toReal hm (ae_lt_top' hm hf), hi]

/-- Mark y precisely when it belongs to D but y+d does not.
The number marked in a finite interval is the size truncated at d. -/
private lemma count_edge {n : Counts} {b : Marks} {e : Bool} {t : Time}
    {A : Counts × Marks → ℤ → ℤ}
    (hd : ∀ i y : ℤ, A (jarMove i (n,b)) y = jarAncestor n b e t (y+i) - i)
    (hf : (jarDescendants n b e t).Finite) (ho : OrdConnected (jarDescendants n b e t))
    (d : ℕ) :
    let U := {p | A p 0 ≠ A p d}.indicator (fun _ => (1 : ℝ≥0∞))
    jarIncoming e t U (n,b) = ((min (jarDescendants n b e t).ncard d : ℕ) : ℝ≥0∞) := by
  intro U
  let D := jarDescendants n b e t
  have hf' := hf.subset (show edge D d ⊆ D from fun _ hi => hi.1)
  change _ = ((min D.ncard d : ℕ) : ℝ≥0∞)
  rw [← edge_size hf ho, ← ENat.toENNReal_coe,
    hf'.cast_ncard_eq, ← count_sum, jarIncoming]
  apply tsum_congr
  intro i
  by_cases hy : i ∈ D
  · rw [indicator_of_mem hy]
    have hz : jarAncestor n b e t i = 0 := hy
    have he : i ∈ edge D d ↔ jarAncestor n b e t (d+i) ≠ 0 := by
      simp only [edge, mem_ofPred_eq, hy, true_and]
      rw [add_comm]
      rfl
    change U (jarMove i (n,b)) = (edge D d).indicator _ i
    simp only [U, indicator, mem_ofPred_eq, hd, zero_add, hz, he]
    split_ifs <;> first | rfl | (exfalso; omega)
  · rw [indicator_of_notMem hy, indicator_of_notMem (show i ∉ edge D d from
      fun hi => hy hi.1)]

theorem mass_of_paths.{u} (hp : JarParentPaths) (hr : JarParentReaders)
    (hf : FiniteRange.{u}) : JarDescendantLaw.{u} := by
  intro μ _ Ω _ P _ N B h X
  have hbound := hf Ω P N h.1
  refine ⟨hbound.mono fun ω hw => hw (B ω), ?_⟩
  intro t e Z size
  obtain ⟨A, hm, ha⟩ := fixed_reader hr t e
  have hd := moved_reader h hp ha
  have ht := transport h hm ha hd
  have hz : AEMeasurable Z P := by
    refine (hm.comp (h.1.1.prodMk h.2.1)).aemeasurable.congr ?_
    filter_upwards [(depth_and_good h.1).2] with ω hw
    exact ha _ hw _
  refine ⟨hz, ht, ?_⟩
  have hmass (U : Counts × Marks → ℝ≥0∞) (hu : Measurable U) :
      (∫⁻ ω, jarIncoming e t U (X ω) ∂P) = ∫⁻ ω, U (X ω) ∂P := by
    obtain ⟨_, h₁, h₂, h₃⟩ := ht U hu
    exact h₁.trans ((tsum_congr h₂).trans h₃)
  have hfin : ∀ᵐ ω ∂P, (jarDescendants (N ω) (B ω) e t).Finite ∧
      OrdConnected (jarDescendants (N ω) (B ω) e t) := by
    filter_upwards [hbound] with ω hw
    obtain ⟨_, hs⟩ := hw (B ω) t
    exact ⟨(hs t le_rfl e).1, (hs t le_rfl e).2.1⟩
  have hunit : (∫⁻ ω, jarIncoming e t (fun _ => 1) (X ω) ∂P) = 1 := by
    rw [hmass _ measurable_const]
    simp
  obtain ⟨hu, hu'⟩ := count_real size (ht (fun _ => 1) measurable_const).1
    ENNReal.one_ne_top hunit (by
      filter_upwards [hfin] with ω hw
      simp only [Function.comp_apply, jarIncoming, count_sum, size,
        ← hw.1.cast_ncard_eq, ENat.toENNReal_coe])
  refine ⟨hu, hu'.trans ENNReal.toReal_one, ?_⟩
  intro d
  let E := {ω | Z ω 0 ≠ Z ω d}
  have he : NullMeasurableSet E P := (nullMeasurableSet_eq_fun (hz.eval 0) (hz.eval d)).compl
  let U := {p | A p 0 ≠ A p d}.indicator (fun _ => (1 : ℝ≥0∞))
  have hU : Measurable U :=
    measurable_const.indicator (measurableSet_eq_fun hm.eval hm.eval).compl
  have hi : (∫⁻ ω, jarIncoming e t U (X ω) ∂P) = P E := by
    rw [hmass U hU, ← lintegral_indicator_one₀ he]
    apply lintegral_congr_ae
    filter_upwards [(depth_and_good h.1).2] with ω hw
    simp only [U, E, X, Z, indicator, mem_ofPred_eq, ha _ hw, Pi.one_apply]
  refine ⟨he, count_real (fun ω => min (size ω) d) (ht U hU).1 (measure_ne_top _ _) hi ?_⟩
  filter_upwards [hd, hfin] with ω hdω hfω
  exact count_edge hdω hfω.1 hfω.2 d

end TetrominoDeposition.EveryJar.Ancestry
