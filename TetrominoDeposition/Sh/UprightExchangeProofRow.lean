/-
Le Chen. T:sh-order, I14f. J3 of L:sh-i14. One experiment. B4 bounds the total mass, R1
the mass outside the bulk and the cap bound the mass which the truncation removes. Book,
Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightExchangeProofReader
public import TetrominoDeposition.Sh.Swap.MassPartsTarget
public import TetrominoDeposition.Exchange.TimesBulk
public import TetrominoDeposition.Ordered.Absorb
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Classical

namespace TetrominoDeposition.Sh.Upright.Matching.Supply

open Graphical (Counts Time Clocks good)
open Exchange (Cut cuts bulk bulk_meas)
open Shells.Variables (Scales)
open Upright.Cuts (MassBound eta NormBound)
open Upright.Refill (CapBound cap)

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {d : Cuts.Data} {L : ℝ}

/-- The four integrals of one list. Only the bulk uses the cap. -/
def table (P : Measure Ω) (N : Ω → Counts) (d : Cuts.Data) (ρ L : ℝ) : Ordered.Totals :=
  ⟨FlatSubtraction.x P N d,d.y P N,
    ∫ o in bulk d.n d.H ρ, ∫ ω, kept d L (N ω) o ∂P ∂cuts 1 d.H,
    ∫ o in bulk d.n d.H ρ, ∫ ω, meet d (N ω) o ∂P ∂cuts 1 d.H⟩

/-- The three fields are integrable in the age, the site and the clocks. -/
structure Fields (P : Measure Ω) (N : Ω → Counts) (d : Cuts.Data) (L : ℝ) : Prop where
  full : Integrable (fun p : Cut × Ω => full d (N p.2) p.1) ((cuts 1 d.H).prod P)
  kept : Integrable (fun p : Cut × Ω => kept d L (N p.2) p.1) ((cuts 1 d.H).prod P)
  meet : Integrable (fun p : Cut × Ω => meet d (N p.2) p.1) ((cuts 1 d.H).prod P)
  range : ∀ᵐ p ∂(cuts 1 d.H).prod P, 0 ≤ Supply.kept d L (N p.2) p.1 ∧
    Supply.kept d L (N p.2) p.1 ≤ Supply.full d (N p.2) p.1 ∧ 0 ≤ Supply.meet d (N p.2) p.1

lemma fields (U : PriceUnits) (hN : Clocks P N) (hH : 0 < (d.H : ℝ)) (hL : 0 < L)
    (hw : ∀ᵐ ω ∂P, Integrable (d.weight (N ω)) (cuts 1 d.H))
    (hm : Integrable (fun ω => d.mass (N ω) univ) P) : Fields P N d L := by
  obtain ⟨x,c,y,hx,hc,hy,h⟩ := reader U hN d hH hL
  let ν := cuts 1 (d.H : ℝ)
  have hR : ∀ᵐ p ∂ν.prod P, x p = full d (N p.2) p.1 ∧ c p = kept d L (N p.2) p.1 ∧
      y p = meet d (N p.2) p.1 ∧ 0 ≤ c p ∧ c p ≤ x p ∧ 0 ≤ y p := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (inside_age d.H),
      Measure.quasiMeasurePreserving_snd.ae h] with p hp hr
    exact ⟨hr.full _ hp,hr.kept _ hp,hr.meet _ hp,hr.range _⟩
  have hs : Integrable (fun p => x p + y p) (ν.prod P) := by
    refine (integrable_prod_iff' (hx.add hy).aestronglyMeasurable).mpr ⟨?_,?_⟩
    · filter_upwards [hw,h] with ω hi hr
      refine hi.congr ((inside_age d.H).mono fun o ho => ?_)
      exact (congrArg₂ (· + ·) (hr.full o ho) (hr.meet o ho)).symm
    · refine hm.congr ?_
      filter_upwards [h] with ω hr
      unfold Cuts.Data.mass
      rw [setIntegral_univ]
      refine integral_congr_ae ((inside_age d.H).mono fun o ho => ?_)
      have a := hr.range o
      change d.weight (N ω) o = ‖x (o,ω) + y (o,ω)‖
      rw [Real.norm_of_nonneg (by linarith),hr.full o ho,hr.meet o ho]
      rfl
  have hc' : ∀ᵐ p ∂ν.prod P, 0 ≤ c p ∧ c p ≤ x p ∧ 0 ≤ y p := hR.mono fun p h => h.2.2.2
  have ix : Integrable x (ν.prod P) := hs.mono' hx.aestronglyMeasurable (hc'.mono fun p h => by
    rw [Real.norm_of_nonneg (h.1.trans h.2.1)]; linarith [h.2.2])
  have iy : Integrable y (ν.prod P) := hs.mono' hy.aestronglyMeasurable (hc'.mono fun p h => by
    rw [Real.norm_of_nonneg h.2.2]; linarith [h.1.trans h.2.1])
  have ic : Integrable c (ν.prod P) := ix.mono' hc.aestronglyMeasurable (hc'.mono fun p h => by
    rw [Real.norm_of_nonneg h.1]; exact h.2.1)
  refine ⟨ix.congr (hR.mono fun p h => h.1),ic.congr (hR.mono fun p h => h.2.1),
    iy.congr (hR.mono fun p h => h.2.2.1),hR.mono fun p h => ?_⟩
  rw [← h.1,← h.2.1,← h.2.2.1]
  exact h.2.2.2

omit [IsProbabilityMeasure P] in
lemma norm_one {Z : Ω → ℝ} {K : ℝ} (h : NormBound P Z 1 K) :
    Integrable Z P ∧ ∫ ω, Z ω ∂P ≤ K := by
  unfold NormBound at h
  rw [ENNReal.ofReal_one] at h
  refine ⟨memLp_one_iff_integrable.mp h.1,?_⟩
  refine le_trans ?_ h.2
  rw [lpNorm_one_eq_integral_norm (memLp_one_iff_integrable.mp h.1).aestronglyMeasurable]
  exact (le_abs_self _).trans (abs_integral_le_integral_abs)

/-- The row of one list from its three masses. -/
lemma make_row (h : Fields P N d L) {ρ K R D : ℝ}
    (ht : ∫ ω, d.mass (N ω) univ ∂P ≤ K) (hl : ∫ ω, d.loss (N ω) L ∂P ≤ D) (hR : 0 ≤ R)
    (ho : Refill.mass P N d ((bulk d.n d.H ρ)ᶜ ×ˢ univ) ≤ ENNReal.ofReal R) :
    Swap.Supply.Row (table P N d ρ L) K (R + D) := by
  let ν := cuts 1 (d.H : ℝ)
  let B := bulk d.n d.H ρ
  have hB : MeasurableSet B := bulk_meas _ _ _
  let π := ν.prod P
  have eU (V : Set Cut) : (ν.restrict V).prod P = π.restrict (V ×ˢ univ) := by
    rw [← Measure.prod_restrict,Measure.restrict_univ]
  let X := fun p : Cut × Ω => full d (N p.2) p.1
  let Y := fun p : Cut × Ω => meet d (N p.2) p.1
  let Z := fun p : Cut × Ω => kept d L (N p.2) p.1
  have hM : MeasurableSet (B ×ˢ (univ : Set Ω)) := hB.prod .univ
  have hc : (B ×ˢ (univ : Set Ω))ᶜ = Bᶜ ×ˢ univ := by ext p; simp
  have ex : (table P N d ρ L).x = ∫ p, X p ∂π := (integral_prod _ h.full).symm
  have ey : (table P N d ρ L).y = ∫ p, Y p ∂π := (integral_prod _ h.meet).symm
  have ec : (table P N d ρ L).bulkX = ∫ p in B ×ˢ univ, Z p ∂π := by
    rw [← eU B]
    exact (integral_prod _ (by rw [eU B]; exact h.kept.integrableOn)).symm
  have eb : (table P N d ρ L).bulkY = ∫ p in B ×ˢ univ, Y p ∂π := by
    rw [← eU B]
    exact (integral_prod _ (by rw [eU B]; exact h.meet.integrableOn)).symm
  have es : ∫ p, X p + Y p ∂π = ∫ ω, d.mass (N ω) univ ∂P := by
    simp only [Cuts.Data.mass,setIntegral_univ]
    exact integral_prod_symm _ (h.full.add h.meet)
  have el : ∫ p, X p - Z p ∂π = ∫ ω, d.loss (N ω) L ∂P :=
    integral_prod_symm _ (h.full.sub h.kept)
  have nx : 0 ≤ᵐ[π] X := h.range.mono fun p h => h.1.trans h.2.1
  have ny : 0 ≤ᵐ[π] Y := h.range.mono fun p h => h.2.2
  have nz : 0 ≤ᵐ[π] Z := h.range.mono fun p h => h.1
  have nd : 0 ≤ᵐ[π] fun p => X p - Z p := h.range.mono fun p h => sub_nonneg.mpr h.2.1
  have out : ∫ p in Bᶜ ×ˢ univ, X p + Y p ∂π ≤ R := by
    have hi : Integrable (fun p => X p + Y p) (π.restrict (Bᶜ ×ˢ univ)) :=
      (h.full.add h.meet).integrableOn
    have hn : 0 ≤ᵐ[π.restrict (Bᶜ ×ˢ univ)] fun p => X p + Y p :=
      ae_restrict_of_ae (nx.and ny |>.mono fun p h => add_nonneg h.1 h.2)
    refine (ENNReal.ofReal_le_ofReal_iff hR).mp ?_
    rw [ofReal_integral_eq_lintegral_ofReal hi hn]
    unfold Refill.mass at ho
    rwa [withDensity_apply _ (hB.compl.prod .univ)] at ho
  have sx := integral_add_compl hM h.full
  have sy := integral_add_compl hM h.meet
  rw [hc] at sx sy
  have so : ∫ p in Bᶜ ×ˢ univ, X p + Y p ∂π =
      (∫ p in Bᶜ ×ˢ univ, X p ∂π) + ∫ p in Bᶜ ×ˢ univ, Y p ∂π :=
    integral_add h.full.integrableOn h.meet.integrableOn
  have sd : ∫ p in B ×ˢ univ, X p - Z p ∂π =
      (∫ p in B ×ˢ univ, X p ∂π) - ∫ p in B ×ˢ univ, Z p ∂π :=
    integral_sub h.full.integrableOn h.kept.integrableOn
  have ld : ∫ p in B ×ˢ univ, X p - Z p ∂π ≤ ∫ p, X p - Z p ∂π :=
    setIntegral_le_integral (h.full.sub h.kept) nd
  have l₁ : (0:ℝ) ≤ ∫ p in B ×ˢ univ, X p - Z p ∂π :=
    integral_nonneg_of_ae (ae_restrict_of_ae nd)
  have l₂ : (0:ℝ) ≤ ∫ p in Bᶜ ×ˢ univ, X p ∂π := integral_nonneg_of_ae (ae_restrict_of_ae nx)
  have l₃ : (0:ℝ) ≤ ∫ p in Bᶜ ×ˢ univ, Y p ∂π := integral_nonneg_of_ae (ae_restrict_of_ae ny)
  have sp : ∫ p, X p + Y p ∂π = (∫ p, X p ∂π) + ∫ p, Y p ∂π := integral_add h.full h.meet
  change _ + _ = ∫ p, X p ∂π at sx
  change _ + _ = ∫ p, Y p ∂π at sy
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [ec]; exact integral_nonneg_of_ae (ae_restrict_of_ae nz)
  · rw [eb]; exact integral_nonneg_of_ae (ae_restrict_of_ae ny)
  · rw [ec,ex]; linarith
  · rw [eb,ey]; linarith
  · rw [ex,ey]; linarith
  · rw [ex,ey,ec,eb]; linarith

end TetrominoDeposition.Sh.Upright.Matching.Supply
