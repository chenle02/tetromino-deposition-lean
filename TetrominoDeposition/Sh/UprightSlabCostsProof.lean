/-
Le Chen. T:sh-order, I10e. P:sh-bar-count III.3. Book, Chapter 20. Simultaneous cost
bounds on both faces of every slab.
-/
module

public import TetrominoDeposition.Sh.UprightSlabCostsProofRestrict
public import TetrominoDeposition.Shells.Dual.Proof
public import TetrominoDeposition.Shells.Variables.Perspective
public import TetrominoDeposition.Cell.Bits

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Upright.Slab

open Graphical (Counts Time good regular ring Clocks)
open Shells Shells.Variables
open Cell (AxisZ)

open Dual
universe u
variable {S : Scales} {g : ℝ → ℝ} {F : Shape} {B₀ : ℝ}

lemma as_cone (hf : F.Valid S g B₀)
    (hmax : ∀ p, p*F.q-kappa g p ≤ F.slope*F.q-kappa g F.slope) :
    cone g F.q F.slope := by
  have hb := bddAbove_values hmax
  refine ⟨hf.q_pos,hf.slope_pos,hb,fun z hz => ?_⟩
  linarith only [phi_le hmax, value_le_phi hz F.slope]

lemma as_shape (hf : F.Valid S g B₀)
    (hmax : ∀ p, p*F.q-kappa g p ≤ F.slope*F.q-kappa g F.slope)
    (hout : ∀ x, F.q ≤ |x| → F.Φ 1 x = F.slope*|x|-kappa g F.slope)
    {t : ℝ} (ht : 0 < t) (x : ℝ) :
    shape g F.q F.slope t x = F.Φ t x := by
  rw [shape, ite_eq_right ht.ne', hf.at_ratio ht, continued]
  split_ifs with hx
  · have hlu : IsLUB (values g (x/t)) (F.Φ 1 (x/t)) := by
      simpa [values] using hf.cone 1 (x/t) one_pos (by simpa using hx)
    rw [phi, hlu.sSup_eq]
  · have hq : phi g F.q = F.slope*F.q-kappa g F.slope :=
      le_antisymm (phi_le hmax) (value_le_phi (bddAbove_values hmax) _)
    rw [hout _ (not_le.mp hx).le, hq]
    ring

lemma as_comparison (hf : F.Valid S g B₀)
    (hmax : ∀ p, p*F.q-kappa g p ≤ F.slope*F.q-kappa g F.slope)
    (hout : ∀ x, F.q ≤ |x| → F.Φ 1 x = F.slope*|x|-kappa g F.slope)
    {ε C T z y : ℝ} {k : ℕ} {e : Time} {n : Counts}
    (ha : OnAxis S (g 0) F ε C k (-((e:ℝ)+T)) T z y (Anchor.axis n)) :
    CostComparison S g F.q F.slope ε C k e T z y n := by
  intro a b hab hlt i j t d A
  have ht : 0 < t := sub_pos.mpr hlt
  obtain ⟨low,up⟩ := ha a b hab.1.1 hab.1.2.1 hab.2.1 (by linarith [hab.2.2]) hlt i j
  constructor
  · intro p hp hi hj
    rw [as_shape hf hmax hout ht]
    exact low p ⟨hp,hi,hj⟩
  · intro hx he
    obtain ⟨p,⟨hp,hi,hj⟩,hcost⟩ := up hx he
    refine ⟨p,hp,hi,hj, ?_⟩
    rw [mul_assoc (1+ε) t, ← (Shells.Costs.shape_cone hf ht hx).2]
    exact hcost

/-- Use one clock law to fix the constants. The event is on the record
itself and the failure estimate transfers to every realization. -/
theorem costs (paths : UprightPaths.{u}) (h : Dual.Standing S g) (hv : 0 ≤ g 0)
    (hj : OneScale.{u} (g 0) S) (ht : UniformTilt.{u} S g) (hb : PrescribedBins.{u} S g) :
    SlabCosts.{u} S g := by
  obtain ⟨Ω,_,P,_,N,_,hm⟩ := Cell.bits_exist.{u} 1
  have hn : Clocks P N := hm.1
  have hw := model hn
  obtain ⟨B₀,-,P₀,hP,hev⟩ := deterministicDual S g h
  obtain ⟨r₁,hr₁⟩ := eventually_atTop.mp hev
  intro ε hε
  obtain ⟨δ,r₀,hδ,-,hbox⟩ := box_costs hw paths h hv
    (hw.tilt paths h ht) hb (hw.short paths h hj)
    hε.1 (hε.2.trans (by norm_num)) hP
  obtain ⟨F,hV,hq,hsl,hmax,hout⟩ := hr₁ (max r₀ r₁) (le_max_right _ _)
  obtain ⟨C,k,hC,hk,hb⟩ := hbox F B₀ (max r₀ r₁) (le_max_left _ _) hV hq hsl hmax
  obtain ⟨C',hC',hs⟩ := slab_sum h.physical hC hb
  refine ⟨F.q,F.slope,C'+1,k,as_cone hV hmax,by linarith only [hC'],hk,?_⟩
  intro e T z y hT hy
  let a := -((e:ℝ)+T)
  obtain ⟨A,hA,hloc,hin,hok⟩ := slab_event (w := g 0) (ε := ε) (C := C')
    (a := a) (y := z) (k := k) h.physical hV hδ hT hy
  refine ⟨Anchor.axis ⁻¹' A,Anchor.axis_meas hA,?_,?_,?_⟩
  · intro n m hn' hm' he
    exact local_clocks (e := e) (T := T) hloc hn' hm' he
  · intro Θ _ Q _ N' hn'
    rw [show Q.real {ω | N' ω ∉ Anchor.axis ⁻¹' A} = P.real {ω | Anchor.axis (N ω) ∉ A}
      from clock_failure hn hn' hA]
    refine (restrict_failure (e := e) (T := T) hn hA hloc).trans ?_
    refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
      ((hs T a z y hT hy).trans (mul_le_mul_of_nonneg_right (by linarith only []) (Real.exp_pos _).le))
    filter_upwards [hw.regular] with ω hw' hbad hfit
    exact hbad (hin _ hw' hfit)
  · intro n hgood han
    exact as_comparison hV hmax hout (hok _ (Anchor.axis_regular hgood.1) han)

end TetrominoDeposition.Sh.Upright.Slab

namespace TetrominoDeposition.Sh

/-- The depth bound counts decisions directly, so the fixed-tail premise can be left unused. -/
theorem uprightSlabCosts.{u} : UprightSlabCosts.{u} := by
  intro paths S g h hv _tails hj ht hb
  exact Upright.Slab.costs paths h hv hj ht hb

end TetrominoDeposition.Sh
