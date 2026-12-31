/-
Le Chen. T:sh-order, I13 R1. L:sh-i13. Simultaneous B3 control and domination.
Restriction argument from Sh.PositiveCuts.Density. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightPositiveCutsProofLaw

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped Classical NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Upright.Refill.First

open Graphical (Time Counts Clocks good)
open Shells Cuts
open Shells.Variables (Scales radius)
open Exchange (Cut cuts bulk sixOptions)
open Anchor (pre post)
universe u v
variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {S : Scales} {g : ℝ → ℝ} {d : Data} {m : Counts} {o : Cut}
  {C c K b ρ ζ ε γ L J : ℝ}

/-- At every positive quiet cut the same gradient event supplies both the
continuation bounds and the two ordinary witnesses. -/
structure Supported (d : Data) (n : Counts) (C b : ℝ) : Prop where
  valid : good n
  at_cut : ∀ o, contributes d n o →
    (d.atCut n o).Bounds (C*d.H) (cap b d.n) ∧ ∃ D, d.Evidence n o (cap b d.n) D

lemma gradient (hw : GradientBound.{u} S 4 (1/4) C b) (hJ : 0 < J) :
    OnRange.{u} S 4 (1/4) fun A _ _ P N d =>
      ∃ E : Set _, MeasurableSet E ∧ P.real Eᶜ ≤ A*d.n^(-J) ∧
        ∀ ω ∈ E, Supported d (N ω) C b := by
  obtain ⟨D,G,_,hG,h⟩ := hw
  obtain ⟨K,k,hK,hk,ht⟩ := h J hJ
  refine ⟨K,k,hK,hk,?_⟩
  intro d hn hd Ω _ P _ N hc
  obtain ⟨F,hsub,hF,hzero⟩ :=
    exists_measurable_superset_of_null (ae_iff.mp (Graphical.depth_and_good hc).2)
  refine ⟨N ⁻¹' G d ∩ Fᶜ,(hc.1 (hG d).1).inter hF.compl,?_,?_⟩
  · rw [compl_inter,compl_compl]
    refine (measureReal_union_le _ _).trans ?_
    rw [measureReal_def P F,hzero,ENNReal.toReal_zero,add_zero]
    exact ht d hn hd Ω P N hc
  · intro ω hω
    have hg : good (N ω) := Classical.byContradiction fun h' => hω.2 (hsub h')
    have hs := (hG d).2 hd _ hg hω.1
    exact ⟨hg,fun o ho => ⟨(hs.2 o ho.1).1,D,(hs.2 o ho.1).2 ho.2⟩⟩

lemma domination (hN : Clocks P N) (hd : d.Allowed S 4 (1/4))
    {E : Set Ω} {M : ℝ} (he : MeasurableSet E) (hw : ∀ ω ∈ E, Supported d (N ω) C b)
    (hm : 16*(4+cap b d.n)^2+2 ≤ M) :
    (mass P N d).restrict (univ ×ˢ E) ≤ ENNReal.ofReal M • ((cuts 1 d.H).prod P) := by
  let μ := (cuts 1 d.H).prod P
  let U : Set (Cut × Ω) := univ ×ˢ E
  have hu : MeasurableSet U := MeasurableSet.univ.prod he
  have hw' : ∀ᵐ x ∂μ, x ∈ U → ENNReal.ofReal (d.weight (N x.2) x.1) ≤ ENNReal.ofReal M := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ages d.H),quiet hN d] with x ht' hq
    intro hx
    have h := hw x.2 hx.2
    by_cases hp : 0 < d.weight (N x.2) x.1
    · obtain ⟨_,he'⟩ := (h.at_cut x.1
        ⟨⟨h.valid,ht',fun i => (hd.2.2.2.2.2 i).1,hq⟩,hp⟩).2
      exact ENNReal.ofReal_le_ofReal ((add_le_add he'.2.1 he'.2.2.1).trans hm)
    · rw [ENNReal.ofReal_of_nonpos (not_lt.mp hp)]
      exact bot_le
  refine Measure.le_iff.mpr fun s hs' => ?_
  rw [Measure.restrict_apply hs',mass,withDensity_apply _ (hs'.inter hu),smul_apply,
    smul_eq_mul]
  refine le_trans (lintegral_mono_ae (g := fun _ => ENNReal.ofReal M) ?_) ?_
  · filter_upwards [ae_restrict_of_ae hw',ae_restrict_mem (hs'.inter hu)] with x hx h
    exact hx h.2
  · rw [setLIntegral_const]
    exact mul_le_mul_right (measure_mono inter_subset_left) _

end TetrominoDeposition.Sh.Upright.Refill.First
