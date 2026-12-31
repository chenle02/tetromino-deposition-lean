/- Le Chen. J1–J3. J2. Read back the actual change at the cuts. -/
module

public import TetrominoDeposition.Sh.Swap.Density
public import TetrominoDeposition.Exchange.Radii.Guard

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.Swap

open Graphical Shells Anchor Exchange
open Shells.Variables (Scales radius side)

namespace Trial

variable {t : Trial} {j : ℕ} {R : Type} [MeasurableSpace R]
  {κ : Measure R} {c : Changes R} {C : ℝ} {G : Set Pairs} {τ : Measure Cut}

def outerBox (t : Trial) (j : ℕ) := Match.hole t.B.S (radius j) t.B.D 2

def out (t : Trial) (c : Changes R) (j : ℕ) (x : Pairs) (a : R) :=
  Radii.output t.M.translates t.T (t.M.fill t.T) (t.outerBox j) (c j) (x,a)

def exactAt (t : Trial) (c : Changes R) (j : ℕ) (x : Pairs) (a : R) : Prop :=
  t.change c j x a = t.out c j x a ∧
    t.lenses (t.change c j x a) = c j (t.lenses x) a

omit [MeasurableSpace R] in
lemma exact_of_kept {x : Pairs} {a : R}
    (op : Operations t.M.C t.T G (t.M.swap t.T) (t.M.fill t.T)) (hx : x ∈ G)
    (hk : (x,a) ∈ Radii.Kept t.M.translates t.T (t.M.fill t.T) (t.outerBox j) (c j)) :
    t.exactAt c j x a := by
  let v := c j (t.lenses x) a
  let y := t.M.fill t.T (t.outerBox j) x v
  have hy : y ∈ G := (op.fill_good _ _ _ hx).1
  have he : y.1 = x.1 := (op.cuts _ _ _).2
  have hr : t.lenses y = v := hk
  have hb := Radii.back_lens t.M.translates (A := t.T) (op.quiet y hy)
  have e : t.change c j x a = y := by
    change (x.1,Radii.back t.M.translates t.T x.1 v) = y
    rw [← he,← hr]
    exact Prod.ext rfl hb
  unfold exactAt
  rw [e]
  exact ⟨by rw [out,Radii.output,ite_eq_left hk]; rfl,hr⟩

lemma exact_ae [IsProbabilityMeasure τ] [IsProbabilityMeasure κ]
    (hM : t.M.Law) (hg : t.B.Geometry)
    (op : Operations t.M.C t.T G (t.M.swap t.T) (t.M.fill t.T))
    (law : OperationLaws t.M.C t.T G (t.M.swap t.T) (t.M.fill t.T) t.M.μ τ)
    (hc : ChangesAt t.B t.M t.n κ c C) (hj : j ∈ t.indices) :
    ∀ᵐ x ∂Ordered.jointLaw τ t.M.μ, ∀ᵐ a ∂κ, t.exactAt c j x a := by
  have hm := hM.1
  obtain ⟨⟨pts,H⟩,hd⟩ := hc j hj
  let K := Radii.Kept t.M.translates t.T (t.M.fill t.T) (t.outerBox j) (c j)
  have hK : MeasurableSet K := Radii.kept_meas t.M.translates hM.2.2.2.1 op H.meas
  have hm' : MeasurableSet {x | ∀ᵐ a ∂κ, (x,a) ∈ K} := by
    simp only [ae_iff]
    exact (measurable_measure_prodMk_left (ν := κ) hK.compl) (measurableSet_singleton 0)
  have hr : 0 < radius j := by unfold radius; positivity
  have hh : t.B.h < 1/2 := by linarith [hg.2.2.1.2]
  have hw : 0 ≤ t.B.S.W (radius j) := sq_nonneg _
  have key : ∀ᵐ x ∂Ordered.jointLaw τ t.M.μ, ∀ᵐ a ∂κ, (x,a) ∈ K := by
    apply (Measure.ae_prod_iff_ae_ae hm').2
    filter_upwards [Radii.clean_ae (Space.reads hM) t.M.translates hM.2.2.2.1 op law,
      Measure.ae_ae_of_ae_prod law.full] with o ho hG
    have h1 := ae_of_ae_map H.meas.aemeasurable
      ((Measure.absolutelyContinuous_of_le_smul hd).ae_le ho)
    have h2 := (Radii.lens_law (A := t.T) (Space.reads hM) t.M.translates hM.2.2.2.1 o
      ).quasiMeasurePreserving.ae (Measure.ae_ae_of_ae_prod h1)
    filter_upwards [hG,h2] with X hx hX
    filter_upwards [hX] with a ha
    exact (Radii.kept_iff (b := t.B.hole j) t.M.translates op hx
      (Radii.adds_added hr hh hw H _ a)).2 ha
  filter_upwards [key,law.full] with x hx hG
  exact hx.mono fun _ ha => exact_of_kept op hG ha

end Trial

end TetrominoDeposition.Sh.Swap
