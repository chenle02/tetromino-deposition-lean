/- Le Chen. The square law has no launches on the unused stream. -/
module

public import TetrominoDeposition.Sh.SquareMatch.Assembly.Pool
public import TetrominoDeposition.Sh.Swap.Density
public import TetrominoDeposition.Exchange.Radii.Paths

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Function Set
open scoped Classical ENNReal

namespace TetrominoDeposition.Sh.SquareMatch.Build

open Shells Exchange Graphical
open Shells.Variables (Scales Readers radius side assign)
open Cell (AxisZ Copies)
open Cuts (Data)

universe u

open Anchor Shells.Fresh

variable {M : Swap.Space} {t : Swap.Trial} {G : Set Pairs} {τ : Measure Cut}

def Silent (X : AxisZ) : Prop := ∀ t i, ¬ Launch X t (i,false)

def EmptyStream (x : Cell.RecordZ) := ∀ i : ℤ, ∀ n : ℕ, x (i,false) n = 0

lemma silent (hm : M.Law) : ∀ᵐ x ∂M.μ, Silent x.1 := by
  have := hm.1
  have hc := M.reads hm
  let Q := M.μ.map (Cell.stored Swap.counts (fun _ => full))
  have : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff (Cell.stored_meas hc.clocks).aemeasurable).mpr hm.1
  have hQ : ∀ᵐ x ∂Q, EmptyStream x := by
    have he : MeasurableSet {x | EmptyStream x} :=
      test_forall fun i => test_forall fun l => measurableSet_eq_fun
        ((measurable_pi_apply (l : Time)).comp (measurable_pi_apply (i,false))) measurable_const
    exact (ae_map_iff (Cell.stored_meas hc.clocks).aemeasurable he).mpr
      (ae_of_all _ fun x i n => by
        change ((Cell.fieldOf (Swap.counts x) full (i,false) n : ℕ) : ℤ) = 0
        simp [Cell.fieldOf,Cell.stream,Cell.splitAt,Cell.splitCount,Cell.hits,full])
  have hv : MeasurePreserving Subtype.val M.μ (Q.prod Q) := ⟨measurable_subtypeVal,hc.law⟩
  filter_upwards [hv.quasiMeasurePreserving.fst.ae hQ,hv.quasiMeasurePreserving.snd.ae hQ]
    with x hx hy t i
  let y := if 0 < t then x.1.1 else x.1.2
  have h : Half y ∧ EmptyStream y := by
    unfold y
    split
    · exact ⟨(regular_iff.mp x.2).1,hx⟩
    · exact ⟨(regular_iff.mp x.2).2,hy⟩
  have ch := Match.half_channel h.1 (i,false)
  have hn : y (i,false) (|t|).toNNReal ≤ 0 :=
    (ch.mono (Nat.le_ceil _)).trans_eq (h.2 i _)
  intro launch
  have hz := launch.2
  exact Nat.not_lt_zero _ (hz.trans_eq (Int.toNat_eq_zero.mpr hn))

structure Plain (t : Swap.Trial) (F : Design) (G : Set Pairs) (x : Pairs) : Prop where
  clean : x ∈ G
  good : t.viewAt x ∈ F.G
  only : ∀ k, Silent (side k (t.viewAt x))
  faces : ∀ j k z, ¬ Launch (side k (t.viewAt x)) (-(t.B.h*radius j)) z ∧
    ¬ Launch (side k (t.viewAt x)) (t.B.h*radius j) z

lemma lenses_ae [IsProbabilityMeasure τ] (hm : t.M.Law)
    {P : Clock × Clock → Prop} (hp : ∀ᵐ v ∂t.M.fresh, P v) :
    ∀ᵐ x ∂Ordered.jointLaw τ t.M.μ, P (t.lenses x) := by
  have := hm.1
  exact Radii.lens_ae (A := t.T) (t.M.reads hm) t.M.translates hm.2.2.2.1 hp

lemma plain [IsProbabilityMeasure τ] (hm : t.M.Law)
    (law : OperationLaws t.M.C t.T G (t.M.swap t.T) (t.M.fill t.T) t.M.μ τ)
    {F : Design} {v : ℝ} (hc : Chosen.{u} t.B F t.M v) :
    ∀ᵐ x ∂Ordered.jointLaw τ t.M.μ, Plain t F G x := by
  have := hm.1
  have only : ∀ᵐ y ∂t.M.fresh, ∀ k, Silent (side k (values y)) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (silent hm),
      Measure.quasiMeasurePreserving_snd.ae (silent hm)] with y hy hz k
    cases k <;> assumption
  have faces (a : ℝ) : ∀ᵐ y ∂t.M.fresh, ∀ k z, ¬ Launch (side k (values y)) a z := by
    have h := Radii.quiet_clock (t.M.reads hm) a
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h,
      Measure.quasiMeasurePreserving_snd.ae h] with y hy hz k
    cases k <;> assumption
  have pass (j : ℕ) := (faces (-(t.B.h * radius j))).and (faces (t.B.h * radius j))
  filter_upwards [law.full,lenses_ae (t := t) hm hc.ae,lenses_ae (t := t) hm only,
    lenses_ae (t := t) hm (ae_all_iff.mpr pass)] with x hx hv ho hf
  exact ⟨hx,hv,ho,fun j k z => ⟨(hf j).1 k z,(hf j).2 k z⟩⟩

end TetrominoDeposition.Sh.SquareMatch.Build
