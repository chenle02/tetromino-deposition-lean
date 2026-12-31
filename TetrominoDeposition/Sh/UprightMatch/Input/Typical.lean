/-
Le Chen. T:sh-order, I14c, the input of J2. Every almost sure
statement is taken before the auxiliary sample is fixed.
-/
module

public import TetrominoDeposition.Sh.UprightMatch.Input.Views
public import TetrominoDeposition.Sh.UprightMatch.Input.Pool
public import TetrominoDeposition.Sh.Swap.Almost

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Function Set
open scoped Classical ENNReal

namespace TetrominoDeposition.Sh.Upright.Matching.Build

open Shells Exchange Graphical
open Shells.Variables (Scales Readers radius side assign)
open Cell (AxisZ Copies Tag fillAt)
open Upright.Cuts (Data eta)

universe u

variable {t : Swap.Trial} {F : Design} {G : Set Pairs} {τ : Measure Cut}
  {j : ℕ} {x y : Pairs} {v : ℝ}

variable {A : Type} [MeasurableSpace A] {κ : Measure A} {c : Swap.Changes A}
  {C p η : ℝ} {extra : ℕ → Set (Clock × Clock)}

structure Point (t : Swap.Trial) (F : Design) (G : Set Pairs) (x : Pairs) : Prop where
  plain : Plain t F G x
  direct : Sound t x
  swapped : ∀ j, Sound t (t.M.swap t.T (t.B.box j) x)

structure Stable (t : Swap.Trial) (F : Design) (G : Set Pairs) (x : Pairs) : Prop where
  point : Point t F G x
  filled : ∀ j, ∀ᵐ f ∂t.M.fresh, Point t F G ((patch t j).fill x f) ∧
    t.viewAt ((patch t j).fill x f) = fillAt (t.B.hole j) (t.viewAt x) (values f)

structure Typical (t : Swap.Trial) (F : Design) (G : Set Pairs) (v p : ℝ)
    (κ : Measure A) (c : Swap.Changes A) (extra : ℕ → Set (Clock × Clock)) (x : Pairs) : Prop where
  xgood : Stable t F G x
  changed : ∀ j ∈ t.indices, ∀ᵐ a ∂κ, t.exactAt c j x a ∧ Stable t F G (t.change c j x a)
  rewards : ∀ j ∈ t.indices, Rewards t.B F v (radius j) p κ (c j) (extra j) (t.lenses x)

variable [IsProbabilityMeasure τ]

lemma stable_ae (hm : t.M.Law) (ha : t.Allowed)
    (op : Exchange.Operations t.M.C t.T G (t.M.swap t.T) (t.M.fill t.T))
    (law : Exchange.OperationLaws t.M.C t.T G (t.M.swap t.T) (t.M.fill t.T) t.M.μ τ)
    (hi : ∀ᵐ x ∂Ordered.jointLaw τ t.M.μ, t.InteriorCuts x)
    (hc : Chosen.{u} t.B F t.M v) :
    ∀ᵐ x ∂Ordered.jointLaw τ t.M.μ, Stable t F G x := by
  have := hm.1
  have hν : IsProbabilityMeasure t.M.fresh := by unfold Swap.Space.fresh; infer_instance
  let Q := Ordered.jointLaw τ t.M.μ
  have hsound : ∀ᵐ x ∂Q, Sound t x := by
    have hn := (depth_and_good hm.2.1).2
    have hh : ∀ᵐ y ∂t.M.fresh, ∀ k, good (Swap.counts (side k y)) := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hn,
        Measure.quasiMeasurePreserving_snd.ae hn] with y hy hz k
      cases k <;> assumption
    filter_upwards [law.full,hi,pure_joint hm,Measure.quasiMeasurePreserving_snd.ae hh]
      with x hx hxi hp hg
    exact sound op ha hx hxi hp hg
  have hp : ∀ᵐ x ∂Q, Point t F G x := by
    have hs (j : ℕ) := (law.swap_law (t.B.box j)).quasiMeasurePreserving.ae hsound
    filter_upwards [plain hm law hc,hsound,ae_all_iff.mpr hs] with x hx hy hz
    exact ⟨hx,hy,hz⟩
  have hfill (j : ℕ) := Measure.ae_ae_of_ae_prod
    (((law.fill_law (t.B.hole j)).quasiMeasurePreserving.ae hp).and (law.fresh (t.B.hole j)))
  filter_upwards [hp,ae_all_iff.mpr hfill] with x hx hy
  exact ⟨hx,hy⟩

/-- The density of the changes carries null sets to null sets, so the changed
clocks are typical for almost every auxiliary sample. -/
theorem typical_ae [IsProbabilityMeasure κ] (hm : t.M.Law) (hg : t.B.Geometry)
    (ha : t.Allowed) (op : Exchange.Operations t.M.C t.T G (t.M.swap t.T) (t.M.fill t.T))
    (law : Exchange.OperationLaws t.M.C t.T G (t.M.swap t.T) (t.M.fill t.T) t.M.μ τ)
    (hi : ∀ᵐ x ∂Ordered.jointLaw τ t.M.μ, t.InteriorCuts x)
    (hc : Chosen.{u} t.B F t.M v) (h : Packet t.B F t.M v t.n p C η κ c extra) :
    ∀ᵐ x ∂Ordered.jointLaw τ t.M.μ, Typical t F G v p κ c extra x := by
  have := hm.1
  have hp := stable_ae hm ha op law hi hc
  have changed (j : t.indices) : ∀ᵐ x ∂Ordered.jointLaw τ t.M.μ,
      ∀ᵐ a ∂κ, t.exactAt c j x a ∧ Stable t F G (t.change c j x a) := by
    obtain ⟨_,H⟩ := (h.changes j j.2).1
    have hd := Swap.Trial.change_law (t := t) (j := j) hm h.changes j.2 (τ.prod τ)
    have ht := Measure.ae_ae_of_ae_prod (ae_of_ae_map
      (Swap.Trial.change_meas (t := t) (j := j) (c := c) hm H.meas).aemeasurable
      ((Measure.absolutelyContinuous_of_le_smul hd).ae_le hp))
    filter_upwards [Swap.Trial.exact_ae (t := t) (j := j) hm hg op law h.changes j.2,ht]
      with x hx hy
    exact hx.and hy
  have rewards (j : t.indices) : ∀ᵐ x ∂Ordered.jointLaw τ t.M.μ,
      Rewards t.B F v (radius j) p κ (c j) (extra j) (t.lenses x) :=
    SquareMatch.Build.lenses_ae (t := t) hm (h.works j j.2)
  filter_upwards [hp,ae_all_iff.mpr changed,ae_all_iff.mpr rewards] with x hx hy hz
  exact ⟨hx,fun j hj => hy ⟨j,hj⟩,fun j hj => hz ⟨j,hj⟩⟩

end TetrominoDeposition.Sh.Upright.Matching.Build
