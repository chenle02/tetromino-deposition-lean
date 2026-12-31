/-
Le Chen. T:sh-order, I14c, the input of J2. The systems at
almost every pair of clocks, and the two-sided axes which show them.
-/
module

public import TetrominoDeposition.Sh.UprightMatch.Input.Design
public import TetrominoDeposition.Sh.UprightFirstProofRead
public import TetrominoDeposition.Sh.UprightPositiveCutsProofAdmissible
public import TetrominoDeposition.Sh.SquareMatch.Assembly.Pure
public import TetrominoDeposition.Sh.Swap.Bulk
public import TetrominoDeposition.Exchange.Radii.Paths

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

/-- No launch at a cut or on a window face, and the exceptional set of IV.2 avoided. -/
structure Plain (t : Swap.Trial) (F : Design) (G : Set Pairs) (x : Pairs) : Prop where
  clean : x ∈ G
  good : t.viewAt x ∈ F.G
  faces : ∀ j k z, ¬ Launch (side k (t.viewAt x)) (-(t.B.h*radius j)) z ∧
    ¬ Launch (side k (t.viewAt x)) (t.B.h*radius j) z

lemma plain [IsProbabilityMeasure τ] (hm : t.M.Law)
    (law : Exchange.OperationLaws t.M.C t.T G (t.M.swap t.T) (t.M.fill t.T) t.M.μ τ)
    (hc : Chosen.{u} t.B F t.M v) :
    ∀ᵐ x ∂Ordered.jointLaw τ t.M.μ, Plain t F G x := by
  have := hm.1
  have faces (a : ℝ) : ∀ᵐ y ∂t.M.fresh, ∀ k z, ¬ Launch (side k (values y)) a z := by
    have h := Radii.quiet_clock (t.M.reads hm) a
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h,
      Measure.quasiMeasurePreserving_snd.ae h] with y hy hz k
    cases k <;> assumption
  have pass (j : ℕ) := (faces (-(t.B.h * radius j))).and (faces (t.B.h * radius j))
  filter_upwards [law.full,SquareMatch.Build.lenses_ae (t := t) hm hc.ae,
    SquareMatch.Build.lenses_ae (t := t) hm (ae_all_iff.mpr pass)] with x hx hv hf
  exact ⟨hx,hv,fun j k z => ⟨(hf j).1 k z,(hf j).2 k z⟩⟩

lemma pure_joint [IsProbabilityMeasure τ] (hm : t.M.Law) :
    ∀ᵐ x ∂Ordered.jointLaw τ t.M.μ, Pure x := by
  have := hm.1
  have h := (Swap.Space.reads hm).half
  have h1 : ∀ᵐ v ∂t.M.μ.prod t.M.μ, ∀ k : Bool, (side k v).1.2 =
      Cell.storeField (Cell.fieldOf (Swap.counts (side k v)) full) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h,
      Measure.quasiMeasurePreserving_snd.ae h] with v h1 h2 k
    cases k <;> assumption
  exact Measure.quasiMeasurePreserving_snd.ae h1

/-- Test 1 after either the empty list or the single swap. -/
lemma admits (op : Exchange.Operations t.M.C t.T G (t.M.swap t.T) (t.M.fill t.T))
    (hρ : t.B.ρ < 1/2) (hn : 1 ≤ (t.n : ℝ)) (ht : AllTests t.B F v t.n)
    (hx : Plain t F G x) (hj : j ∈ t.indices) (hs : x ∈ t.shells j) :
    Admitted F.E F.Φ t.B.S v (radius j) t.B.D t.B.h ((t.n : ℝ)^(6 : ℝ)) (t.viewAt x) := by
  intro k l
  obtain ⟨hreg,hsome⟩ := Radii.assigned_regular (S := t.B.S) (r := radius j) (D := t.B.D)
    t.M.translates op hx.clean k l
  refine ⟨hreg,fun z => ⟨fun ha => ?_,fun ha => ?_⟩,?_⟩
  · obtain ⟨e,he⟩ := hsome _ z ha
    exact (hx.faces j e z).1 he
  · obtain ⟨e,he⟩ := hsome _ z ha
    exact (hx.faces j e z).2 he
  · obtain ⟨L,hL,he⟩ := Radii.assigned_assign t.B.S t.B.D j (t.viewAt x) k l
    obtain ⟨h₁,h₂⟩ := radius_range (d := 1-t.B.ρ/2) (e := 1-t.B.ρ/4) (by linarith) hn hj
    rw [he]
    exact ht j h₁ h₂ _ hx.good hs L hL k

def Sound (t : Swap.Trial) (x : Pairs) : Prop :=
  Pure x ∧ ∀ k, Windows.Admissible (original t x k)

lemma sound (op : Exchange.Operations t.M.C t.T G (t.M.swap t.T) (t.M.fill t.T))
    (ha : t.Allowed) (hx : x ∈ G) (hi : t.InteriorCuts x) (hp : Pure x)
    (h : ∀ k, good (Swap.counts (side k x.2))) : Sound t x := by
  refine ⟨hp,fun k => ?_⟩
  have ho := hi k
  have hT : ((data t k).H : ℝ) = t.T := time_coe t
  refine Refill.First.admissible ⟨h k,?_,fun i => ((ha k).2 i).1,fun i => ?_⟩
  · change (side k x.1).1 ∈ Ioo 0 ((data t k).H : ℝ)
    rwa [hT]
  · have hq : ¬ Launch (side k x.2).1 ((side k x.1).1 - t.T) (i,true) := by
      cases k
      · exact (op.quiet x hx (i,true)).2
      · exact (op.quiet x hx (i,true)).1
    rw [Swap.true_launch _ _ (sub_nonpos.mpr ho.2.le),neg_sub,← hT] at hq
    exact hq

/-- The system of the assignment (k,l) is read from the exchanged axes. -/
lemma sees_assigned (op : Exchange.Operations t.M.C t.T G (t.M.swap t.T) (t.M.fill t.T))
    (hx : x ∈ G) (h : Pure x) (h' : Pure (t.M.swap t.T (t.B.box j) x)) (k l : Bool) :
    Sees (Exchange.Match.assigned t.B.S (radius j) t.B.D (t.viewAt x) k l)
      (assigned t j x k l) := by
  rw [← view_assigned op hx]
  refine sees ?_ k
  split
  · exact h
  · exact h'

end TetrominoDeposition.Sh.Upright.Matching.Build
