/- Le Chen. One draw for each dyadic level. -/
module

public import TetrominoDeposition.Sh.SquareMatch.Assembly.Design
public import TetrominoDeposition.Exchange.Radii.Pool
public import TetrominoDeposition.Exchange.OptionsScales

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

open Anchor
open Cell (Tag fillAt)

variable {A A' : Type} [MeasurableSpace A] [MeasurableSpace A']
  {B : Swap.Setting} {F : Design} {M : Swap.Space}
  {v p C r σ η : ℝ} {κ : Measure A} {κ' : Measure A'}

/-- The same measurable successes must work for all admitted fillings. -/
def Rewards (B : Swap.Setting) (F : Design) (v r p σ : ℝ) (κ : Measure A)
    (c : Clock × Clock → A → Clock × Clock) (G : Set (Clock × Clock)) (X : Clock × Clock) : Prop :=
  X ∈ G →
  ∀ (L R : ℝ) (d : Bool → Data) (m : Bool → Counts) (o : Bool → Cut),
  let s := fun k => Refill.trial (d k) (m k) (o k)
  0 < L → 5*L ≤ F.τ * B.S.B r →
  (∀ k, Sees (side k X).1 (s k) ∧ Ready B.S r L F.τ R (s k) ∧
    Refill.Tests B.S (d k) (m k) (o k) r F.D₀ F.ξ F.ξ' B.w) →
  Admitted F.E F.Φ B.S v r B.D B.h R (values X) →
  ∃ H : Set A, MeasurableSet H ∧ ENNReal.ofReal p ≤ κ H ∧
    ∀ a ∈ H, ∀ f : Copies,
    Admitted F.E F.Φ B.S v r B.D B.h R (fillAt (Match.hole B.S r B.D B.h) (values X) f) →
    ∀ (k l : Bool) (m' : Counts), let t := Refill.trial (d k) m' (o k)
      t.Valid → t.Quiet →
      Sees (Match.assigned B.S r B.D
        (fillAt (Match.hole B.S r B.D B.h) (values (c X a)) f) k l) t →
      let V := windows B.S r B.D B.h B.w
      V.Fits t ∧ V.Catches t L ∧ Swap.Trial.Arrays V (s l) t ∧
        ∀ J, |t.best J - (s k).best J - σ * B.S.B r| ≤ B.S.B r

lemma draw {f : A' → A} {c : Clock × Clock → A → Clock × Clock}
    {G : Set (Clock × Clock)} {X : Clock × Clock} (hf : MeasurePreserving f κ' κ)
    (H : Rewards B F v r p σ κ c G X) :
    Rewards B F v r p σ κ' (Radii.drawn f c) G X := by
  intro hX L R d m o s h1 h2 h3 h4
  obtain ⟨J,m1,m2,m3⟩ := H hX L R d m o h1 h2 h3 h4
  refine ⟨f ⁻¹' J,hf.measurable m1,?_,fun a ha => m3 (f a) ha⟩
  rwa [hf.measure_preimage m1.nullMeasurableSet]

structure Packet (B : Swap.Setting) (F : Design) (M : Swap.Space) (v : ℝ) (n : ℕ)
    (p C η : ℝ) (κ : Measure A) (c : Swap.Changes A)
    (extra : ℕ → Set (Clock × Clock)) : Prop where
  changes : Swap.ChangesAt B M n κ c C
  strips : ∀ j ∈ Swap.levels n B.ρ, Swap.Setting.Extra M j η (extra j)
  works : ∀ j ∈ Swap.levels n B.ρ, ∃ σ, ∀ᵐ X ∂M.fresh, Rewards B F v (radius j) p σ κ (c j) (extra j) X

/-- The product is finite, even if the auxiliary spaces depend on the radius. -/
theorem pooled (hM : M.Law) (hr : B.ρ ∈ Ioo 0 (1/2)) (choice : Chosen.{u} B F M v)
    (hη : η ∈ Ioo 0 1) :
    ∃ p C r₀ : ℝ, p ∈ Ioc 0 1 ∧ 0 < C ∧ B.S.t₀ ≤ r₀ ∧
    ∀ n : ℕ, 1 ≤ (n : ℝ) → r₀ ≤ (n : ℝ) ^ (1-B.ρ/2) →
      ∃ (R : Type) (_ : MeasurableSpace R) (κ : Measure R) (_ : IsProbabilityMeasure κ)
        (c : Swap.Changes R) (extra : ℕ → Set (Clock × Clock)),
        Packet B F M v n p C η κ c extra := by
  obtain ⟨p,C,r₀,hp,hC,hr₀,H⟩ := choice.change η hη
  refine ⟨p,C,r₀,hp,hC,hr₀,fun n hn hR => ?_⟩
  let I := ↥(Swap.levels n B.ρ)
  choose σ R mR κ hκ pts c hAdds _ hLaw G hG hprob hstrips hX using fun i : I =>
    H (radius i.val) (hR.trans (radius_range (by linarith [hr.2]) hn
      (show i.val ∈ Variables.indices (1-B.ρ/2) (1-B.ρ/4) n from i.property)).1)
  let : ∀ i, MeasurableSpace (R i) := mR
  let : ∀ i, IsProbabilityMeasure (κ i) := hκ
  let : IsProbabilityMeasure M.μ := hM.1
  let : IsProbabilityMeasure M.fresh := by unfold Swap.Space.fresh; infer_instance
  let R' := ∀ i, R i
  let K := Measure.pi κ
  have hf (i : I) : MeasurePreserving (eval i) K (κ i) := measurePreserving_eval κ i
  let c' : Swap.Changes R' := fun j => if hj : j ∈ Swap.levels n B.ρ then
    Radii.drawn (eval (⟨j,hj⟩ : I)) (c ⟨j,hj⟩) else fun X _ => X
  let extra := fun j => if hj : j ∈ Swap.levels n B.ρ then G ⟨j,hj⟩ else ∅
  refine ⟨R',inferInstance,K,inferInstance,c',extra,?_,?_,?_⟩
  · intro j hj
    simp only [c',dite_eq_left hj]
    exact ⟨⟨_,Radii.drawn_adds (hf ⟨j,hj⟩).measurable (hAdds ⟨j,hj⟩)⟩,
      Radii.drawn_law (hf ⟨j,hj⟩) (hAdds ⟨j,hj⟩).meas (hLaw ⟨j,hj⟩)⟩
  · intro j hj
    simp only [extra,dite_eq_left hj]
    exact ⟨hG ⟨j,hj⟩,hprob ⟨j,hj⟩,hstrips ⟨j,hj⟩⟩
  · intro j hj
    simp only [c',extra,dite_eq_left hj]
    exact ⟨σ ⟨j,hj⟩,(hX ⟨j,hj⟩).mono fun _ h => draw (hf ⟨j,hj⟩) h⟩

end TetrominoDeposition.Sh.SquareMatch.Build
