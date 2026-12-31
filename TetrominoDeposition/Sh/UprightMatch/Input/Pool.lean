/-
Le Chen. T:sh-order, I14c, the input of J2. W1 and W3 at one radius give
one event of the randomness for all originals and all admitted fillings. The
finitely many radii of one size share a product space.
-/
module

public import TetrominoDeposition.Sh.UprightMatch.Input.Design
public import TetrominoDeposition.Sh.UprightMatch.Input.Shells
public import TetrominoDeposition.Exchange.Radii.Pool
public import TetrominoDeposition.Exchange.MatchHole
public import TetrominoDeposition.Exchange.OptionsScales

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

open Exchange.Match (stripLines)
open Shells.Lines (Datum)
open SquareMatch.Build (high countHigh high_prob clocks)

variable {A A' : Type} [MeasurableSpace A] [MeasurableSpace A']
  {B : Swap.Setting} {F : Design} {M : Swap.Space}
  {v p C r η : ℝ} {κ : Measure A} {κ' : Measure A'}

/-- The same measurable successes must work for all admitted fillings. The
lines and the additions no longer appear. -/
def Rewards (B : Swap.Setting) (F : Design) (v r p : ℝ) (κ : Measure A)
    (c : Clock × Clock → A → Clock × Clock) (G : Set (Clock × Clock)) (X : Clock × Clock) : Prop :=
  X ∈ G → ∀ (O : Originals) (L R : ℝ), O.Pass (F.at B) B.S v r L R (values X) →
  ∃ H : Set A, MeasurableSet H ∧ ENNReal.ofReal p ≤ κ H ∧
    ∀ a ∈ H, ∀ f : Copies,
    Admitted F.E F.Φ B.S v r B.D B.h R
      (fillAt (Exchange.Match.hole B.S r B.D B.h) (values X) f) →
    ∀ (k l : Bool) (t : System), O.Assigned (F.at B) B.S r (values (c X a)) f k l t →
      let V := pair B.S r B.D B.h B.w
      Windows.Fits V t ∧ Windows.Catches V t L ∧ Arrays V (O.system l) t

lemma draw {f : A' → A} {c : Clock × Clock → A → Clock × Clock}
    {G : Set (Clock × Clock)} {X : Clock × Clock} (hf : MeasurePreserving f κ' κ)
    (H : Rewards B F v r p κ c G X) :
    Rewards B F v r p κ' (Radii.drawn f c) G X := by
  intro hX O L R hP
  obtain ⟨J,m1,m2,m3⟩ := H hX O L R hP
  refine ⟨f ⁻¹' J,hf.measurable m1,?_,fun a ha => m3 (f a) ha⟩
  rwa [hf.measure_preimage m1.nullMeasurableSet]

lemma side_values (X : Clock × Clock) (k : Bool) : side k (values X) = (side k X).1 := by
  cases k <;> rfl

/-- The additions in the form of the common hypotheses of W2 and W3. -/
lemma added {S : Scales} {D : ℝ} {pts : Clock × Clock → A → Bool → Set (ℝ × Tag)}
    {c : Clock × Clock → A → Clock × Clock} (H : Exchange.Match.Adds S r D pts c)
    (hs : ∀ X a k, ∀ u ∈ pts X a k, u.2.2 = true ∧
      ∃ i, u.1 ∈ Ioo (Exchange.Match.stripStart r i)
        (Exchange.Match.stripStart r i + Exchange.Match.stripSpan i*r))
    (X : Clock × Clock) (a : A) :
    Exchange.Match.Added S r D (pts X a) (values X) (values (c X a)) where
  regular k := by rw [side_values]; exact (side k (c X a)).2
  finite k := (H.inside X a k).1
  strip k u hu := (hs X a k u hu).2
  box k u hu := ((H.inside X a k).2 u hu).2.2
  adds k t z := by rw [side_values,side_values]; exact H.adds X a k t z

/-- W1 and W3 at one large radius. -/
theorem change_at (hM : M.Law) (hg : B.Geometry) (hc : Chosen.{u} B F M v)
    (he : EightChanges.{u} B.S v) (hη : η ∈ Ioo 0 1) :
    ∃ p C r₀ : ℝ, p ∈ Ioc 0 1 ∧ 0 < C ∧ B.S.t₀ ≤ r₀ ∧ ∀ r : ℝ, r₀ ≤ r →
      ∃ (A : Type) (_ : MeasurableSpace A) (κ : Measure A) (_ : IsProbabilityMeasure κ)
        (pts : Clock × Clock → A → Bool → Set (ℝ × Tag))
        (c : Clock × Clock → A → Clock × Clock) (G : Set (Clock × Clock)),
        Exchange.Match.Adds B.S r B.D pts c ∧
        (M.fresh.prod κ).map (uncurry c) ≤ ENNReal.ofReal C • M.fresh ∧
        MeasurableSet G ∧ 1-η ≤ M.fresh.real G ∧
        (∀ X Y, Exchange.Match.SameStrips r X Y → (X ∈ G ↔ Y ∈ G)) ∧
        ∀ᵐ X ∂M.fresh, Rewards B F v r p κ c G X := by
  obtain ⟨hDc,hD,hδ,hHc,hee⟩ := hc.range
  obtain ⟨p,C,r₀,hp,hC,hr₀,H⟩ := he F.Dc B.D F.δ F.Hc F.e η hDc hD hδ hHc hee hη
  obtain ⟨r₁,-,H₁⟩ := hc.radii
  refine ⟨p,C,max r₀ r₁,hp,hC,hr₀.trans (le_max_left _ _),fun r hr => ?_⟩
  obtain ⟨σ,hσ,H⟩ := H r ((le_max_left _ _).trans hr)
  obtain ⟨-,-,arrays⟩ := H₁ r ((le_max_right _ _).trans hr)
  have := hM.1
  have := high_prob.{u} hM
  obtain ⟨A,mA,κ,hκ,pts,c,hA,hs,H⟩ := H _ (high.{u} M) countHigh (clocks hM)
  have law := (M.reads hM).law
  rw [← stored_high.{u} hM] at law
  obtain ⟨hL,G,mG,hG,hG',hX⟩ := H M.μ law
  refine ⟨A,mA,κ,hκ,pts,c,G,hA,hL,mG,hG,hG',?_⟩
  filter_upwards [hX] with X hX hXG O L R hP
  obtain ⟨J,mJ,hJ,HJ⟩ := hX hXG (O.schedule B.S v r) fun i k => (hP.drawn k).allowed i
  refine ⟨J,mJ,hJ,fun a ha f hf k l t ht => ?_⟩
  have reg (k : Bool) := (hf k k).1
  simp only [Exchange.Match.assigned_self] at reg
  obtain ⟨g1,g2,g3,-⟩ := arrays σ (fun i => (hσ i).1) O L R (values X) (values (c X a)) f (pts X a)
    hP ⟨added hA hs X a,fun k u hu => (hs X a k u hu).1,hf,HJ a ha B.h hg.2.2.1 f reg⟩ k l t ht
  exact ⟨g1,g2,g3⟩

structure Packet (B : Swap.Setting) (F : Design) (M : Swap.Space) (v : ℝ) (n : ℕ)
    (p C η : ℝ) (κ : Measure A) (c : Swap.Changes A)
    (extra : ℕ → Set (Clock × Clock)) : Prop where
  changes : Swap.ChangesAt B M n κ c C
  strips : ∀ j ∈ Swap.levels n B.ρ, Swap.Setting.Extra M j η (extra j)
  works : ∀ j ∈ Swap.levels n B.ρ,
    ∀ᵐ X ∂M.fresh, Rewards B F v (radius j) p κ (c j) (extra j) X

/-- The product is finite, even if the auxiliary spaces depend on the radius. -/
theorem pooled (hM : M.Law) (hg : B.Geometry) (hr : B.ρ ∈ Ioo 0 (1/2))
    (hc : Chosen.{u} B F M v) (he : EightChanges.{u} B.S v) (hη : η ∈ Ioo 0 1) :
    ∃ p C r₀ : ℝ, p ∈ Ioc 0 1 ∧ 0 < C ∧ B.S.t₀ ≤ r₀ ∧
    ∀ n : ℕ, 1 ≤ (n : ℝ) → r₀ ≤ (n : ℝ) ^ (1-B.ρ/2) →
      ∃ (R : Type) (_ : MeasurableSpace R) (κ : Measure R) (_ : IsProbabilityMeasure κ)
        (c : Swap.Changes R) (extra : ℕ → Set (Clock × Clock)),
        Packet B F M v n p C η κ c extra := by
  obtain ⟨p,C,r₀,hp,hC,hr₀,H⟩ := change_at hM hg hc he hη
  refine ⟨p,C,r₀,hp,hC,hr₀,fun n hn hR => ?_⟩
  let I := ↥(Swap.levels n B.ρ)
  choose R mR κ hκ pts c G hAdds hLaw hG hprob hstrips hX using fun i : I =>
    H (radius i.val) (hR.trans (radius_range (by linarith [hr.2]) hn
      (show i.val ∈ Variables.indices (1-B.ρ/2) (1-B.ρ/4) n from i.property)).1)
  let : ∀ i, MeasurableSpace (R i) := mR
  let : ∀ i, IsProbabilityMeasure (κ i) := hκ
  let : IsProbabilityMeasure M.μ := hM.1
  let : IsProbabilityMeasure M.fresh := by unfold Swap.Space.fresh; infer_instance
  let R' := ∀ i, R i
  let K := Measure.pi κ
  have hf (i : I) : MeasurePreserving (eval i) K (κ i) := measurePreserving_eval κ i
  have small {T : Set (Clock × Clock)} (hT : MeasurableSet T) (h : 1-η ≤ M.fresh.real T) :
      M.fresh.real Tᶜ ≤ η := by
    rw [probReal_compl_eq_one_sub hT]
    linarith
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
    exact ⟨hG ⟨j,hj⟩,small (hG ⟨j,hj⟩) (hprob ⟨j,hj⟩),hstrips ⟨j,hj⟩⟩
  · intro j hj
    simp only [c',extra,dite_eq_left hj]
    exact (hX ⟨j,hj⟩).mono fun _ h => draw (hf ⟨j,hj⟩) h

end TetrominoDeposition.Sh.Upright.Matching.Build
