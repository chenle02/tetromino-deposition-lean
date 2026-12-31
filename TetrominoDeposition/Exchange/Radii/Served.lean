/-
Le Chen. The clause `success` of `Ordered.Matching` at almost every input, from the
conclusion of X10 for the clocks about the cuts. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.Radii.Ready
public import TetrominoDeposition.Exchange.MatchTarget

@[expose] public section
noncomputable section

open MeasureTheory Function Set

namespace TetrominoDeposition.Exchange.Radii

open Shells
open Shells.Variables (Scales side)
open Cell (AxisZ Copies Horizon Tag fillAt)
open Graphical (Counts)
open Match (hole windows Adds Bounds Admitted Agrees Original assigned)

variable {α : unitInterval} {C : ℝ → ℤ → AxisZ → AxisZ} {A : ℝ} {N : Clock → Counts}
  {B : Clock → Cell.Bits} {l : Bool → Ordered.Offers} {G : Set Pairs}
  {swap : Horizon → Pairs → Pairs} {fill : Horizon → Pairs → Clock × Clock → Pairs}
  {good : Set Clock} {μ : Measure Clock} [IsProbabilityMeasure μ] {τ : Measure Cut}
  [IsProbabilityMeasure τ] {R : Type} [MeasurableSpace R] {ρ : Measure R}
  [IsProbabilityMeasure ρ] {c : Clock × Clock → R → Clock × Clock}

/-- What X10 says at one pair of clocks: the body of `Match.Matching`, with t for its τ. -/
def Rewards (ρ : Measure R) (c : Clock × Clock → R → Clock × Clock) (g : Set (Clock × Clock))
    (E : Bounds) (Φ : Finset (ℝ × ℝ × ℝ)) (S : Scales) (v r D h w D₀ ξ ξ' t q σ : ℝ)
    (X : Clock × Clock) : Prop :=
  X ∈ g → ∀ (L K : ℝ) (s : Bool → System), 0 < L → 5*L ≤ t * S.B r →
    (∀ k, (s k).axis = (side k X).1 ∧ Original S r D₀ ξ ξ' w t K (s k)) →
    Admitted E Φ S v r D h K (values X) →
    ∃ H : Set R, MeasurableSet H ∧ ENNReal.ofReal q ≤ ρ H ∧ ∀ a ∈ H, ∀ f : Copies,
      Admitted E Φ S v r D h K (fillAt (hole S r D h) (values X) f) →
      ∀ (k i : Bool) (u : System), u.Admissible →
        u.hor = (s k).hor → u.list = (s k).list → u.cut = (s k).cut →
        u.axis = assigned S r D (fillAt (hole S r D h) (values (c X a)) f) k i →
        Agrees (windows S r D h w) L (s i) u ∧
          ∀ J, |u.best J - (s k).best J - σ * S.B r| ≤ S.B r

/-- What holds for almost all clocks holds for the clocks about the cuts at almost all points. -/
theorem lens_ae (Rd : Reads α μ N B) (hC : Translates C)
    (hm : Measurable (fun w : ℝ × ℤ × AxisZ => C w.1 w.2.1 w.2.2)) {p : Clock × Clock → Prop}
    (h : ∀ᵐ V ∂μ.prod μ, p V) : ∀ᵐ z ∂Ordered.jointLaw τ μ, p (lens hC A z.1 z.2) := by
  have hs := (MeasurePreserving.id (τ.prod τ)).skew_product (μc := μ.prod μ) (μd := μ.prod μ)
    (g := fun o X => lens hC A o X) (lens_meas hC hm)
    (ae_of_all _ fun o => (lens_law (A := A) Rd hC hm o).map_eq)
  exact (measurePreserving_snd.comp hs).quasiMeasurePreserving.ae h

/-- The clause `success`: at almost every input whose clocks about the cuts are in the set of X10,
whose originals pass its tests and whose view is admitted. -/
theorem success_ae (Rd : Reads α μ N B) (hC : Translates C)
    (hm : Measurable (fun w : ℝ × ℤ × AxisZ => C w.1 w.2.1 w.2.2)) (hF : Fine N B A good)
    (op : Operations C A G swap fill) (law : OperationLaws C A G swap fill μ τ)
    {S : Scales} {r D h w : ℝ} (hr : 0 < r) (h0 : 0 < h) (hh : h < 1/2) (hW : 0 ≤ S.W r)
    {pts : Clock × Clock → R → Bool → Set (ℝ × Tag)} (HA : Adds S r D pts c) {M : ENNReal}
    (hM : ((μ.prod μ).prod ρ).map (uncurry c) ≤ M • μ.prod μ) {T : Set Pairs}
    (hT : MeasurableSet T)
    (hren : ∀ᵐ z ∂(Ordered.jointLaw τ μ).prod ρ,
      Renews (μ.prod μ) (fill (hole S r D h)) T (output hC A fill (hole S r D 2) c) z)
    (hf : ∀ᵐ z ∂Ordered.jointLaw τ μ, Firm C A N B l good G (windows S r D h w) μ swap fill
      (hole S r D h) (hole S r D 1) z)
    {g : Set (Clock × Clock)} {E : Bounds} {Φ : Finset (ℝ × ℝ × ℝ)}
    {v D₀ ξ ξ' t q σ L K : ℝ} (hL : 0 < L) (hLt : 5*L ≤ t * S.B r)
    (HX : ∀ᵐ X ∂μ.prod μ, Rewards ρ c g E Φ S v r D h w D₀ ξ ξ' t q σ X) :
    let out := renewed (μ.prod μ) (fill (hole S r D h)) T (output hC A fill (hole S r D 2) c)
    let sg := sign C A N B l good G (windows S r D h w) μ swap fill (hole S r D h) (hole S r D 1)
    let ok (x y : Pairs) := ∀ k i, Work C A N B l good G (windows S r D h w) L μ swap fill
      (hole S r D h) (hole S r D 1) y k i ∧ Whole (sg x i i) ∧ sg y k i = sg x i i
    ∀ᵐ x ∂Ordered.jointLaw τ μ, lens hC A x.1 x.2 ∈ g →
      (∀ k, Original S r D₀ ξ ξ' w t K (systemAt C A N B l x k)) →
      Admitted E Φ S v r D h K (view C A x) →
      ∃ H : Set R, MeasurableSet H ∧ ENNReal.ofReal q ≤ ρ H ∧ ∀ a ∈ H,
        ok x (out (x,a)) ∧ ∀ᵐ f ∂μ.prod μ,
          Admitted E Φ S v r D h K (view C A (fill (hole S r D h) x f)) →
            ok x (fill (hole S r D h) (out (x,a)) f) := by
  intro out sg ok
  filter_upwards [lens_ae (A := A) (τ := τ) Rd hC hm HX,
    usable_ae Rd hC hm op law hr hh hW HA hM hT hren hf] with x h1 h2 hg ho ha
  obtain ⟨H, m1, m2, m3⟩ := h1 hg L K (fun k => systemAt C A N B l x (!k)) hL hLt
    (fun k => ⟨by cases k <;> rfl, ho _⟩) ha
  obtain ⟨H', n1, n2, n3⟩ := event_less m1 m2 h2
  refine ⟨H', n1, n2, fun a haH => ?_⟩
  obtain ⟨k1, u⟩ := n3 a haH
  have hroom (k : Bool) : h*r ≤ (cutAt x k).1 ∧ h*r ≤ A - (cutAt x k).1 := by
    obtain ⟨q1, q2, -⟩ := (ho k).room
    have e1 : 8*r ≤ (cutAt x k).1 := q1
    have e2 : 8*r ≤ A - (cutAt x k).1 := q2
    constructor <;> nlinarith
  exact success_at hF hC op HA hr h0 hh
    (fun f hf k i u' b1 b2 b3 b4 b5 => (m3 a k1 f hf k i u' b1 b2 b3 b4 b5).1)
    u.input u.output u.cuts u.seen u.fills u.after ha hroom

end TetrominoDeposition.Exchange.Radii
