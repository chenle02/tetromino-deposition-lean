/-
Le Chen. D1–D3, tests, cost along a line and prescribed crossings. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.RefillTarget
public import TetrominoDeposition.Shells.LinesTarget

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Function
open scoped Classical ENNReal

namespace TetrominoDeposition.Sh

open Graphical Shells
open Cell (AxisZ Tag)
open Shells.Variables (Scales)
open Shells.Diameter (Region)
open Shells.Lines (Clock Datum Agree Adds Change Coupled Allowed)
open Refill (cost)

universe u

namespace Crossing

abbrev Points := Set (ℝ × Tag)

/-- A deterministic strip in the coordinates of the ordinary two-sided axis. -/
structure Strip where
  S : Scales
  v : ℝ
  r : ℝ
  d : ℝ
  D : ℝ
  a : ℝ
  z : ℤ

namespace Strip
variable (q : Strip)

def core : Region := ⟨q.a, q.a+q.d*q.r, siteWindow q.z ((q.D+1)*q.S.W q.r)⟩

def tube (l : Datum) (e : ℝ) (p : History) : Prop :=
  ∀ c, p.On none c →
    |((p.site c : ℝ)-q.z)/q.S.W q.r - l.at q.d ((time c-q.a)/q.r)| ≤ e

def site (l : Datum) (t : ℝ) : ℤ := q.z + round (q.S.W q.r*l.at q.d t)

def inStrip (p : History) : Prop :=
  before q.a ≤ p.first ∧ p.last ≤ after (q.a+q.d*q.r)

def succeeds {k : ℕ} (l : Fin k → Datum) (e σ H : ℝ) (U : Points) (Y : AxisZ) : Prop :=
  (∀ i, ∃ p : History, p.Across Y none (before q.a) (before (q.a+q.d*q.r)) ∧
    p.start = q.site (l i) 0 ∧ p.finish = q.site (l i) q.d ∧
    q.tube (l i) e p ∧ cost q.v p ≤ (-σ+(l i).2.2+e)*q.S.B q.r) ∧
  ∀ p : History, p.Valid Y none → q.inStrip p → (∃ u ∈ U, p.Uses u.1 u.2) →
    cost q.v p ≤ (-σ+H)*q.S.B q.r →
      time p.first ≤ q.a+e*q.r ∧ q.a+(q.d-e)*q.r ≤ time p.last ∧
      ∃ i, q.tube (l i) e p ∧ (-σ+(l i).2.2-e)*q.S.B q.r ≤ cost q.v p

/-- A single change and one passing set before either the number or the
positions of the lines. The set of successes may read the lines. -/
def kernel (μ : Measure AxisZ) (δ e H η σ C : ℝ) : Prop :=
  ∃ (V : Type) (_ : MeasurableSpace V) (ν : Measure V) (_ : IsProbabilityMeasure ν)
    (U : Clock → V → Points) (f : Clock → V → Clock),
    Change q.core U f ∧ (∀ X x u, u ∈ U X x → u.2.2 = true) ∧
    ∀ (ι : Type) [Fintype ι], Fintype.card ι ≤ 4 →
    ∀ (Θ : Measure (ι → Clock)) [IsProbabilityMeasure Θ], Coupled Θ μ q.core →
      (∀ᵐ w ∂Θ.prod ν, ∀ i, Adds (U (w.1 i) w.2) (w.1 i) (f (w.1 i) w.2)) ∧
      (Θ.prod ν).map (fun w i => f (w.1 i) w.2) ≤ ENNReal.ofReal C • Θ ∧
      ∃ G : Set (ι → Clock), MeasurableSet G ∧ 1-η ≤ Θ.real G ∧
        (∀ X Y, (∀ i, Agree (Region.mk q.a (q.a+q.d*q.r) univ) (X i).1 (Y i).1) →
          (X ∈ G ↔ Y ∈ G)) ∧
        ∀ k : ℕ, k = 1 ∨ k = 2 →
          ∃ A : Set ((ι → Clock) × (Fin k → Datum) × V), MeasurableSet A ∧
            (∀ w ∈ A, ∀ i, let X := w.1 i
              let Y := f X w.2.2
              Adds (U X w.2.2) X Y ∧ q.succeeds w.2.1 e σ H (U X w.2.2) Y.1) ∧
            ∀ X ∈ G, ∀ l : Fin k → Datum, Allowed q.D δ q.d l →
              1/C ≤ ν.real {x | (X,l,x) ∈ A}

end Strip

structure Budget where
  L : ℝ
  R₁ : ℝ
  R₂ : ℝ

def Budget.H (b : Budget) (i : Bool) : ℝ := if i then 20*b.R₁ else (1+b.L)^2
def Budget.R (b : Budget) (i : Bool) : ℝ := if i then b.R₂ else b.R₁

structure Panels extends Strip where
  K : ℕ
  b : Budget
  Dbox : ℝ

namespace Panels
variable (p : Panels)

def s := p.d*p.r/p.K
def w := p.S.W p.s
def spacing : ℤ := ⌈p.w⌉
def face (j : ℕ) := p.a + j*p.s
def x (i : ℤ) := p.z+i*p.spacing
def grid : Finset ℤ :=
  let m := ⌊(p.D*p.S.W p.r+2*p.w)/p.spacing⌋
  Finset.Icc (-m) m

abbrev Idx := Fin p.K × ↥p.grid × Bool

def box (j : ℕ) (i : ℤ) (h : ℝ) : Region :=
  ⟨p.face j+3*p.s/8,p.face j+5*p.s/8,siteWindow (p.x i) (p.Dbox*p.w+h)⟩

def region (b : p.Idx) := p.box b.1 b.2.1 0

def point (j : ℕ) (i : ℤ) (a : Layer) (y : ℤ) : Prop :=
  let Q := p.box j i 1
  IsLayer none a ∧ time a ∈ Icc Q.lo Q.hi ∧ y ∈ Q.sites

def link (X : AxisZ) (i : ℤ) (a : Layer) (y : ℤ) (c : Layer) (z : ℤ) : Prop :=
  ∃ h : History, h.Across X none a c ∧ h.start = y ∧ h.finish = z ∧
    h.Confined none (siteWindow (p.x i) (p.b.L*p.w)) ∧ cost p.v h ≤ p.b.L*p.S.B p.s

/-- Both faces of the enlarged box. The cost test includes arbitrary
segments contained in the indicated consecutive panels. -/
def input (c : ℝ) (X : AxisZ) : Prop :=
  (∀ j ≤ p.K, ∀ z, ¬ Launch X (p.face j) z) ∧
  (∀ j < p.K, ∀ i ∈ p.grid, ∀ a y, p.point j i a y →
    ∀ x ∈ siteWindow (p.x i) ((2*p.D+4)*p.w),
      p.link X i (before (p.face j)) x a y ∧ p.link X i a y (before (p.face (j+1))) x) ∧
  ∀ j n : ℕ, 1 ≤ n → j+n ≤ p.K → ∀ h : History, h.Valid X none →
    before (p.face j) ≤ h.first → h.last ≤ after (p.face (j+n)) →
    h.start ∈ p.core.sites ∨ h.finish ∈ p.core.sites →
      c*|(h.displacement:ℝ)|/p.S.B (n*p.s) - p.b.L*p.S.B (n*p.s) ≤ cost p.v h

def success (b : p.Idx) (Y : AxisZ) : Prop :=
  let Q := p.region b
  let x := p.x b.2.1
  (∃ h : History, h.Across Y none (before Q.lo) (before Q.hi) ∧
    h.start = x ∧ h.finish = x ∧ h.Confined none Q.sites ∧
    cost p.v h ≤ -(p.b.H b.2.2 * p.S.B p.s)) ∧
  ∀ h : History, h.Valid Y none →
    p.point b.1 b.2.1 h.first h.start → p.point b.1 b.2.1 h.last h.finish →
      -(p.b.R b.2.2 * p.S.B p.s) ≤ cost p.v h

/-- One independent seed for each (panel, centre, level). The density
bound for one sample uses the full law, before restricting the input. -/
def tests (μ : Measure AxisZ) (c C η : ℝ) : Prop :=
  ∃ (V : Type) (_ : MeasurableSpace V) (ν : Measure V) (_ : IsProbabilityMeasure ν)
    (U : p.Idx → Clock → V → Points) (f : p.Idx → Clock → V → Clock),
    (∀ b, Change (p.region b) (U b) (f b) ∧ ∀ X x u, u ∈ U b X x → u.2.2 = true) ∧
    ∀ (ι : Type) [Fintype ι], Fintype.card ι ≤ 4 →
    ∀ (Θ : Measure (ι → Clock)) [IsProbabilityMeasure Θ], Coupled Θ μ p.core →
      (∀ b, (Θ.prod ν).map (fun w i => f b (w.1 i) w.2) ≤
        ENNReal.ofReal (Real.exp (C*(p.b.H b.2.2)^2)) • Θ) ∧
      ∃ G : Set (ι → Clock), MeasurableSet G ∧ 1-η ≤ Θ.real G ∧
        (∀ X Y, (∀ i, Agree (Region.mk p.a (p.a+p.d*p.r) univ) (X i).1 (Y i).1) →
          (X ∈ G ↔ Y ∈ G)) ∧
        ∃ A : Set ((ι → Clock) × (p.Idx → V)), MeasurableSet A ∧
          ∀ X ∈ G, (∀ i, p.input c (X i).1) ∧
            (∀ i j, Agree p.core (X i).1 (X j).1) ∧
            1/2 ≤ (Measure.pi (fun _ : p.Idx => ν)).real {x | (X,x) ∈ A} ∧
            ∀ x, (X,x) ∈ A → ∀ b i, Adds (U b (X i) (x b)) (X i) (f b (X i) (x b)) ∧
              p.success b (f b (X i) (x b)).1

def gain : ℝ := 4*p.b.R₁*p.K*p.S.B p.s / p.S.B p.r

def aim (l : Datum) (j : ℕ) := (-p.gain + l.2.2)*p.S.B p.r*j/p.K

def nearest (l : Datum) (j : ℕ) : ℤ :=
  round (p.S.W p.r*l.at p.d (((j:ℝ)+1/2)*p.d/p.K)/p.spacing)

def selected (l : Datum) (u : ℕ → ℝ) (j : ℕ) : Bool := decide (u j > p.aim l j)

def changes (l : Datum) (u : ℕ → ℝ) (U : p.Idx → Points) : Points :=
  {q | ∃ b : p.Idx, (b.2.1:ℤ) = p.nearest l b.1 ∧ b.2.2 = p.selected l u b.1 ∧ q ∈ U b}

/-- Attained tube minimum in the changed clocks. -/
def minimum (δ : ℝ) (l : Datum) (Y : AxisZ) (j : ℕ) (u : ℝ) : Prop :=
  IsLeast {x | ∃ h : History, h.Across Y none (before p.a) (before (p.face j)) ∧
    h.start = p.site l 0 ∧ h.finish = p.site l (j*p.d/p.K) ∧
    p.tube l (δ/10) h ∧ x = cost p.v h} u

/-- Deterministic D2. The same running minimum selects the levels for
all systems. A level is indexed by the panel starting at face j. -/
def track (c C δ : ℝ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [Nonempty ι], Fintype.card ι ≤ 4 →
  ∀ X : ι → Clock, (∀ i, p.input c (X i).1) → (∀ i j, Agree p.core (X i).1 (X j).1) →
  ∀ U : p.Idx → Points,
    (∀ b, (U b).Finite ∧ ∀ u ∈ U b, u.1 ∈ Ioo (p.region b).lo (p.region b).hi ∧
      u.2.1 ∈ (p.region b).sites ∧ u.2.2 = true) →
    (∀ b i, ∃ Y, Adds (U b) (X i) Y ∧ p.success b Y.1) →
  ∀ l : Datum, Allowed p.D δ p.d (fun _ : Fin 1 => l) →
    ∃ u : ℕ → ℝ, u 0 = 0 ∧
      (∀ i, ∃ Y, Adds (p.changes l u U) (X i) Y ∧
        ∀ j ≤ p.K, p.minimum δ l Y.1 j (u j)) ∧
      (∀ j ≤ p.K, |u j-p.aim l j| ≤ 3*p.b.R₂*p.S.B p.s) ∧
      ∀ j < p.K, p.nearest l j ∈ p.grid ∧
        let i := p.selected l u j;
        -((p.b.R i+C*p.b.L)*p.S.B p.s) ≤ u (j+1)-u j ∧
          u (j+1)-u j ≤ -((p.b.H i-2*p.b.L)*p.S.B p.s)

end Panels

def Parameters (d D δ H e η : ℝ) : Prop :=
  (d = 1 ∨ d = 1/2) ∧ 2 ≤ D ∧ δ ∈ Ioo 0 1 ∧ D+1 < H ∧
  e ∈ Ioo 0 (δ/20) ∧ η ∈ Ioo 0 1

/-- Common constants for D1 and D2. The logarithmic budgets are
chosen before the raw scale and origin. -/
def PanelsAt (μ : Measure AxisZ) (S : Scales) (v d D δ η : ℝ) : Prop :=
  ∃ (C c Dbox A : ℝ) (K₀ : ℕ), 1 ≤ C ∧ 0 < c ∧ 1 ≤ Dbox ∧ 1 ≤ A ∧ 1 ≤ K₀ ∧
    ∀ K : ℕ, K₀ ≤ K → ∃ b : Budget, 1 ≤ b.L ∧ b.L = C*Real.log (2*K:ℝ)^C ∧
      b.H false ≤ b.R₁ ∧ b.H true ≤ b.R₂ ∧ b.R₂ ≤ A*(1+Real.log (2*K:ℝ))^A ∧
      ∃ r₀ : ℝ, S.t₀ ≤ r₀ ∧ ∀ r : ℝ, r₀ ≤ r → ∀ (a : ℝ) (z : ℤ),
        let p : Panels := ⟨⟨S,v,r,d,D,a,z⟩,K,b,Dbox⟩
        S.t₀ ≤ p.s ∧ (∀ j < K, ∀ i ∈ p.grid, (p.box j i 1).sites ⊆ p.core.sites) ∧
        p.tests μ c C η ∧ p.track c C δ

/-- D3. The saving is independent of the translation and of the coupling. -/
def Prescribed (μ : Measure AxisZ) (S : Scales) (v d D δ H e η : ℝ) : Prop :=
  ∃ C r₀ : ℝ, 1 ≤ C ∧ S.t₀ ≤ r₀ ∧ ∀ r : ℝ, r₀ ≤ r →
    ∃ σ : ℝ, 10*H ≤ σ ∧ σ ≤ C ∧ ∀ (a : ℝ) (z : ℤ),
      (Strip.mk S v r d D a z).kernel μ δ e H η σ C

end Crossing

/-- D1–D3 on the two independent halves of the all-interacting axis. -/
def AnchorCrossings : Prop :=
  ∀ (g : ℝ → ℝ) (S : Scales), Cuts.Speed.{u} g → S.Physical g →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N →
    let Q := P.map (fun ω => Cell.storeField (Cell.fieldOf (N ω) full))
    ∀ d D δ H e η : ℝ, Crossing.Parameters d D δ H e η →
      Crossing.PanelsAt (Q.prod Q) S (g 0) d D δ η ∧
      Crossing.Prescribed (Q.prod Q) S (g 0) d D δ H e η

end TetrominoDeposition.Sh
