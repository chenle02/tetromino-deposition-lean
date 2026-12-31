/-
Le Chen. T:sh-order, J1–J3, P:sh-exchange. Book, Chapter 20. Statement only.
-/
module

public import TetrominoDeposition.Sh.CutMassTarget
public import TetrominoDeposition.Exchange.MatchTarget
public import TetrominoDeposition.Exchange.Radii.Algebra
public import TetrominoDeposition.Exchange.Radii.Translate

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Function
open scoped Classical ENNReal

namespace TetrominoDeposition.Sh.Swap

open Graphical Shells Anchor Exchange
open Shells.Variables (Scales radius side)
open Cell (AxisZ Copies Horizon)

universe u

/-- D. The exchange needs strictly positive a. -/
def Range (S : Scales) (c₁ ρ ζ a : ℝ) : Prop :=
  ρ ∈ Ioo 0 (min (1/2) (2*c₁/3)) ∧ ζ ∈ Ioc 0 ρ ∧
    a ∈ Ioc 0 (Cuts.eta S * min (ρ/16) (ζ/8))

def levels (n : ℕ) (ρ : ℝ) := Variables.indices (1-ρ/2) (1-ρ/4) n

def cap (b₀ : ℝ) (n : ℕ) : ℝ := Real.log (2 + (n : ℝ)) ^ b₀

def horizon (ζ : ℝ) (n : ℕ) : ℝ := (n : ℝ) ^ (1+ζ)

/-- IV.3(1), free lists at window exponent two and κ₀ = 1/4.
The same exponent works for small intervals and all-layer diameter. -/
def DiameterRate (S : Scales) (c₁ : ℝ) : Prop :=
  ∃ C T₀ : ℝ, 0 < C ∧ 1 ≤ T₀ ∧ ∀ T : Time, T₀ ≤ (T : ℝ) →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → ∀ A : Sources,
      (∀ i, |(A.site i : ℝ)| ≤ (T : ℝ)^2) →
      let h := S.B ((T : ℝ)^(3/4 : ℝ))
      let near := fun m p => path m (pre T) (post 0) p ∧
        ∃ v, fromList A p v ∧ Vacancy.maximum m T A - v ≤ h
      (∀ y : ℝ, P.real {ω | Vacancy.maximum (N ω) T A ∈ Icc y (y+h)} ≤
        C * (T : ℝ)^(-c₁)) ∧
      P.real {ω | ∃ p q, near (N ω) p ∧ near (N ω) q ∧
        ∃ c, p.On none c ∧ q.On none c ∧
          (T : ℝ)^(-c₁) * S.W T < |(p.site c : ℝ) - q.site c|} ≤ C * (T : ℝ)^(-c₁)

/-- B3–B4 at the constants of R1, with the cap exponent exposed. -/
def CapRate (S : Scales) (b₀ : ℝ) : Prop :=
  ∃ C₅ P₅ : ℝ, 0 < C₅ ∧ 0 < P₅ ∧ P₅ < b₀ ∧
    Cuts.WitnessBound.{u} S 4 (1/4) C₅ P₅ ∧
    ∀ p J : ℝ, 1 ≤ p → 0 < J →
      Cuts.Uniform.{u} S 4 (1/4) fun C _ _ P N d => ∀ L : ℝ, Real.log (2 + d.n) ^ b₀ ≤ L →
        (∀ᵐ ω ∂P, Integrable (d.removed (N ω) L) (cuts 1 d.T)) ∧
        Cuts.Bound P (fun ω => d.loss (N ω) L) p (C * d.n ^ (-J))

/-- The table is in original coordinates, with the singleton offer zero. -/
def table {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (N : Ω → Counts)
    (b₀ : ℝ) : Ordered.Table := fun n T ρ l =>
  let t := T.toNNReal
  let A := Cuts.ofOffers l
  let B := Cuts.single l.j 0
  let U := bulk n T ρ
  ⟨Cuts.x P N t A l.j 0, Cuts.y P N t A l.j 0,
    ∫ o in U, ∫ ω, Vacancy.capped (N ω) t A B o (cap b₀ n) ∂P ∂cuts 1 T,
    ∫ o in U, ∫ ω, Vacancy.Y (N ω) t A B o ∂P ∂cuts 1 T⟩

/-- Ordered.UniformExchange with one rate and threshold for all clock spaces. -/
def Estimate (S : Scales) (b₀ ρ ζ a : ℝ) : Prop :=
  ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ n : ℕ in atTop,
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → ∀ l h : Ordered.Offers,
        l.allowed n (S.W n) a → h.allowed n (S.W n) a →
        let z := table P N b₀ n (horizon ζ n) ρ l
        let z' := table P N b₀ n (horizon ζ n) ρ h
        |z.bulkX * z'.bulkY - z.bulkY * z'.bulkX| ≤ 18 * (n : ℝ)^(-γ) ∧
        |z.x * z'.y - z.y * z'.x| ≤ 18 * (n : ℝ)^(-γ)

/-- Two independent halves of pure departure clocks, and actual translated
swap and refill maps at each real horizon. -/
structure Space where
  μ : Measure Clock
  C : ℝ → ℤ → AxisZ → AxisZ
  translates : Radii.Translates C
  swap : ℝ → Horizon → Pairs → Pairs
  fill : ℝ → Horizon → Pairs → Clock × Clock → Pairs

def counts (x : Clock) : Counts := fun i t => (x.1.2 (i,true) t).toNat

def Space.Law (M : Space) : Prop :=
  IsProbabilityMeasure M.μ ∧ Clocks M.μ counts ∧
  (let Q := M.μ.map (fun x => Cell.storeField (Cell.fieldOf (counts x) full))
   M.μ.map Subtype.val = Q.prod Q) ∧
  Measurable (fun w : ℝ × ℤ × AxisZ => M.C w.1 w.2.1 w.2.2) ∧
  ∀ T : ℝ, ∃ G, Operations M.C T G (M.swap T) (M.fill T) ∧
    ∀ τ : Measure Cut, IsProbabilityMeasure τ →
      OperationLaws M.C T G (M.swap T) (M.fill T) M.μ τ

def Space.fresh (M : Space) := M.μ.prod M.μ

def Space.fixed (M : Space) (o : Cut × Cut) := (Measure.dirac o).prod M.fresh

/-- A level j denotes the physical radius 2^j. σ is the shell allowance
exponent. It is distinct from the radius parameter ρ. -/
structure Setting where
  S : Scales
  b₀ : ℝ
  ρ : ℝ
  ζ : ℝ
  a : ℝ
  D : ℝ
  w : ℝ
  h : ℝ
  U : Variables.Readers
  σ : ℝ
  Z : ℝ

namespace Setting

variable (B : Setting) (M : Space)

def Geometry : Prop :=
  1 ≤ B.D ∧ B.w ∈ Ioo 0 (1/4) ∧ B.h ∈ Ioo 0 (1/16) ∧
    (∃ e : ℕ, B.h = 1 / 2^e) ∧ 0 < B.σ ∧ 1 ≤ B.Z

/-- The probability and invariance inputs from IV.2. The path estimates
are used upstream when producing the matching input. -/
def ShellInput : Prop :=
  let Q := M.fresh.map values
  Variables.LocalTests B.S.B Q B.U ∧ Variables.Exponential Q B.U ∧
  Variables.Rare Q B.U B.σ ∧ Variables.Frequency Q B.U B.σ (1-B.ρ/2) (1-B.ρ/4) ∧
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
    Q.real (Variables.excess B.U B.σ B.Z B.D (1-B.ρ/2) (1-B.ρ/4) n (1/100)) ≤
      K * (n : ℝ)^(-20 : ℝ)

def windows (j : ℕ) : Vacancy.Windows :=
  let r := radius j
  let sites := {i : ℤ | |(i : ℝ)| ≤ B.w * B.S.W r}
  ⟨before (-(B.h*r)), after (B.h*r), sites, sites,
    {q | |(q.2 : ℝ)| < B.D / 2 * B.S.W r}⟩

def box (j : ℕ) := Match.hole B.S (radius j) B.D 1
def hole (j : ℕ) := Match.hole B.S (radius j) B.D B.h

end Setting

/-- A separate left list in each experiment. True is the first copy,
as in Variables.side. The cut and clock measures form a product. -/
structure Trial where
  B : Setting
  M : Space
  n : ℕ
  lists : Bool → Ordered.Offers

namespace Trial

variable (t : Trial)

def T := horizon t.B.ζ t.n
def L := cap t.B.b₀ t.n
def indices := levels t.n t.B.ρ
def region := bulk t.n t.T t.B.ρ
def volume := (cuts 1 t.T).restrict t.region
def law := Ordered.jointLaw t.volume t.M.μ

def Allowed : Prop := ∀ k, (t.lists k).allowed t.n (t.B.S.W t.n) t.B.a

def original (x : Pairs) (k : Bool) : Vacancy.Trial :=
  let l := t.lists k
  ⟨counts (side k x.2), t.T.toNNReal, Cuts.ofOffers l, Cuts.single l.j 0, side k x.1⟩

def weights : Ordered.Weights Pairs := fun x k =>
  let s := t.original x k
  (Vacancy.capped s.n s.T s.A s.B s.o t.L, Vacancy.Y s.n s.T s.A s.B s.o)

def mass (E : Set Pairs) : ℝ≥0∞ :=
  ∫⁻ x in E, ENNReal.ofReal (Ordered.mass t.weights x) ∂t.law

def viewAt := view t.M.C t.T

def assigned (j : ℕ) (x : Pairs) (k l : Bool) :=
  t.original (if k = l then x else t.M.swap t.T (t.B.box j) x) k

/-- Two finite incoming arrays and one finite outgoing array. Each
corresponding pair has its own additive constant on the entire window. -/
def Arrays (V : Vacancy.Windows) (s u : Vacancy.Trial) : Prop :=
  (∀ J : Bool, ∃ a : ℝ, ∀ i ∈ V.first, s.entry V.lo J i ≠ ⊥ ∧
    u.entry V.lo J i = s.entry V.lo J i + ↑a) ∧
  ∃ d : ℝ, ∀ i ∈ V.second, s.exit V.hi i ≠ ⊥ ∧ u.exit V.hi i = s.exit V.hi i + ↑d

def Works (j : ℕ) (s : Vacancy.Trial) : Prop :=
  let V := t.B.windows j
  s.Valid ∧ s.Quiet ∧ V.Fits s ∧ V.Catches s t.L

def aligned (j : ℕ) (x : Pairs) (l : Bool) : Prop :=
  (∀ k, t.Works j (t.assigned j x k l)) ∧
    Arrays (t.B.windows j) (t.assigned j x true l) (t.assigned j x false l)

/-- The inner shells read both copies on every site in the band.
No spatial clipping is applied to the tests. -/
def inner (j : ℕ) : Set Pairs :=
  t.viewAt ⁻¹' Variables.inside t.B.U t.B.σ t.B.Z t.B.D t.B.h j

def patch (j : ℕ) : Ordered.Radius Pairs (Clock × Clock) :=
  Radii.radius (t.M.swap t.T) (t.M.fill t.T) t.weights (t.B.hole j) (t.B.box j)
    (t.inner j) (fun l => {x | t.aligned j x l})

/-- E:sh-exchange-1 with the product law of the two fresh fillings. -/
def success (j : ℕ) : Set Pairs := Ordered.good t.M.fresh (t.patch j)

def spaced (js : List ℕ) : Prop :=
  (∀ j ∈ js, j ∈ t.indices) ∧
    js.Pairwise (fun j k => k < j ∧ radius k ≤ t.B.h * radius j)

/-- For each pair of deterministic bulk cuts, before any adaptive choice. -/
def First : Prop :=
  ∀ o ∈ t.region ×ˢ t.region, ∀ js, t.spaced js →
    let Q := t.M.fixed o
    let rs := js.map t.patch
    let f := Ordered.exchange t.M.fresh rs
    let E := Ordered.stopped t.M.fresh rs
    (∀ j ∈ t.indices, MeasurableSet (t.success j) ∧
      ∀ᵐ x ∂Q, x ∈ t.success j → ∀ l, t.aligned j x l) ∧
    MeasurableSet E ∧ (∀ x, Ordered.first t.M.fresh rs (f x) = Ordered.first t.M.fresh rs x) ∧
    Involutive f ∧ MeasurePreserving f Q Q ∧
    (∀ᵐ x ∂Q, x ∈ E → ∀ k, t.weights (f x) k = t.weights x (!k))

end Trial

/-- One common space of fresh randomness at a fixed size. Each map
acts in coordinates about the two cuts, before lists or offers are given. -/
abbrev Changes (A : Type) := ℕ → Clock × Clock → A → Clock × Clock

variable {A : Type} [MeasurableSpace A]

def ChangesAt (B : Setting) (M : Space) (n : ℕ) (κ : Measure A) (c : Changes A)
    (C : ℝ) : Prop :=
  ∀ j ∈ levels n B.ρ,
    (∃ pts, Match.Adds B.S (radius j) B.D pts (c j)) ∧
    (M.fresh.prod κ).map (uncurry (c j)) ≤ ENNReal.ofReal C • M.fresh

namespace Trial

variable (t : Trial)

def lenses (x : Pairs) := Radii.lens t.M.translates t.T x.1 x.2

def change (c : Changes A) (j : ℕ) (x : Pairs) (a : A) : Pairs :=
  (x.1, Radii.back t.M.translates t.T x.1 (c j (t.lenses x) a))

def shells (j : ℕ) : Set Pairs :=
  t.viewAt ⁻¹' Variables.good t.B.U t.B.σ t.B.Z t.B.D j

/-- P° at r. The four strips stay at r as the test level i varies. -/
def guard (b j : ℕ) : Set Pairs :=
  {x | ∀ i ∈ t.indices, j + b ≤ i → ∀ e : Bool, ∀ k ∈ ({j,j+1} : Set ℕ),
    t.viewAt x ∈ Variables.test t.B.U t.B.σ t.B.Z t.B.D (e,k) i}

def diagonal (j : ℕ) (x y : Pairs) : Prop :=
  ∀ k, Arrays (t.B.windows j) (t.original x k) (t.original y k)

/-- E:sh-exchange-3. The array comparison is on the diagonals.
The safety test integrates over new, independent fillings at the output. -/
def attempt (κ : Measure A) (c : Changes A) (p : ℝ) (b j : ℕ) : Set Pairs :=
  t.shells j ∩ t.guard b j ∩ {x | ENNReal.ofReal (p/2) ≤ κ {a |
    let y := t.change c j x a
    y ∈ Ordered.safe t.M.fresh (t.patch j) ∧ y ∈ t.guard b j ∧ t.diagonal j x y}}

def preserves (κ : Measure A) (c : Changes A) (p : ℝ) (b j : ℕ) (x y : Pairs) : Prop :=
  y ∈ t.success j ∧ Ordered.mass t.weights y = Ordered.mass t.weights x ∧
  ∀ i ∈ t.indices, j + b ≤ i →
    (y ∈ t.success i ↔ x ∈ t.success i) ∧
    (y ∈ t.attempt κ c p b i ↔ x ∈ t.attempt κ c p b i)

/-- The J2 conclusion at this size and pair of lists. U is an input
event only. The mass is on the unnormalized square of the bulk. -/
def Creates (κ : Measure A) (c : Changes A) (p : ℝ) (b : ℕ) (err : ℝ) : Prop :=
  (∀ j ∈ t.indices, MeasurableSet (t.attempt κ c p b j)) ∧
  ∃ U : Set Pairs, MeasurableSet U ∧ t.mass Uᶜ ≤ ENNReal.ofReal err ∧
    ∀ x ∈ U,
      9 * t.indices.card ≤ 10 * (t.indices.filter fun j => x ∈ t.attempt κ c p b j).card ∧
      ∀ j ∈ t.indices, x ∈ t.attempt κ c p b j →
        ∃ H : Set A, MeasurableSet H ∧ ENNReal.ofReal (p/2) ≤ κ H ∧
          ∀ a ∈ H, t.preserves κ c p b j x (t.change c j x a)

/-- R1, R4 and the part of W1–W3 used for J2. The exceptional radii
here are for the two meeting tests, before any selection or guard test.
On success the original windows work after the change in every assignment
with each admitted filling, with arrays from the original inner copy. -/
def MatchAt (κ : Measure A) (c : Changes A) (extra : ℕ → Set (Clock × Clock))
    (p err : ℝ) : Prop :=
  ∃ V : Set Pairs, MeasurableSet V ∧ t.mass Vᶜ ≤ ENNReal.ofReal err ∧
    ∀ x ∈ V,
      (∀ j ∈ t.indices, x ∈ t.shells j → ∀ k, t.Works j (t.original x k)) ∧
      ∃ bad ⊆ t.indices, 25 * bad.card ≤ t.indices.card ∧
        ∀ j ∈ t.indices, j ∉ bad → x ∈ t.shells j → t.lenses x ∈ extra j →
          ∃ H : Set A, MeasurableSet H ∧ ENNReal.ofReal p ≤ κ H ∧ ∀ a ∈ H,
            let y := t.change c j x a
            t.diagonal j x y ∧
            ∀ᵐ f ∂t.M.fresh, (t.patch j).fill x f ∈ t.shells j →
              let u := (t.patch j).fill y f
              ∀ k l, t.Works j (t.assigned j u k l) ∧
                Arrays (t.B.windows j) (t.original x l) (t.assigned j u k l)

end Trial

namespace Setting

variable (B : Setting) (M : Space)

/-- W1's additional test uses only the four time strips of this radius. -/
def Extra (j : ℕ) (η : ℝ) (E : Set (Clock × Clock)) : Prop :=
  MeasurableSet E ∧ M.fresh.real Eᶜ ≤ η ∧
    ∀ x y, Match.SameStrips (radius j) x y → (x ∈ E ↔ y ∈ E)

/-- Input before the spacing b, the guard, or the event U are chosen.
No determinant, conditional success test, or indicator preservation is assumed. -/
def MatchingInput : Prop :=
  ∀ η : ℝ, η ∈ Ioo 0 1 →
    ∃ p C K d : ℝ, p ∈ Ioc 0 1 ∧ 0 < C ∧ 0 < K ∧ 0 < d ∧
      ∀ᶠ n : ℕ in atTop,
        ∃ (R : Type) (_ : MeasurableSpace R) (κ : Measure R) (_ : IsProbabilityMeasure κ)
          (c : Changes R) (extra : ℕ → Set (Clock × Clock)),
          ChangesAt B M n κ c C ∧ (∀ j ∈ levels n B.ρ, Extra M j η (extra j)) ∧
          ∀ l : Bool → Ordered.Offers, let t : Trial := ⟨B,M,n,l⟩
          t.Allowed → t.MatchAt κ c extra p (K * (n : ℝ)^(-d))

/-- J2, with one choice of constants and the same changes for all cuts
and lists at each size. The density is for the entire product law. -/
def Creation : Prop :=
  ∃ (η p C K c₀ : ℝ) (b : ℕ), η ∈ Ioo 0 1 ∧ p ∈ Ioc 0 1 ∧ 0 < C ∧ 0 < K ∧ 0 < c₀ ∧
    0 < b ∧ 2 / (2:ℝ)^b ≤ B.h ∧
    ∀ᶠ n : ℕ in atTop,
      ∃ (R : Type) (_ : MeasurableSpace R) (κ : Measure R) (_ : IsProbabilityMeasure κ)
        (c : Changes R) (extra : ℕ → Set (Clock × Clock)), ChangesAt B M n κ c C ∧
        (∀ j ∈ levels n B.ρ, Extra M j η (extra j)) ∧
        ∀ l : Bool → Ordered.Offers, let t : Trial := ⟨B,M,n,l⟩
        t.Allowed →
          (∀ o ∈ t.region ×ˢ t.region, ∀ j ∈ t.indices,
            ((M.fixed o).prod κ).map (uncurry (t.change c j)) ≤ ENNReal.ofReal C • M.fixed o) ∧
          t.MatchAt κ c extra p (K * (n : ℝ)^(-c₀)) ∧
          t.Creates κ c p b (K * (n : ℝ)^(-c₀))

def FirstSuccess : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ l : Bool → Ordered.Offers, let t : Trial := ⟨B,M,n,l⟩
    t.Allowed → t.First

end Setting

/-- Parameter choices for R1 through W3, including the IV.2 inputs.
The clocks and geometry precede size, lists, offers and cuts. -/
def Setup (S : Scales) (b₀ ρ ζ a : ℝ) (M : Space) (B : Setting) : Prop :=
  B.S = S ∧ B.b₀ = b₀ ∧ B.ρ = ρ ∧ B.ζ = ζ ∧ B.a = a ∧
  M.Law ∧ B.Geometry ∧ B.ShellInput M

def Rates (S : Scales) (c₁ b₀ : ℝ) : Prop :=
  0 < c₁ ∧ 0 < b₀ ∧ DiameterRate.{u} S c₁ ∧ CapRate.{u} S b₀

/-- Named upstream input for the proof. It asks for the matching and
ordinary clock data, before constructing any of the exchange events. -/
def Supplies : Prop :=
  ∀ (g : ℝ → ℝ) (S : Scales), Cuts.Speed.{u} g → S.Physical g →
    ∃ c₁ b₀ : ℝ, Rates.{u} S c₁ b₀ ∧
      ∀ ρ ζ a : ℝ, Range S c₁ ρ ζ a →
        ∃ M B, Setup S b₀ ρ ζ a M B ∧ B.MatchingInput M

/-- J1 also works before choosing the geometry for J2. -/
def FirstStops : Prop :=
  ∀ (M : Space) (B : Setting) (g : ℝ → ℝ), M.Law → B.S.Physical g →
    B.Geometry → 0 < B.b₀ → B.ρ ∈ Ioo 0 (1/2) → B.ζ ∈ Ioc 0 B.ρ →
    B.a ∈ Ioc 0 (Cuts.eta B.S * min (B.ρ/16) (B.ζ/8)) →
    Variables.LocalTests B.S.B (M.fresh.map values) B.U → B.FirstSuccess M

/-- J2 and J3 for the same parameters. The final projection gives M1
the particular determinant bound without having to choose a geometry. -/
def Determinants : Prop :=
  ∀ (g : ℝ → ℝ) (S : Scales), Cuts.Speed.{u} g → S.Physical g →
    ∃ c₁ b₀ : ℝ, Rates.{u} S c₁ b₀ ∧
      (∀ ρ ζ a : ℝ, Range S c₁ ρ ζ a →
        Estimate.{u} S b₀ ρ ζ a ∧
        ∃ M B, Setup S b₀ ρ ζ a M B ∧ B.FirstSuccess M ∧ B.Creation M) ∧
      (let ρ := min (1/4) (c₁/3)
       let a := Cuts.eta S * ρ / 16
       Range S c₁ ρ ρ a ∧ Estimate.{u} S b₀ ρ ρ a)

end TetrominoDeposition.Sh.Swap

namespace TetrominoDeposition.Sh

/-- P:sh-exchange, J1–J3. -/
def AnchorExchange.{u} : Prop :=
  Swap.FirstStops ∧ Swap.Determinants.{u}

/-- Named input from IV.2–3, the B and R estimates and W1–W3. -/
def ExchangeFromMatching.{u} : Prop :=
  Swap.Supplies.{u} → AnchorExchange.{u}

end TetrominoDeposition.Sh
