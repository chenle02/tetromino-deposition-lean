/-
Le Chen. T:sh-order, X4a and B5. Locality of the truncated weights. Book, Chapter 20.
Statement only.
-/
module

public import TetrominoDeposition.Sh.VacancyBoundsTarget
public import TetrominoDeposition.Exchange.WindowsDefs

@[expose] public section
noncomputable section

set_option autoImplicit false
open MeasureTheory Set
open scoped Classical

namespace TetrominoDeposition.Sh

open Graphical Shells Anchor

namespace Vacancy

/-- Cap the two excesses separately, after raising each post-update
maximum to the common floor. -/
def cappedTerm (D : Rows) (L floor b : ℝ) (j : ℤ) (m : Missing) : ℝ :=
  min L (max (m.score + height D m.site - max (first D b j) floor) 0)

def cappedGain (D : Rows) (a d L : ℝ) (z : ℤ) (b : ℝ) : ℝ :=
  if |b - (a-d)| ≤ L ∧ boundary D b z then
    let u := (D.A z).unbotD 0
    let w := (D.B (z+1)).unbotD 0 + b
    let floor := max a (d+b) - L
    cappedTerm D L floor b z (missingLeft z u w) +
      cappedTerm D L floor b (z+1) (missingRight z u w)
  else 0

def density (n : Counts) (T : Time) (A B : Sources) (o : Exchange.Cut) (L : ℝ) : ℝ → ℝ :=
  cappedGain (atAge n T A B o.1) (maximum n T A) (maximum n T B) L o.2

def capped (n : Counts) (T : Time) (A B : Sources) (o : Exchange.Cut) (L : ℝ) : ℝ :=
  ∫ b : ℝ, density n T A B o L b

structure Trial where
  n : Counts
  T : Time
  A : Sources
  B : Sources
  o : Exchange.Cut

namespace Trial

variable (s : Trial)

def Valid := good s.n ∧ Separated s.A s.B ∧ s.o.1 ∈ Ioo 0 (s.T : ℝ)

def rest : Time := s.T - s.o.1.toNNReal

def Quiet := ∀ i, ¬ring s.n i s.rest

def cls (J : Bool) : Sources := if J then s.A else s.B

def best (J : Bool) : ℝ := maximum s.n s.T (s.cls J)

/-- Move a relative layer to the ordinary axis, retaining its face. -/
def place (c : Layer) : Layer := toLex (time c - (s.rest : ℝ), (ofLex c).2)

def launchAt (t : ℝ) (i : ℤ) : Prop :=
  ring s.n (s.o.2 + i) ((s.rest : ℝ) - t).toNNReal

/-- An ordinary prefix to the cut, an optional launch, a free optional
shift, and an ordinary suffix. The middle site m is before the shift.
Only the path at the chosen departure takes the launch and earns one. -/
def Runs (opt : ZeroOption) (J : Bool) (p : History) (m : ℤ) (q : History) (v : ℝ) : Prop :=
  let c := face s.T s.o.1.toNNReal
  path s.n (pre s.T) c p ∧ path s.n c (post 0) q ∧
  ∃ (r : ℝ) (j : Option ℤ) (shift : Bool), opt = some (j,shift) ∧
    fromList (s.cls J) p r ∧
    (let hit := j = some (p.finish - s.o.2)
     (if hit then |m - p.finish| ≤ 1 else m = p.finish) ∧
     q.start = (if shift then m - 1 else m) ∧
     v = r + (if hit then 1 else 0) + pay q)

def entry (a : Layer) (J : Bool) (i : ℤ) : WithBot ℝ :=
  arrival s.n (s.cls J) (pre s.T) (s.place a) (s.o.2 + i)

def exit (d : Layer) (i : ℤ) : WithBot ℝ :=
  continuation s.n (s.place d) (post 0) (s.o.2 + i)

def relative (L β : ℝ) : ℝ :=
  density s.n s.T s.A s.B s.o L (β + delta s.n s.T s.A s.B)

end Trial

/-- Relative layers and sites about the cut (s,z). Each window chooses
one ordinary face. The common region includes intermediate positions. -/
structure Windows where
  lo : Layer
  hi : Layer
  first : Set ℤ
  second : Set ℤ
  region : Set (ℝ × ℤ)

namespace Windows

variable (V : Windows)

def Fits (s : Trial) : Prop :=
  IsLayer none V.lo ∧ IsLayer none V.hi ∧ time V.lo < 0 ∧ 0 < time V.hi ∧
  pre s.T ≤ s.place V.lo ∧ s.place V.hi ≤ post 0

/-- Test all six options in each class, without a label restriction. -/
def Catches (s : Trial) (L : ℝ) : Prop :=
  ∀ opt ∈ Exchange.sixOptions, ∀ J p m q v, s.Runs opt J p m q v →
    s.best J - 5*L ≤ v →
    p.site (s.place V.lo) - s.o.2 ∈ V.first ∧
    q.site (s.place V.hi) - s.o.2 ∈ V.second ∧
    (∀ c, IsLayer none c → V.lo ≤ c → c ≤ after 0 →
      (time c, p.site (s.place c) - s.o.2) ∈ V.region) ∧
    (0, m - s.o.2) ∈ V.region ∧
    (∀ c, IsLayer none c → after 0 ≤ c → c ≤ V.hi →
      (time c, q.site (s.place c) - s.o.2) ∈ V.region)

/-- Clock equality is needed precisely for departures between the
two faces. Addition in WithBot preserves missing arrivals. -/
def Agree (s t : Trial) : Prop :=
  (∀ r i, V.lo ≤ Shells.before r → after r ≤ V.hi → (r,i) ∈ V.region →
    (s.launchAt r i ↔ t.launchAt r i)) ∧
  (∀ J, ∃ a : ℝ, ∀ i ∈ V.first, t.entry V.lo J i = s.entry V.lo J i + ↑a) ∧
  (∃ h : ℝ, ∀ i ∈ V.second, t.exit V.hi i = s.exit V.hi i + ↑h)

end Windows

/-- X4a uses the same six options and windows as B5. At a quiet cut
the two meeting tests use ordinary rightmost choices after insertion. -/
def Locality : Prop :=
  ∀ s t : Trial, s.Valid → t.Valid → ∀ L : ℝ, 1 ≤ L → ∀ V : Windows,
    V.Fits s → V.Fits t → V.Catches s L → V.Catches t L → V.Agree s t →
    (∀ᵐ β : ℝ, s.relative L β = t.relative L β) ∧
    capped s.n s.T s.A s.B s.o L = capped t.n t.T t.A t.B t.o L ∧
    ((s.Quiet ↔ t.Quiet) → Y s.n s.T s.A s.B s.o = Y t.n t.T t.A t.B t.o)

end Vacancy

open Vacancy

def AnchorVacancyWindows : Prop :=
  (∀ s : Trial, s.Valid → ∀ L : ℝ, 1 ≤ L →
    Integrable (density s.n s.T s.A s.B s.o L) ∧
    capped s.n s.T s.A s.B s.o L ∈ Icc 0 (X s.n s.T s.A s.B s.o)) ∧
  Locality

end TetrominoDeposition.Sh
