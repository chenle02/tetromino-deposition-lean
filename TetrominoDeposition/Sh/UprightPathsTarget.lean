/-
Le Chen. T:sh-order, I10a. Weighted paths in P:sh-bar-count. Book, Chapter 20. Statement
only.
-/
module

public import TetrominoDeposition.Sh.AnchorPathsTarget
public import TetrominoDeposition.Bar.HistoryTarget

@[expose] public section
noncomputable section

open MeasureTheory Function Set
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Upright

open Graphical Shells Anchor

universe u

/-- The ordinary clock and the two faces are those of S0. -/
abbrev path := Anchor.path

/-- Book units throughout. The untagged shift is free. -/
def pay (p : History) : ℝ := (Bar.historyReward p : ℝ) / 4
def cost (v : ℝ) (p : History) : ℝ := v * p.duration - pay p
def centred (v : ℝ) (p : History) : ℝ := -cost v p
def tilted (h : ℝ) (p : History) : ℝ := pay p + h * ((p.finish : ℝ) - p.start)

def decisions (p : History) : ℕ := p.steps.countP (fun d => d.tag.isSome)
def changes (p : History) : ℕ :=
  p.steps.countP (fun d => d.tag.isSome && d.move != 0)

/-- Q(y,x) lists the physical input first. The history starts at x. -/
def passage (n : Counts) (a b : Layer) (y x : ℤ) : WithBot ℝ :=
  top {r | ∃ p, path n a b p ∧ p.start = x ∧ p.finish = y ∧ pay p = r}

def least (v : ℝ) (n : Counts) (a b : Layer) (y x : ℤ) : WithTop ℝ :=
  Option.map (fun r => v * (time b - time a) - r) (passage n a b y x)

def exits (x : ℤ) : Set (ℤ × ℝ) :=
  {w | |w.1 - x| ≤ 1 ∧ w.2 = if w.1 = x then 1 else 3/4}

def outcomes (X : Cell.AxisZ) (o : ZeroOption) (a b : Layer) (x : ℤ) : Set (ℤ × ℝ) :=
  {w | ∃ p : History, p.Across X o a b ∧ p.start = x ∧ w = (p.finish, pay p)}

def Agreement : Prop :=
  ∀ n : Counts, good n →
    (∀ t x, outcomes (axis n) none (pre t) (post t) x =
      if ring n x t then exits x else {(x, 0)}) ∧
    ∀ s t : Time, ∀ hst : s ≤ t, ∀ x : ℤ,
      (∀ y cs r, moves (3/4) n full s x (Ioc s t) cs y r ↔
        ∃ p, path n (pre t) (pre s) p ∧ p.start = x ∧ p.finish = y ∧
          p.word = cs ∧ pay p = r) ∧
      (∀ y, passage n (pre t) (pre s) y x = best (3/4) n full s t y x) ∧
      ∀ h, IsGreatest {r | ∃ p, path n (pre t) (pre s) p ∧ p.start = x ∧ tilted h p = r}
        (score (3/4) n full x ⟨(s,t), hst⟩ .output h)

/-- The cut has three faces in increasing backward age. Both halves of
the recentered axis use edge-first marks. An omitted operation is passive. -/
def Operations : Prop :=
  ∀ n m : Counts, good n → good m →
    let X := (Cell.storeField (Cell.fieldOf n full), Cell.storeField (Cell.fieldOf m full))
    Cutting X ∧
    (∀ i shift x,
      let o : ZeroOption := some (i, shift)
      outcomes X o (before 0) between x = (if i = some x then exits x else {(x, 0)}) ∧
      outcomes X o between (after 0) x = {(if shift then x-1 else x, 0)}) ∧
    ∀ o (p : History), p.Valid X o →
      pay p = (decisions p : ℝ) - (changes p : ℝ) / 4 ∧
      ∀ c, p.On o c →
        pay (p.restrict p.first c) + pay (p.restrict c p.last) = pay p

def Geometry : Prop :=
  Anchor.RingUse ∧
  ∀ n : Counts, good n → Cutting (axis n) ∧
    ∀ a b, Span a b →
      (∀ x, {p | path n a b p ∧ p.start = x}.Finite) ∧
      (Cell.exactDepth n → ∀ y, {p | path n a b p ∧ p.finish = y}.Finite) ∧
      ∀ p, path n a b p →
        decisions p = p.steps.length ∧
        (3/4 : ℝ) * p.steps.length ≤ pay p ∧ pay p ≤ p.steps.length ∧
        |p.finish - p.start| ≤ (p.steps.length : ℤ) ∧
        ∀ q, path n a b q →
          (p.start ≤ q.start → q.finish ≤ p.finish → ∃ c, p.MeetsAt q none c) ∧
          ∀ c, p.MeetsAt q none c →
            let r := (p.restrict a c).join (q.restrict c b)
            let s := (q.restrict a c).join (p.restrict c b)
            path n a b r ∧ path n a b s ∧ pay r + pay s = pay p + pay q

/-- On deleting a stay the old faces remain available, including for
comparison on subintervals. A move at the deleted ring does not survive. -/
def Edit : Prop :=
  ∀ n m : Counts, good n → good m → ∀ (i : ℤ) (t : Time),
    (∀ j, ¬ ring n j t) →
    (∀ j u, ring m j u ↔ ring n j u ∨ (j = i ∧ u = t)) →
    ∀ a b, Span a b → a ≤ pre t → post t ≤ b →
      (∀ p, path n a b p → ∃ q, path m a b q ∧
        (∀ c, p.On none c → q.site c = p.site c) ∧
        pay q = pay p + if p.site (pre t) = i then 1 else 0) ∧
      ∀ q, path m a b q → q.site (pre t) = q.site (post t) →
        ∃ p, path n a b p ∧ (∀ c, q.On none c → p.site c = q.site c) ∧
          ∀ c d, Span c d → a ≤ c → d ≤ b →
            pay (q.restrict c d) = pay (p.restrict c d) +
              if c ≤ pre t ∧ post t ≤ d ∧ q.site (pre t) = i then 1 else 0

/-- The factorial tail concerns deterministic windows. Both orientations
are tested against the very same histories. -/
def Search : Prop :=
  (∀ n : Counts, good n → ∀ s t : Time, s ≤ t →
    ∀ p, path n (pre t) (pre s) p → ∀ side : Cell.EndFixed,
      Cell.seek side n {0} {-1,0,1} s t (side.pin p.finish p.start) p.steps.length) ∧
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts), Clocks P N →
    (∀ᵐ ω ∂P, good (N ω) ∧ Cell.exactDepth (N ω)) ∧
    ∀ side s t, s ≤ t → ∀ x,
      Cell.DepthLaw P (fun ω => Cell.seek side (N ω) {0} {-1,0,1} s t x)
        (3 * ((t : ℝ) - s))

/-- Each pair is ordered in traversal order, start then finish.
A free list ignores the second component. Repetitions are allowed. -/
abbrev Tickets (k : ℕ) := (Fin k → ℤ × ℤ) × (Fin k → ℝ)

def price {k} (pairs : Bool) (A : Tickets k) : Price :=
  if pairs then Pairs A.1 A.2 else Free (fun i => (A.1 i).1) A.2

def scored (f : Price) (p : History) (r : ℝ) : Prop :=
  ∃ u, f p.start p.finish u ∧ r = u + pay p

def totals (n : Counts) (a b : Layer) (f : Price) : Set ℝ :=
  {r | ∃ p, path n a b p ∧ scored f p r}

def contender (n : Counts) (a b : Layer) (f : Price) (l : ℝ) (p : History) : Prop :=
  path n a b p ∧ ∃ r M, scored f p r ∧ IsGreatest (totals n a b f) M ∧ M - r ≤ l

def extreme (n : Counts) (a b : Layer) (f : Price) (right : Bool) (p : History) : Prop :=
  let wins := contender n a b f 0
  wins p ∧ ∀ q, wins q → ∀ c, p.On none c →
    if right then q.site c ≤ p.site c else p.site c ≤ q.site c

def Maxima : Prop :=
  ∀ n : Counts, good n → ∀ a b, Span a b →
    (∀ y x v,
      (least v n a b y x = ⊤ ∧ passage n a b y x = ⊥ ∧
        ¬ ∃ p, path n a b p ∧ p.start = x ∧ p.finish = y) ∨
      ∃ p, path n a b p ∧ p.start = x ∧ p.finish = y ∧
        passage n a b y x = ↑(pay p) ∧ least v n a b y x = ↑(cost v p) ∧
        ∀ q, path n a b q → q.start = x → q.finish = y → pay q ≤ pay p) ∧
    ∀ k pairs (A : Tickets k),
      let f := price pairs A
      Best (totals n a b f) (top (totals n a b f)) ∧
      ∀ c, IsLayer none c → c ∈ Icc a b → ∀ l,
        {x | ∃ p, contender n a b f l p ∧ p.site c = x}.Finite

def Extremes : Prop :=
  ∀ n : Counts, good n → ∀ a b, Span a b → ∀ right k (A : Tickets k), 0 < k →
    (∃ p, extreme n a b (price false A) right p) ∧
    ∀ j (B : Tickets j) p q,
      extreme n a b (price false A) right p → extreme n a b (price false B) right q →
      ((∀ u v, (A.1 u).1 < (B.1 v).1) → ∀ c, p.On none c → p.site c ≤ q.site c) ∧
      ∀ c, p.MeetsAt q none c → p.restrict c b = q.restrict c b

abbrev Problem (k : ℕ) := Counts × Face × Face × Tickets k

/-- A missing maximum and its numerical part are read separately.
The test is joint in endpoints, offers, tolerance, cut and queried site. -/
def ListReader : Prop :=
  ∀ k pairs, ∃ (M : Problem k → WithBot ℝ) (E : Set (Problem k × ℝ × Face × ℤ)),
    MeasurableSet {w | M w = ⊥} ∧ Measurable (fun w => (M w).unbotD 0) ∧
    MeasurableSet E ∧
    ∀ n : Counts, good n → ∀ a b : Face, Span (layer a) (layer b) → ∀ A : Tickets k,
      let f := price pairs A
      M (n,a,b,A) = top (totals n (layer a) (layer b) f) ∧
      ∀ l (c : Face) x, layer c ∈ Icc (layer a) (layer b) →
        (((n,a,b,A),l,c,x) ∈ E ↔
          ∃ p, contender n (layer a) (layer b) f l p ∧ p.site (layer c) = x)

/-- One path before any queries. The trace records physical time,
departure and absolute exit at every decision in backward order. -/
def ExtremeReader : Prop :=
  ∀ k, 0 < k → ∀ right,
    ∃ (site : Problem k × Face → ℤ) (len : Problem k → ℕ)
      (trace : Problem k × ℕ → Time × ℤ × ℤ),
    Measurable site ∧ Measurable len ∧ Measurable trace ∧
    ∀ n : Counts, good n → ∀ a b : Face, Span (layer a) (layer b) → ∀ A : Tickets k,
      let w : Problem k := (n,a,b,A)
      ∃ p, extreme n (layer a) (layer b) (price false A) right p ∧
        (∀ c, p.On none (layer c) → site (w,c) = p.site (layer c)) ∧
        len w = p.steps.length ∧
        ∀ j (d : Decision), p.steps[j]? = some d →
          ∃ t x, d.post = post t ∧ d.tag = some (x,true) ∧ ring n x t ∧
            p.site (pre t) = x ∧ p.site (post t) = x + d.move ∧
            trace (w,j) = (t,x,x+d.move)

end TetrominoDeposition.Sh.Upright

namespace TetrominoDeposition.Sh

structure UprightPaths.{u} : Prop where
  agreement : Upright.Agreement
  operations : Upright.Operations
  geometry : Upright.Geometry
  join : Bar.BarRewardJoin
  edit : Upright.Edit
  search : Upright.Search.{u}
  maxima : Upright.Maxima
  extremes : Upright.Extremes
  listReader : Upright.ListReader
  extremeReader : Upright.ExtremeReader

end TetrominoDeposition.Sh
