/-
Le Chen. T:sh-order. Ordinary paths of square anchors. Book, Chapter 20. Statement
only.
-/
module

public import TetrominoDeposition.Sh.PathTarget
public import TetrominoDeposition.Graphical.Marked
public import TetrominoDeposition.Shells.Ordinary

@[expose] public section
noncomputable section

open MeasureTheory Function Set
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Anchor

open Graphical Shells

/-- Read in increasing backward age, at coordinate minus physical time.
The first half of the axis is unused. All ordinary departures have tag true. -/
def axis (n : Counts) : Cell.AxisZ :=
  (Cell.storeField (Cell.fieldOf 0 full), Cell.storeField (Cell.fieldOf n full))

def pre (t : Time) : Layer := before (-(t : ℝ))
def post (t : Time) : Layer := after (-(t : ℝ))

def Span (a b : Layer) : Prop :=
  IsLayer none a ∧ IsLayer none b ∧ a ≤ b ∧ b ≤ post 0

def path (n : Counts) (a b : Layer) (p : History) : Prop :=
  p.Across (axis n) none a b

/-- This reward is for ordinary paths only. Every recorded decision pays one.
In particular, a step of offset zero consumes a launch. -/
def pay (p : History) : ℝ := p.steps.length

def used (n : Counts) (p : History) : Finset Key :=
  (p.steps.filterMap fun d => d.tag.map fun z =>
    (z.1, leftLim (n z.1) (-time d.post).toNNReal)).toFinset

/-- Repeated sites are allowed. The maximum retains the best offer. -/
structure Sources where
  size : ℕ
  nonempty : 0 < size
  site : Fin size → ℤ
  offer : Fin size → ℝ

def Separated (A B : Sources) : Prop :=
  ∀ i j, A.site i < B.site j

def fromList (A : Sources) (p : History) (v : ℝ) : Prop :=
  ∃ i, p.start = A.site i ∧ v = A.offer i + pay p

def top (S : Set ℝ) : WithBot ℝ :=
  if S.Nonempty then ↑(sSup S) else ⊥

def arrival (n : Counts) (A : Sources) (a b : Layer) (x : ℤ) : WithBot ℝ :=
  top {v | ∃ p, path n a b p ∧ fromList A p v ∧ p.finish = x}

def continuation (n : Counts) (a b : Layer) (x : ℤ) : WithBot ℝ :=
  top {v | ∃ p, path n a b p ∧ p.start = x ∧ v = pay p}

def totals (n : Counts) (A : Sources) (a b : Layer) : Set ℝ :=
  {v | ∃ p, path n a b p ∧ fromList A p v}

def extreme (n : Counts) (A : Sources) (a b : Layer) (right : Bool) (p : History) : Prop :=
  let wins := fun q => path n a b q ∧ ∃ v, fromList A q v ∧ IsGreatest (totals n A a b) v
  wins p ∧ ∀ q, wins q → ∀ c, p.On none c →
    if right then q.site c ≤ p.site c else p.site c ≤ q.site c

/-- Both layers are available at the same physical instant. The usual
physical window (s,t] goes from pre t to pre s. -/
def PathAgreement : Prop :=
  ∀ n : Counts, good n →
    (∀ (t : Time) (i : ℤ),
      {w | ∃ p, path n (pre t) (post t) p ∧ p.start = i ∧ w = (p.finish, pay p)} =
        if ring n i t then {w : ℤ × ℝ | |w.1 - i| ≤ 1 ∧ w.2 = 1} else {(i, 0)}) ∧
    ∀ (s t : Time) (hst : s ≤ t), ∀ i x : ℤ,
      (∀ cs v, moves 1 n full s i (Ioc s t) cs x v ↔
        ∃ p, path n (pre t) (pre s) p ∧ p.start = i ∧ p.finish = x ∧
          p.word = cs ∧ pay p = v) ∧
      (∀ A : Sources, arrival n A (pre t) (pre s) x =
        Finset.univ.sup (fun j : Fin A.size =>
          (↑(A.offer j) : WithBot ℝ) + best 1 n full s t x (A.site j))) ∧
      continuation n (pre t) (pre s) i =
        ↑(Sh.score 1 n full i ⟨(s,t), hst⟩ .output 0)

/-- Splitting at one common layer loses no decision. The two joins at a
meeting exchange the suffixes, including all subsequent paid stays. -/
def Geometry : Prop :=
  ∀ n : Counts, good n → Cutting (axis n) ∧
    ∀ a b, Span a b →
      (∀ i, {p | path n a b p ∧ p.start = i}.Finite) ∧
      ∀ p q, path n a b p → path n a b q →
        (p.start ≤ q.start → q.finish ≤ p.finish → ∃ c, p.MeetsAt q none c) ∧
        ∀ c, p.MeetsAt q none c →
          let u := (p.restrict a c).join (q.restrict c b)
          let v := (q.restrict a c).join (p.restrict c b)
          path n a b u ∧ path n a b v ∧ pay u + pay v = pay p + pay q

def RingUse : Prop :=
  ∀ n : Counts, good n → ∀ a b, Span a b → ∀ p, path n a b p →
    (used n p).card = p.steps.length ∧
    (∀ k, k ∈ used n p ↔ ∃ t : Time, ring n k.1 t ∧
      k.2 = leftLim (n k.1) t ∧ p.Uses (-(t : ℝ)) (k.1, true)) ∧
    (∀ c d, Span c d → ∀ q, path n c d q →
      (Disjoint (used n p) (used n q) ↔ p.SeparateUses q)) ∧
    ∀ m : Counts, good m →
      (∀ t : Time, a ≤ pre t → post t ≤ b →
        (ring n (p.site (pre t)) t ↔ ring m (p.site (pre t)) t)) →
      path m a b p

/-- A single extra launch can be taken as a stay. The site on every
old layer is preserved. -/
def InsertStay : Prop :=
  ∀ n m : Counts, good n → good m → ∀ (i : ℤ) (t : Time),
    (∀ j, ¬ ring n j t) →
    (∀ j u, ring m j u ↔ ring n j u ∨ (j = i ∧ u = t)) →
    ∀ a b, Span a b → a ≤ pre t → post t ≤ b →
      ∀ p, path n a b p → ∃ q, path m a b q ∧
        (∀ c, p.On none c → q.site c = p.site c) ∧
        pay q = pay p + if p.site (pre t) = i then 1 else 0

/-- Maxima at either layer, including the entire set of positions
available at a prescribed score threshold. Missing arrivals stay bottom. -/
def ListMaxima : Prop :=
  ∀ n : Counts, good n → ∀ A : Sources, ∀ a b, Span a b →
    (∀ x, Best {v | ∃ p, path n a b p ∧ fromList A p v ∧ p.finish = x}
      (arrival n A a b x)) ∧
    (∀ x, ∃ v : ℝ, continuation n a b x = ↑v ∧
      IsGreatest {r | ∃ p, path n a b p ∧ p.start = x ∧ r = pay p} v) ∧
    ∃ M : ℝ, IsGreatest (totals n A a b) M ∧
      ∀ c, IsLayer none c → c ∈ Icc a b →
        let f := fun x => arrival n A a c x + continuation n c b x
        IsGreatest (range f) (↑M : WithBot ℝ) ∧
        (∀ h : ℝ, {x | (↑h : WithBot ℝ) ≤ f x}.Finite) ∧
        ∀ x (h : ℝ), (↑h : WithBot ℝ) ≤ f x ↔
          ∃ p v, path n a b p ∧ fromList A p v ∧ p.site c = x ∧ h ≤ v

/-- The choice is extreme simultaneously at all layers. -/
def Extremes : Prop :=
  ∀ n : Counts, good n → ∀ a b, Span a b → ∀ right A,
    (∃ p, extreme n A a b right p) ∧
    ∀ B p q, extreme n A a b right p → extreme n B a b right q →
      (Separated A B → ∀ c, p.On none c → p.site c ≤ q.site c) ∧
      ∀ c, p.MeetsAt q none c → p.restrict c b = q.restrict c b

abbrev Face := Time × Bool
def layer (d : Face) : Layer := if d.2 then post d.1 else pre d.1

/-- One jointly measurable site reader per list and direction, with
correctness only required on good counts. The winner precedes the query. -/
def ExtremeReader : Prop :=
  ∀ (A : Sources) (right : Bool),
    ∃ f : Counts × Face × Face × Face → ℤ, Measurable f ∧
      ∀ n : Counts, good n → ∀ a b : Face, Span (layer a) (layer b) →
        ∃ p, extreme n A (layer a) (layer b) right p ∧
          ∀ c : Face, p.On none (layer c) → f (n,a,b,c) = p.site (layer c)

end TetrominoDeposition.Sh.Anchor

namespace TetrominoDeposition.Sh

def AnchorPaths : Prop :=
  Anchor.PathAgreement ∧ Anchor.Geometry ∧ Anchor.RingUse ∧ Anchor.InsertStay ∧
  Anchor.ListMaxima ∧ Anchor.Extremes ∧ Anchor.ExtremeReader

end TetrominoDeposition.Sh
