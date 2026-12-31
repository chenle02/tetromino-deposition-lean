/- Le Chen. All constants for one assignment, in their order of choice. -/
module

public import TetrominoDeposition.Sh.SquareMatch.OneRadius.Trace

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Function Set
open scoped Classical ENNReal

namespace TetrominoDeposition.Sh.SquareMatch.Join

open Shells Exchange Anchor
open Shells.Lines (Datum Allowed)
open Exchange.Match (stripStart stripSpan stripLines owner assigned seen hole)
open Cell (Tag fillAt)
open Shells.Variables (Scales Readers radius side assign)
open Cell (AxisZ Copies)
open Cuts (Data)

universe u

open Exchange.Match (Bounds Radii Sizes)
variable {E : Bounds} {c : Radii E} {ξ ξ' : ℝ} {f : c.Wide ξ} {g : f.Fine ξ'} {a : g.Last}
  {S : Scales} {v r D h R : ℝ} {s sk sl t : Board} {q qk ql : Bool → History}
  {b bk bl : Bool → ℝ}

  {X : AxisZ} {Q : Set (ℝ × Tag)} {σ a₀ a₁ : Fin 4 → ℝ} {z : Walk} {J : Bool}

open Shells.Variables (time_mono nearTime nearSite earlier before_layer after_layer
  on_first on_last before_after)
open Shells.CuttingPlanarity
open Refill (cost)

def high (c : Radii E) (D : ℝ) := 3 + 28*E.bound (D+2) 1 + 5*(c.Dc+1)

abbrev joint (S : Scales) (v r : ℝ) (sk sl : Board) (qk ql : Bool → History)
    (bk bl : Bool → ℝ) : ∀ i : Fin 4, Fin (stripLines i) → Datum :=
  drawnLines S v r (level v qk) (level v ql) sk sl qk ql bk bl meetAt 0

lemma strip_between {x : ℝ} {i : Fin 4} (hx : x ∈ strips r i) :
    r/2 < |x| ∧ |x| < 2*r := by
  obtain ⟨h1,h2⟩ := hx
  fin_cases i <;> simp [stripStart,stripSpan] at h1 h2
  · exact ⟨lt_abs.mpr (.inr (by linarith)),abs_lt.mpr ⟨by linarith,by linarith⟩⟩
  · exact ⟨lt_abs.mpr (.inr (by linarith)),abs_lt.mpr ⟨by linarith,by linarith⟩⟩
  · exact ⟨lt_abs.mpr (.inl (by linarith)),abs_lt.mpr ⟨by linarith,by linarith⟩⟩
  · exact ⟨lt_abs.mpr (.inl (by linarith)),abs_lt.mpr ⟨by linarith,by linarith⟩⟩

structure Stage (a : g.Last) (S : Scales) (v r D h R : ℝ) (σ : Fin 4 → ℝ)
    (sk sl t : Board) (X : AxisZ) (Q : Set (ℝ × Tag))
    (qk ql : Bool → History) (bk bl : Bool → ℝ) : Prop where
  one : ξ ≤ 1
  order : ξ' ≤ ξ
  box : c.D₁+4 ≤ D
  extra : 2 ≤ c.K₁
  tight : 8*g.η₀ ≤ g.ε
  move : 4*g.η₀ ≤ E.d c.K 1 g.η
  pos : 0 < h
  short : h ≤ g.h₀
  size : Sizes g S r
  bonus : 1 ≤ g.η₀ * S.B r
  shift : 2 ≤ g.η₀ * S.W r
  rate : ∀ i, 10*high c D ≤ σ i
  outer : Equipped a S v r D h R sk qk bk
  inner : Equipped a S v r D h R sl ql bl
  same : t.base.T = sk.base.T ∧ t.base.o = sk.base.o ∧ t.base.A = sk.base.A ∧ t.base.B = sk.base.B
  around : Around t.base t.axis
  passes : AllPass g S v r D h R X
  regular : RegularAxis X
  finite : Q.Finite
  adds : ∀ x z, Launch t.axis x z ↔ Launch X x z ∨ (x,z) ∈ Q
  strip : ∀ q ∈ Q, ∃ i, q.1 ∈ strips r i
  bounds : ∀ q ∈ Q, |q.1| ≤ 2*r ∧ |(q.2.1:ℝ)| ≤ D*S.W r
  outside : ∀ x (z : Tag), ¬ (|x| ≤ r ∧ |(z.1:ℝ)| ≤ D*S.W r) →
    (Launch X x z ↔ Launch sk.axis x z)
  inside : ∀ y (j : ℤ) i, h*r ≤ |y| → |y| ≤ r/2 → |(j:ℝ)| < D*S.W r →
    (Launch X y (j,i) ↔ Launch sl.axis y (j,i))
  follows : ∀ i j, Follows S v (stripStart r i) r (stripSpan i) a.e (σ i)
    (joint S v r sk sl qk ql bk bl i j) t.axis
  single : ∀ i, Single S v (stripStart r i) r (stripSpan i) a.e (σ i) (high c D)
    (joint S v r sk sl qk ql bk bl i) {q ∈ Q | q.1 ∈ strips r i} t.axis

namespace Stage

variable (P : Stage a S v r D h R σ sk sl t X Q qk ql bk bl)
include P

lemma hD : c.D₁ ≤ D := by linarith [P.box]
lemma hD' : 1 ≤ D := by linarith [P.box,c.box.2.1,c.two]
lemma hW : 0 < S.W r := zero_lt_one.trans_le P.size.one
lemma hB : 1 ≤ S.B r := by
  have h₁ : g.η₀ ≤ 1 := by linarith [g.join,g.small,P.one,P.order]
  linarith [P.bonus,mul_le_mul_of_nonneg_right h₁ P.size.B_pos.le]

lemma allowed (i : Fin 4) :
    Allowed c.Dc f.δs (stripSpan i) (joint S v r sk sl qk ql bk bl i) := by
  fin_cases i
  · exact P.outer.allowed P.size P.one P.order 0
  · exact P.inner.allowed P.size P.one P.order 1
  · exact P.inner.allowed P.size P.one P.order 2
  · exact P.outer.allowed P.size P.one P.order 3

lemma drawn : Walk.Drawn S v r c.Dc f.δs a.e (high c D) σ
    (joint S v r sk sl qk ql bk bl) Q t.axis :=
  fun i => ⟨P.allowed i,P.single i⟩

lemma off : Walk.Off t.axis X Q :=
  fun u z hn => (P.adds u z).trans (or_iff_left hn)

lemma launched : ∀ q ∈ Q, Launch t.axis q.1 q.2 :=
  fun _ hq => (P.adds _ _).mpr (.inr hq)

lemma range : 8*r ≤ sk.cut.1 ∧ 8*r ≤ sk.rest ∧ sk.hor ≤ R := P.outer.small.orig.room

lemma high_large : c.Dc+1 < high c D ∧
    1+7*(4*E.bound (D+2) 1)+4*(c.Dc+a.e) < high c D := by
  have := E.one_le (show 1 ≤ D+2 by linarith [P.hD']) (le_refl (1:ℝ))
  unfold high
  constructor <;> linarith [P.one,P.order,c.two,a.tiny,g.small]

end Stage

end TetrominoDeposition.Sh.SquareMatch.Join
