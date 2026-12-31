/- Le Chen. The common schedule and every choice of the two copies after filling. -/
module

public import TetrominoDeposition.Sh.SquareMatch.OneRadius.Arrays
public import TetrominoDeposition.Sh.SquareMatch.OneRadius.FromGeometry
public import TetrominoDeposition.Exchange.MatchGlueAxis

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

open Graphical (Counts)
variable {Φ : Finset (ℝ × ℝ × ℝ)} {Z : Copies} {L : ℝ}

structure Setup (a : g.Last) (S : Scales) (r D h : ℝ) (σ : Fin 4 → ℝ)
    (Φ : Finset (ℝ × ℝ × ℝ)) : Prop where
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
  tests : g.tests D ⊆ Φ

lemma diagonal (hT : Admitted E Φ S v r D h R Z) (k : Bool) :
    Passes E Φ S v r h R (side k Z) := by
  have := hT k k
  rwa [Match.assigned_self] at this

namespace Setup
variable (F : Setup a S r D h σ Φ)
include F

lemma prepare {d : Data} {n : Counts} {o : Cut}
    (ht : Passes E Φ S v r h R X) (he : Sees X (Refill.trial d n o))
    (hr : Ready S r L a.τ R (Refill.trial d n o))
    (hx : Refill.Tests S d n o r c.D₀ ξ ξ' f.w) :
    ∃ q b, Equipped a S v r D h R (board d n o X) q b := by
  have ha : Around (Refill.trial d n o) X := ⟨hr.valid,hr.quiet,ht.2.1,he⟩
  exact equip F.size F.one F.order ht.1
    ⟨ha,⟨L,hr⟩,many ha hr.room.1 hr.room.2.1 hx⟩ (fun φ hφ => ht.2.2.2 φ (F.tests hφ))

theorem reconstruct (v : ℝ) :
    Reconstruct E Φ S v r c.D₀ D ξ ξ' f.w h a.τ c.Dc f.δs (high c D) a.e σ := by
  intro Z L R d n o _ _ hL hs hT
  let s (k : Bool) := board (d k) (n k) (o k) (side k Z)
  have eq (k : Bool) : ∃ q b, Equipped a S v r D h R (s k) q b :=
    F.prepare (diagonal hT k) (hs k).1 (hs k).2.1 (hs k).2.2
  choose q b he using eq
  let l : Schedule := fun i m => chosen S v r (s m) (q m) (b m) i
  refine ⟨l,fun i m => (he m).allowed F.size F.one F.order i,?_⟩
  intro Y U pts hA htag hF hLn k k' m _ hv hq hc
  let t := board (d k) m (o k) (assigned S r D (fillAt (hole S r D h) Y U) k k')
  let X := assigned S r D (fillAt (hole S r D h) Z U) k k'
  let Q := seen S r D pts k k'
  have hr := F.size.r_pos
  have hW : 0 ≤ S.W r := zero_le_one.trans F.size.one
  have h16 := F.short.trans g.sixteenth.le
  have hZ := fun k => (diagonal hT k).1
  have hf := fun k => (diagonal hF k).1
  have ha (x z) : Launch t.axis x z ↔ Launch X x z ∨ (x,z) ∈ Q :=
    hA.launch hZ hf hr F.pos.le h16 x z
  have hfalse (x j) : ¬ Launch t.axis x (j,false) := by
    rw [ha]
    rintro (hy | hy)
    · exact (hF k k').2.1 _ _ hy
    obtain ⟨i,hi⟩ := Match.seen_or hy
    exact Bool.noConfusion (htag i _ hi)
  have el (i : Fin 4) : l i (owner i k k') =
      joint S v r (s k) (s k') (q k) (q k') (b k) (b k') i := by
    fin_cases i <;> rfl
  have P : Stage a S v r D h R σ (s k) (s k') t X Q (q k) (q k') (b k) (b k') := {
    one := F.one
    order := F.order
    box := F.box
    extra := F.extra
    tight := F.tight
    move := F.move
    pos := F.pos
    short := F.short
    size := F.size
    bonus := F.bonus
    shift := F.shift
    rate := F.rate
    outer := he k
    inner := he k'
    same := ⟨rfl,rfl,rfl,rfl⟩
    around := ⟨hv,hq,hfalse,hc⟩
    passes := all_pass (fun φ hφ => (hF k k').2.2.2 φ (F.tests hφ)) hr.le hW
    regular := (hF k k').1
    finite := hA.seen_finite
    adds := ha
    strip := hA.seen_in
    bounds := hA.seen_box hW
    outside := fun x z hx => Match.filled_outside hZ hf hr F.pos.le h16 x z hx
    inside := fun y j i k1 k2 k3 =>
      Match.hole_agrees hZ hf hr.le F.pos.le (diagonal hT k').2.2.1
        (diagonal hF k').2.2.1 k k1 (by linarith) k3.le
    follows := fun i j => by rw [← el]; exact (hLn k k' i).1 j
    single := fun i => by rw [← el]; exact (hLn k k' i).2 }
  exact P.conclude hL

end Setup

end TetrominoDeposition.Sh.SquareMatch.Join
