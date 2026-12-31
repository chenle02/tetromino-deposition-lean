/- Le Chen. The deterministic problem for a fixed pair of cuts. -/
module

public import TetrominoDeposition.Sh.SquareMatch.OneRadius.Eight
public import TetrominoDeposition.Exchange.MatchJoinTarget
public import TetrominoDeposition.Exchange.MatchFilled

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Function Set
open scoped Classical ENNReal

namespace TetrominoDeposition.Sh.SquareMatch.Join

open Shells Exchange Graphical Anchor
open Shells.Lines (Datum Allowed)
open Exchange.Match (stripStart stripSpan stripLines owner assigned seen hole)
open Cell (Tag fillAt)
open Shells.Variables (Scales Readers radius side assign)
open Cell (AxisZ Copies)
open Cuts (Data)

universe u

def Lined (S : Scales) (v r D e Hc : ℝ) (σ : Fin 4 → ℝ) (pts : Bool → Set (ℝ × Tag))
    (l : ∀ i : Fin 4, Bool → Fin (stripLines i) → Datum) (Y : Copies) : Prop :=
  ∀ (k k' : Bool) (i : Fin 4),
    (∀ j, Follows S v (stripStart r i) r (stripSpan i) e (σ i) (l i (owner i k k') j)
      (assigned S r D Y k k')) ∧
    Single S v (stripStart r i) r (stripSpan i) e (σ i) Hc (l i (owner i k k'))
      {z ∈ seen S r D pts k k' |
        z.1 ∈ Ioo (stripStart r i) (stripStart r i+stripSpan i*r)} (assigned S r D Y k k')

abbrev Schedule := ∀ i : Fin 4, Bool → Fin (stripLines i) → Datum

/-- A common schedule, before the additions and all the fillings.
The assignment (k,l) uses the cuts of k and the inner arrays of l. -/
def Reconstruct (E : Match.Bounds) (Φ : Finset (ℝ × ℝ × ℝ)) (S : Scales)
    (v r D₀ D ξ ξ' w h τ Dc δ Hc e : ℝ) (σ : Fin 4 → ℝ) : Prop :=
  ∀ (Z : Copies) (L R : ℝ) (d : Bool → Data) (m : Bool → Counts) (o : Bool → Cut),
    let s := fun k => Refill.trial (d k) (m k) (o k)
    0 < L → 5*L ≤ τ * S.B r →
    (∀ k, Sees (side k Z) (s k) ∧ Ready S r L τ R (s k) ∧
      Refill.Tests S (d k) (m k) (o k) r D₀ ξ ξ' w) →
    Admitted E Φ S v r D h R Z →
    ∃ l : Schedule, (∀ i k, Allowed Dc δ (stripSpan i) (l i k)) ∧
    ∀ (Y f : Copies) (pts : Bool → Set (ℝ × Tag)), Match.Added S r D pts Z Y →
      (∀ k q, q ∈ pts k → q.2.2 = true) →
      Admitted E Φ S v r D h R (fillAt (hole S r D h) Z f) →
      Lined S v r D e Hc σ pts l (fillAt (hole S r D h) Y f) →
      ∀ (k i : Bool) (m' : Counts), let t := Refill.trial (d k) m' (o k)
        t.Valid → t.Quiet →
        Sees (assigned S r D (fillAt (hole S r D h) Y f) k i) t →
        let V := windows S r D h w
        V.Fits t ∧ V.Catches t L ∧ Swap.Trial.Arrays V (s i) t ∧
          ∀ J, |t.best J - (s k).best J - (∑ i, σ i) * S.B r| ≤ S.B r

def Geometry (S : Scales) (v : ℝ) : Prop :=
  ∀ E : Match.Bounds, ∃ Dc D₀ D₁ : ℝ, 2 ≤ Dc ∧ 1 ≤ D₀ ∧ D₀ ≤ D₁ ∧ Dc+2 < D₁ ∧
    ∀ D, D₁ ≤ D → ∀ ξ : ℝ, 0 < ξ → ξ ≤ 1 → ∃ w : ℝ, w ∈ Ioo 0 (1/4) ∧
    ∀ ξ' : ℝ, 0 < ξ' → ξ' ≤ ξ → ∃ (Φ : Finset (ℝ × ℝ × ℝ)) (h₀ : ℝ),
      (∀ φ ∈ Φ, 1 ≤ φ.1 ∧ 1 ≤ φ.2.1 ∧ 0 < φ.2.2) ∧ h₀ ∈ Ioo 0 (1/16) ∧
    ∀ h : ℝ, 0 < h → h ≤ h₀ → ∃ τ : ℝ, 0 < τ ∧ Originals E Φ S v D w h τ ∧
    ∃ δ Hc e : ℝ, 0 < δ ∧ δ < 1 ∧ Dc+1 < Hc ∧ 0 < e ∧ e < δ/20 ∧
    ∃ r₁ : ℝ, ∀ r : ℝ, r₁ ≤ r → S.t₀ ≤ r → ∀ σ : Fin 4 → ℝ, (∀ i, 10*Hc ≤ σ i) →
      Reconstruct E Φ S v r D₀ D ξ ξ' w h τ Dc δ Hc e σ

lemma lined_fill {S : Scales} {v r D h e Hc R : ℝ} {σ : Fin 4 → ℝ}
    {E : Match.Bounds} {Φ : Finset (ℝ × ℝ × ℝ)} {Z Y f : Copies} {l : Schedule}
    {pts : Bool → Set (ℝ × Tag)} (hr : 0 < r) (hh : h ∈ Ioo 0 (1/2))
    (hY : ∀ k, RegularAxis (side k Y))
    (ha : Admitted E Φ S v r D h R (fillAt (hole S r D h) Z f))
    (hl : Lined S v r D e Hc σ pts l Y) :
    Lined S v r D e Hc σ pts l (fillAt (hole S r D h) Y f) := by
  have hf (k : Bool) : RegularAxis (side k (fillAt (hole S r D h) Z f)) := by
    have := (ha k k).1
    rwa [assigned,ite_eq_left rfl] at this
  intro k k' i
  have eq (t : ℝ) (ht : t ∈ Icc (stripStart r i) (stripStart r i + stripSpan i*r)) (z : Tag) :=
    (Match.filled_launch (S := S) (D := D) (f := f) (mul_nonneg hh.1.le hr.le)
      (fun m => Match.counted (hY m)) (Match.counted_filled hY hf) k k'
      (t := t) (by nlinarith [Match.strip_far hr i ht.1 ht.2,hh.2]) z).symm
  exact ⟨fun j => follows_same eq ((hl k k' i).1 j),
    single_same eq (Subset.rfl) (hl k k' i).2⟩

end TetrominoDeposition.Sh.SquareMatch.Join
