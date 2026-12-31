/- Le Chen. The four assignments in each coordinate system. -/
module

public import TetrominoDeposition.Sh.SquareMatch.Assembly.Pure
public import TetrominoDeposition.Sh.SquareMatch.Assembly.Product
public import TetrominoDeposition.Sh.Swap.Bulk
public import TetrominoDeposition.Sh.Swap.Almost
public import TetrominoDeposition.Exchange.Radii.Success

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Function Set
open scoped Classical ENNReal

namespace TetrominoDeposition.Sh.SquareMatch.Build

open Shells Exchange Graphical
open Shells.Variables (Scales Readers radius side assign)
open Cell (AxisZ Copies)
open Cuts (Data)

universe u

open Anchor Swap.Restore
open Cell (fillAt Tag)

variable {t : Swap.Trial} {F : Design} {G : Set Pairs} {τ : Measure Cut}
  {j : ℕ} {x y : Pairs} {v : ℝ}

def Pass (t : Swap.Trial) (F : Design) (v : ℝ) (j : ℕ) (z : Copies) : Prop :=
  Admitted F.E F.Φ t.B.S v (radius j) t.B.D t.B.h ((t.n : ℝ)^(6 : ℝ)) z

/-- Reread the tests after either the empty list or the single swap. -/
lemma admits (op : Operations t.M.C t.T G (t.M.swap t.T) (t.M.fill t.T))
    (hρ : t.B.ρ < 1/2) (hn : 1 ≤ (t.n : ℝ)) (ht : AllTests t.B F v t.n)
    (hx : Plain t F G x) (hj : j ∈ t.indices) (hs : x ∈ t.shells j) :
    Pass t F v j (t.viewAt x) := by
  intro k l
  obtain ⟨hreg,hsome⟩ := Radii.assigned_regular (S := t.B.S) (r := radius j) (D := t.B.D)
    t.M.translates op hx.clean k l
  refine ⟨hreg,?_,?_,?_⟩
  · intro a i ha
    obtain ⟨e,he⟩ := hsome a (i,false) ha
    exact hx.only e a i he
  · intro z
    constructor
    · intro ha
      obtain ⟨e,he⟩ := hsome _ z ha
      exact (hx.faces j e z).1 he
    · intro ha
      obtain ⟨e,he⟩ := hsome _ z ha
      exact (hx.faces j e z).2 he
  · obtain ⟨L,hL,he⟩ := Radii.assigned_assign t.B.S t.B.D j (t.viewAt x) k l
    obtain ⟨h₁,h₂⟩ := radius_range (d := 1-t.B.ρ/2) (e := 1-t.B.ρ/4) (by linarith) hn hj
    rw [he]
    exact ht j h₁ h₂ _ hx.good hs L hL k

def Sound (t : Swap.Trial) (x : Pairs) :=
  ∀ k, (t.original x k).Valid ∧ (t.original x k).Quiet

lemma sound (op : Operations t.M.C t.T G (t.M.swap t.T) (t.M.fill t.T))
    (ha : t.Allowed) (hx : x ∈ G) (hi : t.InteriorCuts x)
    (h : ∀ k, good (Swap.counts (side k x.2))) : Sound t x := by
  intro k
  have ho := hi k
  have ht : 0 < t.T := ho.1.trans ho.2
  refine ⟨⟨h k,fun i _ => ((ha k).2 i).1,?_⟩,?_⟩
  · change (side k x.1).1 ∈ Ioo 0 (t.T.toNNReal : ℝ)
    rwa [Real.coe_toNNReal _ ht.le]
  · intro i
    have hq : ¬ Launch (side k x.2).1 ((side k x.1).1 - t.T) (i,true) := by
      cases k
      · exact (op.quiet x hx (i,true)).2
      · exact (op.quiet x hx (i,true)).1
    rw [Swap.true_launch _ _ (sub_nonpos.mpr ho.2.le),neg_sub,← Swap.Trial.rest_eq hi k,
      Real.toNNReal_coe] at hq
    exact hq

lemma sees (hx : Sound t x) (k : Bool) :
    Sees (side k (t.viewAt x)) (t.original x k) :=
  fun _ i _ h => (Swap.Trial.launch_view k (hx k).1 (hx k).2 h i).symm

/-- The trial reads the exterior cut and list of k and the inside of l. -/
lemma sees_swap (op : Operations t.M.C t.T G (t.M.swap t.T) (t.M.fill t.T)) (hx : x ∈ G)
    (h : Sound t x) (h' : Sound t (t.M.swap t.T (t.B.box j) x)) (k l : Bool) :
    Sees (Match.assigned t.B.S (radius j) t.B.D (t.viewAt x) k l) (t.assigned j x k l) := by
  unfold Match.assigned Swap.Trial.assigned
  split
  · exact sees h k
  · have he : t.viewAt (t.M.swap t.T (t.B.box j) x) =
        Cell.exchangeAt (Match.hole t.B.S (radius j) t.B.D 1) (t.viewAt x) :=
      (op.swap_good _ _ hx).2
    rw [← he]
    exact sees h' k

lemma assignment (op : Operations t.M.C t.T G (t.M.swap t.T) (t.M.fill t.T))
    (k l : Bool) : ∃ m, t.assigned j x k l =
      Refill.trial (specimen t k) m (side k x.1) := by
  unfold Swap.Trial.assigned
  split
  · exact ⟨_,rfl⟩
  · refine ⟨Swap.counts (side k (t.M.swap t.T (t.B.box j) x).2),?_⟩
    unfold Swap.Trial.original
    rw [(op.cuts _ _ x.2).1]
    rfl

end TetrominoDeposition.Sh.SquareMatch.Build
