/-
Le Chen. T:sh-order, I14b, I14c. The arrivals and the continuations of a
system between any two ordinary layers are attained maxima.
This is the part Maxima of UprightPaths, read on the relative axis.
-/
module

public import TetrominoDeposition.Sh.UprightMatch.Cost
public import TetrominoDeposition.Sh.UprightWindowsProofPlace
public import TetrominoDeposition.Shells.Variables.Passive
public import TetrominoDeposition.Shells.Diameter.SpliceStay

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set

namespace TetrominoDeposition.Sh.Upright.MatchPort

open Shells Exchange
open Shells.Variables (before_layer after_layer)
open Exchange (movePath moveStep moveLayer moveLayer_before moveLayer_le moveLayer_neg'
  moveLayer_isLayer)
open Exchange.Windows (place place_finish place_start place_across Placed before_iff after_before)
open Windows (place_pay)

universe u

variable {s : System} {a b : Layer} {p : History}

lemma placed (hs : Windows.Admissible s) (ha : before (-s.cut.1) ≤ a) (hb : b ≤ before s.rest) :
    Placed s.rest s.cut.2 (moveLayer (-s.rest) a) (moveLayer (-s.rest) b)
      (Anchor.axis s.counts) s.axis := by
  refine fun x i e h1 h2 => Windows.placed hs le_rfl le_rfl x i e ?_ ?_
  · refine le_trans ?_ h1
    rw [sub_eq_add_neg,← moveLayer_before]
    exact moveLayer_le.mpr ha
  · refine h2.trans ?_
    rw [sub_eq_add_neg,← moveLayer_before]
    exact moveLayer_le.mpr hb

/-- Totals on the relative axis are attained, for any list of tickets. -/
theorem list_best (paths : UprightPaths.{u}) (hs : Windows.Admissible s)
    (la : IsLayer none a) (lb : IsLayer none b) (hab : a ≤ b)
    (ha : before (-s.cut.1) ≤ a) (hb : b ≤ before s.rest) {k : ℕ} (pairs : Bool)
    (A : Tickets k) {X : Set ℝ}
    (hX : ∀ x, x ∈ X ↔ ∃ p : History, p.Across s.axis none a b ∧
      ∃ u, price pairs A (p.start+s.cut.2) (p.finish+s.cut.2) u ∧ x = u + pay p) :
    Best X (Anchor.top X) := by
  have hsp : Anchor.Span (moveLayer (-s.rest) a) (moveLayer (-s.rest) b) := by
    refine ⟨moveLayer_isLayer la,moveLayer_isLayer lb,moveLayer_le.mpr hab,?_⟩
    refine (moveLayer_le.mpr hb).trans ?_
    rw [moveLayer_before,add_neg_cancel,Anchor.post,NNReal.coe_zero,neg_zero]
    exact (Diameter.splice_before_lt_after 0).le
  have hP := placed hs ha hb
  have h := ((paths.maxima s.counts hs.good _ _ hsp).2 k pairs A).1
  have e : X = totals s.counts (moveLayer (-s.rest) a) (moveLayer (-s.rest) b)
      (price pairs A) := by
    ext x
    rw [hX]
    constructor
    · rintro ⟨p,hp,u,hu,rfl⟩
      have h1 := hP.symm
      rw [moveLayer_neg',moveLayer_neg'] at h1
      have h2 := place_across hp h1
      refine ⟨place (-s.rest) (-s.cut.2) p,h2,u,?_,by rw [place_pay]⟩
      rw [place_start,place_finish,sub_neg_eq_add,sub_neg_eq_add]
      exact hu
    · rintro ⟨p,hp,u,hu,rfl⟩
      have h2 := place_across hp hP
      rw [moveLayer_neg',moveLayer_neg'] at h2
      refine ⟨place s.rest s.cut.2 p,h2,u,?_,by rw [place_pay]⟩
      rw [place_start,place_finish,sub_add_cancel,sub_add_cancel]
      exact hu
  rw [e]
  exact h

/-- The best ordinary arrival at the site i of the layer a, with its offer. -/
def arrival (s : System) (a : Layer) (J : Bool) (i : ℤ) : WithBot ℝ :=
  Anchor.top (Windows.arrivals s a J i)

/-- The best ordinary continuation from the site i of the layer b. -/
def exit (s : System) (b : Layer) (i : ℤ) : WithBot ℝ :=
  Anchor.top (Windows.continuations s b i)

theorem arrival_best (paths : UprightPaths.{u}) (hs : Windows.Admissible s)
    (la : IsLayer none a) (ha : before (-s.cut.1) ≤ a) (hb : a ≤ before s.rest) (J : Bool)
    (i : ℤ) : Best (Windows.arrivals s a J i) (arrival s a J i) := by
  cases J with
  | true =>
    refine list_best paths hs (before_layer _ _) la ha le_rfl hb true
      (⟨fun k => (s.list.site k,i+s.cut.2),s.list.offer⟩ : Tickets s.list.size) fun x => ?_
    constructor
    · rintro ⟨p,c,hp,⟨k,hk,rfl⟩,rfl,rfl⟩
      exact ⟨p,hp,_,⟨k,Prod.ext hk rfl,rfl⟩,rfl⟩
    · rintro ⟨p,hp,u,⟨k,hk,rfl⟩,rfl⟩
      exact ⟨p,_,hp,⟨k,congrArg Prod.fst hk,rfl⟩,
        (add_right_cancel (congrArg Prod.snd hk)).symm,rfl⟩
  | false =>
    refine list_best paths hs (before_layer _ _) la ha le_rfl hb true
      (⟨fun _ => (s.list.j,i+s.cut.2),fun _ => 0⟩ : Tickets 1) fun x => ?_
    constructor
    · rintro ⟨p,c,hp,⟨hk,rfl⟩,rfl,rfl⟩
      exact ⟨p,hp,_,⟨0,Prod.ext hk.symm rfl,rfl⟩,rfl⟩
    · rintro ⟨p,hp,u,⟨k,hk,rfl⟩,rfl⟩
      exact ⟨p,_,hp,⟨(congrArg Prod.fst hk).symm,rfl⟩,
        (add_right_cancel (congrArg Prod.snd hk)).symm,rfl⟩

theorem exit_best (paths : UprightPaths.{u}) (hs : Windows.Admissible s)
    (lb : IsLayer none b) (ha : before (-s.cut.1) ≤ b) (hb : b ≤ before s.rest) (i : ℤ) :
    Best (Windows.continuations s b i) (exit s b i) := by
  refine list_best paths hs lb (before_layer _ _) hb ha le_rfl false
    (⟨fun _ => (i+s.cut.2,0),fun _ => 0⟩ : Tickets 1) fun x => ?_
  constructor
  · rintro ⟨p,hp,rfl,rfl⟩
    exact ⟨p,hp,0,⟨0,0,⟨0,rfl,rfl⟩,rfl,(add_zero 0).symm⟩,(zero_add _).symm⟩
  · rintro ⟨p,hp,u,⟨x,y,⟨k,hk,hx⟩,hy,hu⟩,rfl⟩
    refine ⟨p,hp,(add_right_cancel hk).symm,?_⟩
    have hx : (0:ℝ) = x := hx
    have hy : (0:ℝ) = y := WithBot.coe_injective hy
    rw [hu,← hx,← hy,add_zero,zero_add]

end TetrominoDeposition.Sh.Upright.MatchPort
