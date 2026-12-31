/- Le Chen. One visit to each face at the prescribed site, on either set of clocks. -/
module

public import TetrominoDeposition.Sh.SquareMatch.OneRadius.Carry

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

variable {P : Stage a S v r D h R σ sk sl t X Q qk ql bk bl} {η : ℝ} {i : ℤ}

namespace Point
variable (U : Point P η i)
include U

lemma through (J : Bool) {Y : AxisZ} (hy : Y = sl.axis ∨ Y = t.axis) :
    ∃ p : Leg Y (west r) (east r) ((ql J).site (west r)) ((ql true).site (east r)),
      inPrice sl v ql bl J (west r) + outPrice v ql (east r) + cost v p.path ≤
        (6*η+2*a.τ)*S.B r ∧ p.path.site (lo r h) = i ∧ p.path.site (hi r h) = i := by
  obtain ⟨l,hl⟩ := U.west_leg J
  obtain ⟨u,hu⟩ := U.east_leg
  have hl' : Endpoints Y none (west r) (lo r h) ((ql J).site (west r)) i l.path := by
    rcases hy with rfl|rfl
    · exact l.ends
    exact U.carry_left J l hl
  have hu' : Endpoints Y none (hi r h) (east r) i ((ql true).site (east r)) u.path := by
    rcases hy with rfl|rfl
    · exact u.ends
    exact U.carry_right u hu
  have hd : ∃ d : Leg Y (lo r h) (hi r h) i i, cost v d.path ≤ η*S.B r := by
    rcases hy with rfl|rfl
    · obtain ⟨p,hp,hc,_⟩ := U.test.returns _ U.near (lo r h) (hi r h)
        (before_layer _ _) (after_layer _ _) rfl rfl
      exact ⟨⟨_,hp⟩,(abs_le.mp hc).2⟩
    obtain ⟨p,hp,hc,_⟩ := U.changed.returns _ U.near (lo r h) (hi r h)
      (before_layer _ _) (after_layer _ _) rfl rfl
    exact ⟨⟨_,P.carry_return hp⟩,(abs_le.mp hc).2⟩
  obtain ⟨d,hd⟩ := hd
  let l' : Leg Y (west r) (lo r h) ((ql J).site (west r)) i := ⟨_,hl'⟩
  let u' : Leg Y (hi r h) (east r) i ((ql true).site (east r)) := ⟨_,hu'⟩
  have he := P.layer_order.2.1.trans P.layer_order.2.2.1
  refine ⟨(l'.thenPath d).thenPath u',?_,
    (Leg.left _ _ he).trans ((Leg.right _ _ le_rfl).trans d.start),
    (Leg.right _ _ le_rfl).trans u'.start⟩
  have hc := (U.old.cost_bounds J).2
  rw [full_cost (U.old.wit.runs J).1.1 v (after 0)] at hc
  have ht := U.old.at_cut (by linarith [U.room]) true J
  rw [Leg.price,Leg.price]
  dsimp only [l',u',inPrice,outPrice]
  linarith only [hc,ht,hl,hu,hd]

end Point

def Priced (s : Board) (J : Bool) (p : History) (m : ℝ) :=
  ∃ l, s.Runs J p l ∧ m ≤ l + pay p

namespace Point
variable (U : Point P η i)
include U

lemma original (J : Bool) :
    ∃ p, Priced sl J p (sl.best J - (6*η+2*a.τ)*S.B r) ∧
      p.site (lo r h) = i ∧ p.site (hi r h) = i := by
  obtain ⟨p,hp,hl,hu⟩ := U.through J (.inl rfl)
  obtain ⟨q,⟨x,hx,hq⟩,he⟩ := U.old.attach J (before_layer _ _) (before_layer _ _)
    P.layers.1 P.layers.2.2.2 p
  obtain ⟨h₁,h₂,h₃,h₄⟩ := P.layer_order
  have h := h₂.trans h₃
  exact ⟨q,⟨_,hx,sub_le_comm.mp (hq.trans hp)⟩,
    (he _ ⟨h₁,h.trans h₄⟩).trans hl,(he _ ⟨h₁.trans h,h₄⟩).trans hu⟩

end Point

end TetrominoDeposition.Sh.SquareMatch.Join
