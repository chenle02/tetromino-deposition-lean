/- Le Chen. The changed optimum and splitting an ordinary path at the cut. -/
module

public import TetrominoDeposition.Sh.SquareMatch.OneRadius.Recover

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

namespace Stage
variable (P : Stage a S v r D h R σ sk sl t X Q qk ql bk bl)
include P

lemma ends : first t.base = first sk.base ∧ last t.base = last sk.base := by
  unfold first last Vacancy.Trial.rest
  rw [P.same.1,P.same.2.1]
  exact ⟨rfl,rfl⟩

lemma offers (i : ℤ) (x : ℝ) : t.offered J i x ↔ sk.offered J i x := by
  unfold Board.offered Board.cut Vacancy.Trial.cls
  rw [P.same.2.1,P.same.2.2.1,P.same.2.2.2]

lemma span : 8*r ≤ t.cut.1 ∧ 8*r ≤ t.rest := by
  unfold Board.rest Board.cut Vacancy.Trial.rest
  rw [P.same.1,P.same.2.1]
  exact ⟨P.range.1,P.range.2.1⟩

lemma split_run {p : History} {l : ℝ} (hp : t.Runs J p l) :
    ∃ z, Walk.Runs sk t.axis J z ∧ z.score = l + pay p ∧
      (∀ u, p.On none u → time u < 0 → z.left.site u = p.site u) ∧
      (∀ u, p.On none u → 0 < time u → z.right.site u = p.site u) := by
  have h := hp.1.1
  have e := on_box (s := t) hp.1 P.span.1 P.span.2 (after_layer _ _) (at_zero P.size.r_pos)
  have h₁ := section_of h (on_first h) e e.2.1
  have h₂ := section_of h e (on_last h) e.2.2
  have ha := h₁.2.1.trans (site_initial h)
  refine ⟨⟨_,_,0,l⟩,⟨⟨h₁.1.1,h₁.1.2.1.trans (hp.1.2.1.trans P.ends.1),h₁.1.2.2⟩,
    ⟨h₂.1.1,h₂.1.2.1,h₂.1.2.2.trans (hp.1.2.2.trans P.ends.2)⟩,?_,?_⟩,?_,?_,?_⟩
  · change Vacancy.SquareWindows.Step (p.restrict p.first (after 0)).finish (p.restrict (after 0) p.last).start 0
    rw [show (p.restrict p.first (after 0)).finish =
      (p.restrict (after 0) p.last).start from h₁.2.2.trans h₂.2.1.symm]
    exact Vacancy.SquareWindows.idle _
  · exact (P.offers _ _).mp (ha.symm ▸ hp.2)
  · have he := pay_section (show p.Across t.axis none p.first p.last from ⟨h,rfl,rfl⟩) (after 0)
    change l + pay (p.restrict p.first (after 0)) + 0 + pay (p.restrict (after 0) p.last) = _
    rw [add_zero,add_assoc,he]
  · exact fun u hu ht => site_piece h.2.2.2.1 ⟨hu.2.1,(earlier (a := u) (b := after 0) ht).le⟩
  exact fun u hu ht => site_piece h.2.2.2.1 ⟨(earlier (a := after 0) (b := u) ht).le,hu.2.2⟩

lemma best_upper (J : Bool) :
    t.best J ≤ sk.best J + (∑ i, σ i)*S.B r + a.ζ*S.B r := by
  obtain ⟨p,hp,i,hi,he⟩ := (Vacancy.SquareWindows.best_spec P.around.1 J).1
  have hu : t.Runs J (localPath t.base p) ((t.base.cls J).offer i) := by
    refine ⟨P.around.inward le_rfl ?_,i,congrArg (· - t.base.o.2) hi,rfl⟩
    rw [place_first P.around.1,place_last]
    exact hp
  obtain ⟨z,hz,hv,_⟩ := P.split_run hu
  rw [localPath,carry_pay,← he] at hv
  have h := P.price_floor hz
  rw [hz.excess P.outer.small.orig.good,hv] at h
  change t.base.best J ≤ _
  linarith

end Stage

end TetrominoDeposition.Sh.SquareMatch.Join
