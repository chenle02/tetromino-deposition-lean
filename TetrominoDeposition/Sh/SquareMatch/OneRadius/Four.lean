/- Le Chen. Four traces for every eligible run on the changed assignment. -/
module

public import TetrominoDeposition.Sh.SquareMatch.OneRadius.Stage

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

lemma traced (hz : Walk.Runs sk t.axis J z)
    (hv : z.value v ≤ classCost sk v J - ((∑ i, σ i) - 1)*S.B r) :
    ∃ a₀ a₁, Portions r (z.encounters Q) Finset.univ a₀ a₁ ∧
      ∀ i, ∃ j, Walk.Trace z S v r c.Dc a.e (a₀ i) (a₁ i) i (σ i)
        (joint S v r sk sl qk ql bk bl i j) := by
  have hr := P.size.r_pos
  obtain ⟨N,hN,hQ,hbox,hg⟩ := Match.marks_added P.regular P.outer.regular P.finite P.bounds
    (fun x j hn => P.outside x j fun h => hn ⟨by linarith [h.1],h.2⟩) P.adds
  have hK : c.K₁ ≤ D+2 := by linarith [P.box,c.box.2.1,c.sites,c.one₁]
  have hw := P.outer.small.wit
  have hw' : Witnesses sk r (S.W r) (S.B r) (D+2) a.τ qk bk :=
    {hw with range := fun i d hd ht =>
      (hw.range i d hd ht).trans (mul_le_mul_of_nonneg_right hK P.hW.le)}
  have hk : ∀ q ∈ N, |q.1| ≤ 2*r ∧ |(q.2.1 : ℝ)| + 2 ≤ (D+2)*S.W r :=
    fun x hx => ⟨(hbox x hx).1,by linarith [P.size.one,(hbox x hx).2]⟩
  have hi : ∀ u ∈ z.encounters Q, ∃ i, u ∈ strips r i := by
    rintro u ⟨_,e,he⟩
    exact P.strip _ he
  have hL := E.one_le (show 1 ≤ D+2 by linarith [P.hD']) (le_refl (1:ℝ))
  have hτ : a.τ ∈ Icc 0 1 :=
    ⟨a.posτ.le,P.outer.small.small.1.trans P.one⟩
  have hf := Walk.force hz P.outer.small.orig hw' P.outer.pass.box.conn
    P.outer.pass.box.paths P.passes.box.paths hL hr P.hB hτ hg P.off hN hQ hi hk
    (show 0 ≤ c.Dc+a.e by linarith [c.two,a.pose]) P.rate P.high_large.2
  have htr {i : Fin 4} {x y : ℝ} := Walk.trace (x := x) (y := y) (i := i)
    hz P.range.1 P.range.2.1 P.drawn P.launched hr
  have hlo : ∀ i, ∀ x ∈ z.encounters Q ∩ strips r i, ∀ y ∈ z.encounters Q ∩ strips r i,
      x ≤ y → (-(c.Dc+a.e)-σ i)*S.B r ≤ z.partialCost v (after y) - z.partialCost v (before x) := by
    intro i x hx y hy he
    rcases le_total (z.partialCost v (after y) - z.partialCost v (before x))
        ((high c D-σ i)*S.B r) with hl|hl
    · obtain ⟨j,hj⟩ := htr hx hy he hl
      exact le_trans (mul_le_mul_of_nonneg_right
        (by linarith [(abs_le.mp ((P.allowed i).1 j).2.2.2).1]) P.size.B_pos.le) hj.cost
    exact le_trans (mul_le_mul_of_nonneg_right
      (by linarith [P.high_large.1,c.two,a.pose]) P.size.B_pos.le) hl
  obtain ⟨a₀,a₁,hp,hc⟩ := hf hlo hv
  refine ⟨a₀,a₁,hp,fun i => ?_⟩
  have h := Finset.mem_univ i
  exact htr (hp.first i h) (hp.last i h) (hp.bounds i h _ (hp.last i h)).1 (hc i)

end Stage

end TetrominoDeposition.Sh.SquareMatch.Join
