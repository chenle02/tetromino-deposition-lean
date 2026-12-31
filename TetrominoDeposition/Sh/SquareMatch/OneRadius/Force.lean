/- Le Chen. First and last changes along a walk and the four costs forced by the saving. -/
module

public import TetrominoDeposition.Sh.SquareMatch.OneRadius.Exterior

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

open Shells.CuttingPlanarity
open Shells.Variables (time_mono nearTime nearSite Visit earlier before_layer after_layer)
open scoped NNReal

variable {S : Scales} {v r D₀ ξ ξ' w τ R K L δ η W B h D : ℝ}
  {s : Board} {q : Bool → History} {c : Bool → ℝ} {p u : History}
  {X : AxisZ} {a b : Layer} {J i : Bool} {x y : ℝ}
open Shells.Variables (on_first on_last cut_cut join_endpoints)
open Refill (cost)
open Vacancy.SquareWindows (Step)
open Shells.Variables (before_after)
variable {Y : AxisZ} {t : Board} {z : Walk} {e : ℝ}

variable {N Q : Set (ℝ × Tag)} {K' A : ℝ}

namespace Walk

variable {H C d : ℝ} {σ a₀ a₁ : Fin 4 → ℝ}
  {l : ∀ i : Fin 4, Fin (stripLines i) → Datum}

theorem force (hz : Runs s Y J z) (o : Original S r D₀ ξ ξ' w τ R s)
    (hw : Witnesses s r (S.W r) (S.B r) K τ q c)
    (hl : Connections s.axis v r (S.W r) (S.B r) 8 K (1/16) L δ η)
    (hs : BoundedPaths s.axis v r (S.W r) (S.B r) 8 K 1 L δ η)
    (hx : BoundedPaths X v r (S.W r) (S.B r) 8 K 1 L δ η)
    (hL : 1 ≤ L) (hr : 0 < r) (hB : 1 ≤ S.B r) (hτ : τ ∈ Icc 0 1)
    (hg : Off Y s.axis N) (hu : Off Y X Q) (hf : N.Finite) (hQ : Q ⊆ N)
    (hin : ∀ t ∈ z.encounters Q, ∃ i, t ∈ strips r i)
    (hk : ∀ q ∈ N, |q.1| ≤ 2*r ∧ |(q.2.1 : ℝ)| + 2 ≤ K*S.W r)
    (hd : 0 ≤ d) (hσ : ∀ i, 10*H ≤ σ i) (hH : 1+7*(4*L)+4*d < H)
    (hlo : ∀ i, ∀ x ∈ z.encounters Q ∩ strips r i, ∀ y ∈ z.encounters Q ∩ strips r i, x ≤ y →
      (-d-σ i)*S.B r ≤ z.partialCost v (after y) - z.partialCost v (before x))
    (hval : z.value v ≤ classCost s v J - ((∑ i, σ i) - 1)*S.B r) :
    ∃ a₀ a₁, Portions r (z.encounters Q) Finset.univ a₀ a₁ ∧
      ∀ i, portionCost (z.partialCost v) a₀ a₁ i ≤ (H-σ i)*S.B r := by
  have hp := zero_lt_one.trans_le hB
  have hn : (z.encounters N).Nonempty := by
    by_contra! h
    have hr' := hz.restore hg (fun t _ _ ht => by rw [h] at ht; exact ht)
    have h' := full_low o hr' v
    have hsum : 1+τ < ∑ i, σ i := by
      rw [Fin.sum_univ_four]
      linarith [hσ 0,hσ 1,hσ 2,hσ 3,hτ.2]
    linarith [mul_lt_mul_of_pos_right hsum hp]
  obtain ⟨x,hx',mi⟩ := (z.finite hf).exists_minimalFor id _ hn
  obtain ⟨y,hy',ma⟩ := (z.finite hf).exists_maximalFor id _ hn
  have hlo' (t : ℝ) (ht : t ∈ z.encounters N) : x ≤ t :=
    (le_total x t).elim id (fun h => mi ht h)
  have hhi' (t : ℝ) (ht : t ∈ z.encounters N) : t ≤ y :=
    (le_total t y).elim id (fun h => ma ht h)
  have hb := o.room.1
  have he := o.room.2.1
  have ha : Mark (z.encounters N) (before x) := ⟨before_layer _ _,hx'⟩
  have hb' : Mark (z.encounters N) (after y) := ⟨after_layer _ _,hy'⟩
  have hv {a : Layer} (h : Mark (z.encounters N) a) := at_mark hz hr hb he hk h
  obtain ⟨h₁,h₂⟩ := exterior hz o hw hl hs hL hr hp hτ hg (hv ha).1 (hv hb').1
    (hv ha).2 (hv hb').2 (fun t _ h ht => (no_back h).not_ge (hlo' t ht))
    (fun t h _ ht => (no_back h).not_ge (hhi' t ht))
  have hm := z.mono hQ
  refine exhaust (m := classCost s v J - tail v (q true) (before (3*r))) hr
    (show 0 ≤ 4*L by linarith) hd hp ?_ hm ((z.finite hf).subset hm) hin ha hb'
    (Prod.Lex.toLex_mono ⟨hhi' x hx',show (0 : Fin 3) ≤ 2 by decide⟩)
    (fun t ht => Prod.Lex.toLex_mono ⟨hlo' t (hm ht),le_rfl⟩)
    (fun t ht => Prod.Lex.toLex_mono ⟨hhi' t (hm ht),le_rfl⟩)
    hlo h₁ (by linarith) hσ hH
  intro a b ha hb' hab hc
  have low := low_gap hz hb he hu hx hr hB hL (hv ha).1 (hv hb').1 hab hc
  linarith [mul_pos (zero_lt_one.trans_le hL) hp]

end Walk

end TetrominoDeposition.Sh.SquareMatch.Join
