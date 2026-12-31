/- Le Chen. A common choice of both witnesses before the changes. -/
module

public import TetrominoDeposition.Sh.SquareMatch.OneRadius.Transfer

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

open Shells.CuttingPlanarity
open Shells.Variables (time_mono nearTime nearSite Visit earlier before_layer after_layer)
open scoped NNReal

variable {S : Scales} {v r D₀ ξ ξ' w τ R K L δ η W B h D : ℝ}
  {s : Board} {q : Bool → History} {c : Bool → ℝ} {p u : History}
  {X : AxisZ} {a b : Layer} {J i : Bool} {x y : ℝ}

structure Original (S : Scales) (r D₀ ξ ξ' w τ R : ℝ) (s : Board) : Prop where
  good : Around s.base s.axis
  readyAll : ∃ l, Ready S r l τ R s.base
  meets : s.Many r (S.W r) (S.B r) D₀ ξ ξ' w

lemma Original.ready (o : Original S r D₀ ξ ξ' w τ R s) :
    Ready S r (Classical.choose o.readyAll) τ R s.base := Classical.choose_spec o.readyAll

lemma Original.room (o : Original S r D₀ ξ ξ' w τ R s) :
    8*r ≤ s.cut.1 ∧ 8*r ≤ s.rest ∧ s.hor ≤ R := o.ready.room

lemma on_box (hp : p.Across X none (first s.base) (last s.base))
    (ha : 8*r ≤ s.cut.1) (hb : 8*r ≤ s.rest)
    (hl : IsLayer none a) (ht : nearTime (8*r) a) : p.On none a := by
  obtain ⟨l,u⟩ := abs_le.mp ht
  rw [History.On,hp.2.1,hp.2.2]
  exact ⟨hl,Prod.Lex.toLex_mono ⟨(neg_le_neg ha).trans l,bot_le⟩,
    Prod.Lex.toLex_mono ⟨u.trans hb,le_top⟩⟩

lemma Original.long (o : Original S r D₀ ξ ξ' w τ R s)
    (hp : s.Runs J p x) (hr : 0 < r) (he : s.best J - S.B r ≤ x + pay p)
    (hc : Visit p none (8*r) (K*S.W r))
    (hh : LongPaths s.axis v r (S.W r) (S.B r) 8 K L δ η R) :
    Controlled p v (8*r) (L*S.W r) (L*S.B r) (δ*r) (η*S.W r) := by
  obtain ⟨r₁,r₂,r₃⟩ := o.room
  have hd : p.duration = s.hor := by
    rw [History.duration,hp.1.2.1,hp.1.2.2]
    change (s.base.rest : ℝ) - -s.base.o.1 = (s.base.T : ℝ)
    rw [rest_age o.good.1]
    ring
  have h₀ : p.duration = s.rest + s.cut.1 := by
    rw [History.duration,hp.1.2.1,hp.1.2.2]
    exact sub_neg_eq_add _ _
  have hnear : nearSite R p.start := by
    obtain ⟨k,hk,_⟩ := hp.2
    rw [hk]
    exact near_start _ (o.ready.sites J k)
  exact hh p (by linarith) (hd.le.trans r₃)
    (by rw [hp.1.2.1]; exact neg_nonpos.mpr o.good.1.2.2.1.le)
    (by rw [hp.1.2.2]; exact s.base.rest.coe_nonneg)
    (Board.nearFree o.good hp he _) hnear hc

structure Witnesses (s : Board) (r W B K τ : ℝ) (q : Bool → History) (c : Bool → ℝ) :
    Prop where
  runs : ∀ J, s.Runs J (q J) (c J)
  slack : ∀ J, s.best J - τ*B ≤ c J + pay (q J)
  cut : ∀ J, |((q J).site (after 0) : ℝ)| ≤ 1
  apart : ∀ i J, i ≠ J → ∀ d, time d ≤ 0 → ¬ (q J).MeetsAt (q i) none d
  range : ∀ J d, (q J).On none d → |time d| ≤ 8*r → |((q J).site d : ℝ)| ≤ K*W
  left : (q true).site (after 0) = 0 ∧ (q false).site (after 0) = 1

structure Outside (S : Scales) (v r D₀ ξ ξ' w τ R K L δ η : ℝ) (s : Board)
    (q : Bool → History) (c : Bool → ℝ) : Prop where
  orig : Original S r D₀ ξ ξ' w τ R s
  wit : Witnesses s r (S.W r) (S.B r) K τ q c
  conn : Connections s.axis v r (S.W r) (S.B r) 8 K (1/16) L δ η
  long : LongPaths s.axis v r (S.W r) (S.B r) 8 K L δ η R
  pos : 0 < r ∧ 0 ≤ S.W r ∧ 0 ≤ S.B r ∧ 0 ≤ δ ∧ δ ≤ 1/4
  small : τ ≤ ξ ∧ ξ ≤ 1
  radii : K ≤ D₀ ∧ L ≤ D₀

lemma has_witnesses (o : Original S r D₀ ξ ξ' w τ R s) (hr : 0 < r) (hW : 1 ≤ S.W r)
    (hB : 0 ≤ S.B r) (hτ : τ ≤ 1) (hK : L ≤ K)
    (hl : LongPaths s.axis v r (S.W r) (S.B r) 8 1 L δ η R) :
    ∃ q c, Witnesses s r (S.W r) (S.B r) K τ q c := by
  obtain ⟨p,u,hp,hu,ha⟩ := o.ready.witnesses.2
  obtain ⟨x,h₁,v₁,z₁⟩ := read_through (b := s) (J := true) o.good hp
  obtain ⟨y,h₂,v₂,z₂⟩ := read_through (b := s) (J := false) o.good hu
  let q := fun j : Bool => cond j (localPath s.base p) (localPath s.base u)
  let c := fun j : Bool => cond j x y
  have runs (j : Bool) : s.Runs j (q j) (c j) := by cases j; exact h₂; exact h₁
  have sl (j : Bool) : s.best j - τ*S.B r ≤ c j + pay (q j) := by cases j; exact v₂; exact v₁
  have he : (q true).site (after 0) = 0 ∧ (q false).site (after 0) = 1 := by
    rw [Board.cut,sub_self] at z₁
    rw [Board.cut,add_sub_cancel_left] at z₂
    exact ⟨z₁,z₂⟩
  have cut (j : Bool) : |((q j).site (after 0) : ℝ)| ≤ 1 := by cases j <;> simp [he.1,he.2]
  refine ⟨q,c,runs,sl,cut,?_,?_,he⟩
  · intro i j hij a h₀
    cases i <;> cases j
    · exact (hij rfl).elim
    · exact local_apart o.good.1 hp.1 hu.1 ha h₀
    · rintro ⟨h₁,h₂,e⟩
      exact local_apart o.good.1 hp.1 hu.1 ha h₀ ⟨h₂,h₁,e.symm⟩
    · exact (hij rfl).elim
  intro j d hd ht
  have h₀ := on_box (s := s) (runs j).1 o.room.1 o.room.2.1 (after_layer _ _) (at_zero hr)
  have hn : Visit (q j) none (8*r) (1*S.W r) :=
    ⟨_,h₀,at_zero hr,(cut j).trans (by simpa using hW)⟩
  have hv := o.long (runs j) hr (by linarith [sl j,mul_le_mul_of_nonneg_right hτ hB]) hn hl
  exact le_trans (hv.1 d hd ht) (mul_le_mul_of_nonneg_right hK (zero_le_one.trans hW))

end TetrominoDeposition.Sh.SquareMatch.Join
