/- Le Chen. Additive square costs and the price of moving both endpoints. -/
module

public import TetrominoDeposition.Sh.SquareMatch.OneRadius.Witness
public import TetrominoDeposition.Shells.Variables.PathCost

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
open Shells.Variables (on_first on_last cut_cut join_endpoints)
open Refill (cost)

def classCost (s : Board) (v : ℝ) (J : Bool) := v * s.hor - s.best J

def head (v : ℝ) (p : History) (a : Layer) := cost v (p.restrict p.first a)
def tail (v : ℝ) (p : History) (a : Layer) := cost v (p.restrict a p.last)

lemma full_cost (hp : p.Valid X none) (v : ℝ) (a : Layer) :
    cost v p = head v p a + tail v p a :=
  (cost_section (show p.Across X none p.first p.last from ⟨hp,rfl,rfl⟩) a v).symm

lemma between_cost (hp : p.Valid X none) (ha : p.On none a) (_hb : p.On none b)
    {d : Layer} (hd : p.On none d) (hab : a ≤ b) (hbd : b ≤ d) (v : ℝ) :
    cost v (p.restrict a d) = cost v (p.restrict a b) + cost v (p.restrict b d) := by
  have h := cost_section (section_of hp ha hd (hab.trans hbd)).1 b v
  rw [cut_cut (cutting X) hp ha hd le_rfl hab hbd,
    cut_cut (cutting X) hp ha hd hab hbd le_rfl] at h
  exact h.symm

lemma head_split (hp : p.Valid X none) (ha : p.On none a) (hb : p.On none b)
    (hab : a ≤ b) (v : ℝ) :
    head v p b = head v p a + cost v (p.restrict a b) :=
  between_cost hp (on_first hp) ha hb ha.2.1 hab v

lemma tail_split (hp : p.Valid X none) (ha : p.On none a) (hb : p.On none b)
    (hab : a ≤ b) (v : ℝ) :
    tail v p a = cost v (p.restrict a b) + tail v p b :=
  between_cost hp ha hb (on_last hp) hab hb.2.2 v

lemma excess (H : Around s.base s.axis)
    (hp : p.Across X none (first s.base) (last s.base)) (J : Bool) (x v : ℝ) :
    cost v p - x - classCost s v J = s.best J - (x + pay p) := by
  have hd : p.duration = s.hor := by
    rw [History.duration,hp.2.1,hp.2.2]
    change (s.base.rest : ℝ) - -s.base.o.1 = (s.base.T : ℝ)
    rw [rest_age H.1]
    ring
  rw [Refill.cost,hd,classCost]
  ring

lemma connect_near {a' b' : Layer} {i j i' j' : ℤ}
    (hc : Connections X v r W B 8 K (1/16) L δ η)
    (hs : Variables.Separated none r W 8 K (1/16) a b i j)
    (hs' : Variables.Separated none r W 8 K (1/16) a' b' i' j')
    (ha : |time a - time a'| ≤ δ*r) (hb : |time b - time b'| ≤ δ*r)
    (h₁ : |(i : ℝ)-i'| ≤ δ*W) (h₂ : |(j : ℝ)-j'| ≤ δ*W)
    (hp : Endpoints X none a b i j p) :
    ∃ q, Endpoints X none a' b' i' j' q ∧ cost v q ≤ cost v p + η*B := by
  obtain ⟨⟨u,hu,_⟩,hh⟩ := hc _ _ _ _ hs
  obtain ⟨y,hy,_⟩ := (hc _ _ _ _ hs').1
  have he := (abs_le.mp (hh _ _ _ _ hs' ha hb h₁ h₂ _ _ hu hy)).1
  have hm : u ≤ cost v p := hu.2 ⟨p,hp,rfl⟩
  obtain ⟨q,hq,eq⟩ := hy.1
  exact ⟨q,hq,by linarith⟩

namespace Outside

variable (O : Outside S v r D₀ ξ ξ' w τ R K L δ η s q c)
include O

lemma onBox (i : Bool) (ha : IsLayer none a) (ht : nearTime (8*r) a) :
    (q i).On none a := on_box (s := s) (O.wit.runs i).1 O.orig.room.1 O.orig.room.2.1 ha ht

lemma site (i : Bool) (ha : IsLayer none a) (ht : nearTime (8*r) a) :
    nearSite (K*S.W r) ((q i).site a) := O.wit.range i a (O.onBox i ha ht) ht

lemma controlled (i : Bool) :
    Controlled (q i) v (8*r) (L*S.W r) (L*S.B r) (δ*r) (η*S.W r) := by
  have ht := at_zero O.pos.1
  have hq := O.onBox i (after_layer _ _) ht
  apply O.orig.long (O.wit.runs i) O.pos.1 _ ⟨_,hq,ht,O.wit.range i _ hq ht⟩ O.long
  have hτ : τ*S.B r ≤ 1*S.B r :=
    mul_le_mul_of_nonneg_right (O.small.1.trans O.small.2) O.pos.2.2.1
  linarith [O.wit.slack i]

lemma cost_bounds (i : Bool) :
    cost v (q i) - c i - classCost s v i ∈ Icc 0 (τ*S.B r) := by
  rw [excess O.orig.good (O.wit.runs i).1]
  exact ⟨sub_nonneg.mpr (Board.runs_best O.orig.good (O.wit.runs i)),
    sub_le_comm.mp (O.wit.slack i)⟩

lemma tame (J : Bool) : s.Tame J (ξ*S.B r) (8*r) (D₀*S.W r) (q J) := by
  have hτ := mul_le_mul_of_nonneg_right O.small.1 O.pos.2.2.1
  exact ⟨_,O.wit.runs J,by linarith [O.wit.slack J],fun a ha ht =>
    (O.wit.range J a ha ht).trans (mul_le_mul_of_nonneg_right O.radii.1 O.pos.2.1)⟩

end Outside

end TetrominoDeposition.Sh.SquareMatch.Join
