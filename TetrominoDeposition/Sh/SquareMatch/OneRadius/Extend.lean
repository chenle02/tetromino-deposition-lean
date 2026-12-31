/- Le Chen. Attaching the class prefix and free suffix to an ordinary middle. -/
module

public import TetrominoDeposition.Sh.SquareMatch.OneRadius.Rejoin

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

def inPrice (s : Board) (v : ℝ) (q : Bool → History) (c : Bool → ℝ) (J : Bool)
    (a : Layer) := head v (q J) a - c J - classCost s v J + level v q

def outPrice (v : ℝ) (q : Bool → History) (b : Layer) := tail v (q true) b - level v q

def Full (s : Board) (J : Bool) (p : History) (x : ℝ) :=
  ∃ l : ℝ, s.Runs J p l ∧ s.best J - (l + pay p) ≤ x

lemma Outside.attach (O : Outside S v r D₀ ξ ξ' w τ R K L δ η s q c)
    (J : Bool) (ha : IsLayer none a) (hb : IsLayer none b)
    (ha' : nearTime (8*r) a) (hb' : nearTime (8*r) b)
    (u : Leg s.axis a b ((q J).site a) ((q true).site b)) :
    ∃ p, Full s J p (inPrice s v q c J a + outPrice v q b + cost v u.path) ∧
      ∀ t ∈ Icc a b, p.site t = u.path.site t := by
  have h₁ := (O.wit.runs J).1
  have h₂ := (O.wit.runs true).1
  have h₃ := O.onBox J ha ha'
  have h₄ := O.onBox true hb hb'
  have hpre := section_of h₁.1 (on_first h₁.1) h₃ h₃.2.1
  have hext := section_of h₂.1 h₄ (on_last h₂.1) h₄.2.2
  let l : Leg s.axis (first s.base) a (q J).start ((q J).site a) :=
    ⟨_,⟨hpre.1.1,hpre.1.2.1.trans h₁.2.1,hpre.1.2.2⟩,
      hpre.2.1.trans (site_initial h₁.1),hpre.2.2⟩
  let d : Leg s.axis b (last s.base) ((q true).site b) (q true).finish :=
    ⟨_,⟨hext.1.1,hext.1.2.1,hext.1.2.2.trans h₂.2.2⟩,hext.2⟩
  let f := (l.thenPath u).thenPath d
  have hm : s.Runs J f.path (c J) := by
    refine ⟨f.ends.1,?_⟩
    rw [f.ends.2.1]
    exact (O.wit.runs J).2
  refine ⟨_,⟨_,hm,?_⟩,fun t ht => (Leg.left _ _ ht.2).trans (Leg.right _ _ ht.1)⟩
  rw [← excess O.orig.good f.ends.1 J (c J) v]
  unfold f inPrice outPrice
  rw [Leg.price,Leg.price]
  change head v (q J) a + _ + tail v (q true) b - _ - _ ≤ _
  exact le_of_eq (by ring)

lemma Full.weaken {x y : ℝ} (H : Full s J p x) (h : x ≤ y) : Full s J p y := by
  obtain ⟨l,hp,he⟩ := H
  exact ⟨l,hp,he.trans h⟩

lemma Full.nonneg (H : Full s J p x) (h : Around s.base s.axis) : 0 ≤ x := by
  obtain ⟨l,hp,he⟩ := H
  exact (sub_nonneg.mpr (Board.runs_best h hp)).trans he

lemma Full.tame (H : Full s J p x) (o : Original S r D₀ ξ ξ' w τ R s)
    (hr : 0 < r) (hB : x ≤ S.B r) (ht : Visit p none (8*r) (K*S.W r))
    (hl : LongPaths s.axis v r (S.W r) (S.B r) 8 K L δ η R)
    (hb : L*S.W r ≤ D*S.W r) :
    s.Tame J x (8*r) (D*S.W r) p := by
  obtain ⟨l,hp,he⟩ := H
  have hm := o.long hp hr (sub_le_comm.mpr (he.trans hB)) ht hl
  exact ⟨l,hp,sub_le_comm.mpr he,fun a ha h => le_trans (hm.1 _ ha h) hb⟩

end TetrominoDeposition.Sh.SquareMatch.Join
