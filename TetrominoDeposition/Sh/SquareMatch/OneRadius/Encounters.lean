/- Le Chen. Counting only the marks seen at the actual departure site. -/
module

public import TetrominoDeposition.Sh.SquareMatch.OneRadius.Walk
public import TetrominoDeposition.Exchange.MatchBox
public import TetrominoDeposition.Exchange.MatchPortions
public import TetrominoDeposition.Exchange.MatchTrade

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
open Vacancy.SquareWindows (Step)
open Shells.Variables (before_after)
variable {Y : AxisZ} {t : Board} {z : Walk} {e : ℝ}

variable {N Q : Set (ℝ × Tag)} {K' A : ℝ}

namespace Walk

def position (z : Walk) (a : Layer) :=
  if time a ≤ 0 then z.left.site a else z.right.site a

def partialCost (z : Walk) (v : ℝ) (a : Layer) :=
  if time a ≤ 0 then head v z.left a - z.offer
  else cost v z.left - z.offer - z.bonus + head v z.right a

def encounters (z : Walk) (N : Set (ℝ × Tag)) : Set ℝ :=
  {t | t ≠ 0 ∧ ∃ e, (t,(z.position (before t),e)) ∈ N}

lemma finite (z : Walk) (hN : N.Finite) : (z.encounters N).Finite :=
  (hN.image Prod.fst).subset fun _ ⟨_,_,he⟩ => ⟨_,he,rfl⟩

lemma mono (z : Walk) (h : Q ⊆ N) : z.encounters Q ⊆ z.encounters N :=
  fun _ ⟨ht,e,he⟩ => ⟨ht,e,h he⟩

lemma quiet_axis (X : AxisZ) (i : Tag) : ¬ Launch X 0 i :=
  fun h => (lt_irrefl (0 : Time)) (by simpa using h.1)

def Off (Y X : AxisZ) (N : Set (ℝ × Tag)) :=
  ∀ t i, (t,i) ∉ N → (Launch Y t i ↔ Launch X t i)

lemma left_same (h : Off Y X N) (hn : Clear (z.encounters N) a b) (hb : time b ≤ 0) :
    Match.SeesSame Y X z.left a b := by
  intro t ht hu e
  by_cases he : t = 0
  · subst t
    exact iff_of_false (quiet_axis Y _) (quiet_axis X _)
  have he' : t ≤ 0 := (time_mono hu).trans hb
  exact h t _ fun hq => hn _ ht hu ⟨he,e,by
    rw [position,ite_eq_left (show time (before t) ≤ 0 from he')]; exact hq⟩

lemma right_same (h : Off Y X N) (hn : Clear (z.encounters N) a b) (ha : 0 ≤ time a) :
    Match.SeesSame Y X z.right a b := by
  intro t ht hu e
  by_cases he : t = 0
  · subst t
    exact iff_of_false (quiet_axis Y _) (quiet_axis X _)
  have he' : 0 < t := lt_of_le_of_ne (ha.trans (time_mono ht)) (Ne.symm he)
  exact h t _ fun hq => hn _ ht hu ⟨he,e,by
    rw [position,ite_eq_right (not_le.mpr (show 0 < time (before t) from he'))]; exact hq⟩

lemma Runs.left_on (hz : Runs s Y J z) (ha : 8*r ≤ s.cut.1)
    (hl : IsLayer none a) (ht : nearTime (8*r) a) (hn : time a ≤ 0) : z.left.On none a :=
  ⟨hl,hz.left.2.1.le.trans (Prod.Lex.toLex_mono ⟨(neg_le_neg ha).trans (abs_le.mp ht).1,bot_le⟩),
    le_trans (show a ≤ after 0 from Prod.Lex.toLex_mono ⟨hn,le_top⟩) hz.left.2.2.symm.le⟩

lemma Runs.right_on (hz : Runs s Y J z) (hb : 8*r ≤ s.rest)
    (hl : IsLayer none a) (ht : nearTime (8*r) a) (hn : 0 < time a) : z.right.On none a :=
  ⟨hl,hz.right.2.1.le.trans (earlier (a := after 0) (b := a) hn).le,
    le_trans (Prod.Lex.toLex_mono ⟨(abs_le.mp ht).2.trans hb,le_top⟩) hz.right.2.2.symm.le⟩

structure Local (z : Walk) (r K : ℝ) (a : Layer) : Prop where
  layer : IsLayer none a
  near : nearTime (8*r) a
  nz : time a ≠ 0
  bound : nearSite K (z.position a)

lemma at_mark (hz : Runs s Y J z)
    (hr : 0 < r) (ha : 8*r ≤ s.cut.1) (hb : 8*r ≤ s.rest)
    (hk : ∀ q ∈ N, |q.1| ≤ 2*r ∧ |(q.2.1 : ℝ)| + 2 ≤ K)
    (hm : Mark (z.encounters N) a) :
    Local z r K a ∧ |time a| ≤ 2*r := by
  obtain ⟨hl,hn,e,he⟩ := hm
  obtain ⟨ht,hs⟩ := hk _ he
  have ht' : |time a| ≤ 2*r := ht
  have h8 : |time a| ≤ 8*r := by linarith
  refine ⟨⟨hl,h8,hn,?_⟩,ht'⟩
  change |(z.position (before (time a)) : ℝ)| + 2 ≤ K at hs
  have hx : |(z.position a : ℝ) - z.position (before (time a))| ≤ 2 := by
    rcases hl with h|h|h
    · have eq := congrArg z.position h
      rw [eq,sub_self,abs_zero]; norm_num
    · let t := time a
      have ht : time (before t) = time a := rfl
      rw [position,position,show time (before (time a)) = time a from ht]
      split_ifs with hi
      · rw [h]
        exact Match.jump_near (cutting Y) hz.left.1
          (hz.left_on ha (before_layer _ _) h8 hi) (hz.left_on ha (after_layer _ _) h8 hi)
      rw [h]
      exact Match.jump_near (cutting Y) hz.right.1
        (hz.right_on hb (before_layer _ _) h8 (lt_of_not_ge hi))
        (hz.right_on hb (after_layer _ _) h8 (lt_of_not_ge hi))
    exact (h.1 rfl).elim
  unfold nearSite
  linarith [abs_sub_abs_le_abs_sub (z.position a : ℝ) (z.position (before (time a)))]

end Walk

end TetrominoDeposition.Sh.SquareMatch.Join
