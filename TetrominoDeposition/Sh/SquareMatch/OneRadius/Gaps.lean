/- Le Chen. Costs between marked layers, including pieces on opposite sides of the
option. -/
module

public import TetrominoDeposition.Sh.SquareMatch.OneRadius.Encounters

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

lemma Local.neg (ha : Local z r K a) (hn : time a ≤ 0) : nearSite K (z.left.site a) :=
  by simpa [position,hn] using ha.bound

lemma Local.pos (ha : Local z r K a) (hn : 0 < time a) : nearSite K (z.right.site a) :=
  by simpa [position,hn.not_ge] using ha.bound

lemma cost_left (hz : Runs s Y J z) (ha : z.left.On none a) (hb : z.left.On none b)
    (hab : a ≤ b) (v : ℝ) :
    z.partialCost v b - z.partialCost v a = cost v (z.left.restrict a b) := by
  have ht : time b ≤ 0 := time_mono (hb.2.2.trans hz.left.2.2.le)
  simp only [partialCost,ite_eq_left ht,ite_eq_left ((time_mono hab).trans ht),
    head_split hz.left.1 ha hb hab]
  ring

lemma cost_right (hz : Runs s Y J z) (ha : z.right.On none a) (hb : z.right.On none b)
    (hab : a ≤ b) (ht : 0 < time a) (v : ℝ) :
    z.partialCost v b - z.partialCost v a = cost v (z.right.restrict a b) := by
  simp only [partialCost,ite_eq_right ht.not_ge,ite_eq_right (ht.trans_le (time_mono hab)).not_ge,
    head_split hz.right.1 ha hb hab]
  ring

lemma cost_cross (hz : Runs s Y J z) (hn : time a ≤ 0) (ht : 0 < time b) (v : ℝ) :
    z.partialCost v b - z.partialCost v a =
      tail v z.left a - z.bonus + head v z.right b := by
  rw [partialCost,partialCost,ite_eq_left hn,ite_eq_right ht.not_ge,full_cost hz.left.1 v a]
  ring

lemma flip (ht : 0 < time a) : after 0 ≤ a :=
  (earlier (a := after 0) (b := a) ht).le

lemma low_gap (hz : Runs s Y J z) (ha : 8*r ≤ s.cut.1) (hb : 8*r ≤ s.rest)
    (hg : Off Y X N) (hl : BoundedPaths X v r W B 8 K A L δ η)
    (hr : 0 < r) (hB : 1 ≤ B) (hL : 1 ≤ L)
    (ha' : Local z r (K*W) a) (hb' : Local z r (K*W) b) (hab : a ≤ b)
    (hc : Clear (z.encounters N) a b) :
    -(3*L)*B ≤ z.partialCost v b - z.partialCost v a := by
  have hB' : B ≤ L*B := le_mul_of_one_le_left (by linarith) hL
  rcases le_or_gt (time b) 0 with hn|ht
  · have hl₁ := hz.left_on ha ha'.layer ha'.near ((time_mono hab).trans hn)
    have hl₂ := hz.left_on ha hb'.layer hb'.near hn
    have h := Match.portion (cutting Y) hz.left.1 hl₁ hl₂ hab (left_same hg hc hn)
    have hv := (hl _ h.1.1 ha'.near hb'.near (.inl (by
      rw [h.2.1]; exact ha'.neg ((time_mono hab).trans hn)))).1
    rw [cost_left hz hl₁ hl₂ hab]
    linarith
  have hr₂ := hz.right_on hb hb'.layer hb'.near ht
  rcases le_or_gt (time a) 0 with hn|ht'
  · have hl₁ := hz.left_on ha ha'.layer ha'.near hn
    have e₀ : z.left.last ≤ b := hz.left.2.2.le.trans (flip ht)
    have e₁ : a ≤ z.right.first := (hl₁.2.2.trans hz.left.2.2.le).trans hz.right.2.1.symm.le
    have h₀ : time z.left.last = 0 := congrArg time hz.left.2.2
    have h₁ : time z.right.first = 0 := congrArg time hz.right.2.1
    have c₀ := Match.portion (cutting Y) hz.left.1 hl₁ (on_last hz.left.1) hl₁.2.2
      (left_same hg (fun t i j => hc t i (j.trans e₀)) h₀.le)
    have c₁ := Match.portion (cutting Y) hz.right.1 (on_first hz.right.1) hr₂ hr₂.2.1
      (right_same hg (fun t i j => hc t (e₁.trans i) j) h₁.ge)
    have h₂ := (hl _ c₀.1.1 ha'.near (show nearTime _ z.left.last by
      rw [hz.left.2.2]; exact at_zero hr) (.inl (ha'.neg hn))).1
    have h₃ := (hl _ c₁.1.1 (show nearTime _ z.right.first by rw [hz.right.2.1]; exact at_zero hr)
      hb'.near (.inr (by rw [c₁.2.2]; exact hb'.pos ht))).1
    rw [cost_cross hz hn ht]
    unfold tail head
    linarith [hz.bonus]
  have hr₁ := hz.right_on hb ha'.layer ha'.near ht'
  have h := Match.portion (cutting Y) hz.right.1 hr₁ hr₂ hab (right_same hg hc ht'.le)
  have hv := (hl _ h.1.1 ha'.near hb'.near (.inl (ha'.pos ht'))).1
  rw [cost_right hz hr₁ hr₂ hab ht']
  linarith

end Walk

end TetrominoDeposition.Sh.SquareMatch.Join
