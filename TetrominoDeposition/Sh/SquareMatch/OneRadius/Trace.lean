/- Le Chen. Endpoint and price information for an encounter in one strip. -/
module

public import TetrominoDeposition.Sh.SquareMatch.OneRadius.Force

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

structure Trace (z : Walk) (S : Scales) (v r D e x y : ℝ) (i : Fin 4)
    (σ : ℝ) (l : Datum) : Prop where
  start : x ≤ stripStart r i + e*r
  stop : stripStart r i + (stripSpan i - e)*r ≤ y
  cost : (-σ+l.2.2-e)*S.B r ≤ z.partialCost v (after y) - z.partialCost v (before x)
  inp : |(z.position (before x) : ℝ)/S.W r - l.1| ≤ (1+D)*e
  out : |(z.position (after y) : ℝ)/S.W r - l.2.1| ≤ (1+D)*e

def Drawn (S : Scales) (v r D δ e H : ℝ) (σ : Fin 4 → ℝ)
    (l : ∀ i : Fin 4, Fin (stripLines i) → Datum) (Q : Set (ℝ × Tag)) (Y : AxisZ) :=
  ∀ i, Allowed D δ (stripSpan i) (l i) ∧
    Single S v (stripStart r i) r (stripSpan i) e (σ i) H (l i)
      {q ∈ Q | q.1 ∈ strips r i} Y

lemma times (_hr : 0 < r) (i : Fin 4) {x : ℝ} (hx : x ∈ strips r i) :
    |x| ≤ 8*r ∧ (i.val < 2 ↔ x < 0) ∧ x ≠ 0 := by
  obtain ⟨h₁,h₂⟩ := hx
  fin_cases i <;> norm_num [stripStart,stripSpan,abs_le] at * <;>
    (repeat' apply And.intro) <;> linarith

lemma traced {i : Fin 4} (hd : Drawn S v r D δ e H σ l Q Y)
    (hl : ∀ q ∈ Q, Launch Y q.1 q.2) (hr : 0 < r)
    (hx : x ∈ strips r i) (hy : y ∈ strips r i) (hle : x ≤ y)
    (hp : p.Valid Y none) (h₁ : p.On none (before x)) (h₂ : p.On none (after y))
    (hu : Match.Used Q p x)
    (hs : z.position (before x) = p.site (before x))
    (hf : z.position (after y) = p.site (after y))
    (he : z.partialCost v (after y) - z.partialCost v (before x) =
      cost v (p.restrict (before x) (after y)))
    (hb : z.partialCost v (after y) - z.partialCost v (before x) ≤ (H-σ i)*S.B r) :
    ∃ j, Trace z S v r D e x y i (σ i) (l i j) := by
  have hh := section_of hp h₁ h₂ ((before_after x).le.trans (Interior.cyl_after hle))
  rw [he,show H-σ i = -σ i+H by ring] at hb
  obtain ⟨g₁,g₂,j,hn,hc⟩ := (hd i).2 _ hh.1.1 (Interior.cyl_before hx.1.le)
    (Interior.cyl_after hy.2.le) (Match.uses_of_used (cutting Y) hp h₁ h₂ hle hl
      (fun q hq eq => ⟨hq,eq ▸ hx⟩) hu) hb
  have hspan : 0 < stripSpan i := by fin_cases i <;> norm_num [stripSpan]
  obtain ⟨f₁,f₂⟩ := Match.face_sites (cutting Y) hp h₁ h₂ hle hr hspan
    ((hd i).1.1 j).2.2.1 hn hx.1.le g₁ hy.2.le g₂
  exact ⟨j,g₁,g₂,he.symm ▸ hc,by rwa [hs],by rwa [hf]⟩

lemma trace {i : Fin 4} (hz : Runs s Y J z) (ha : 8*r ≤ s.cut.1) (hb : 8*r ≤ s.rest)
    (hd : Drawn S v r D δ e H σ l Q Y) (hl : ∀ q ∈ Q, Launch Y q.1 q.2) (hr : 0 < r)
    (hx : x ∈ z.encounters Q ∩ strips r i) (hy : y ∈ z.encounters Q ∩ strips r i)
    (hle : x ≤ y) (hc : z.partialCost v (after y) - z.partialCost v (before x) ≤
      (H-σ i)*S.B r) :
    ∃ j, Trace z S v r D e x y i (σ i) (l i j) := by
  obtain ⟨hn,hx',_⟩ := times hr i hx.2
  obtain ⟨hm,hy',_⟩ := times hr i hy.2
  have hu := hx.1.2
  have hxy := (before_after x).le.trans (Interior.cyl_after hle)
  by_cases h : i.val < 2
  · have h₁ := hz.left_on ha (before_layer _ x) hn (hx'.mp h).le
    have h₂ := hz.left_on ha (after_layer _ y) hm (hy'.mp h).le
    have hs : z.position (before x) = z.left.site (before x) := ite_eq_left (hx'.mp h).le
    rw [hs] at hu
    exact traced hd hl hr hx.2 hy.2 hle hz.left.1 h₁ h₂ hu hs (ite_eq_left (hy'.mp h).le)
      (cost_left hz h₁ h₂ hxy v) hc
  have hₓ := lt_of_le_of_ne (le_of_not_gt (mt hx'.mpr h)) (Ne.symm hx.1.1)
  have hᵧ := hₓ.trans_le hle
  have h₁ := hz.right_on hb (before_layer _ x) hn hₓ
  have h₂ := hz.right_on hb (after_layer _ y) hm hᵧ
  have hs : z.position (before x) = z.right.site (before x) := ite_eq_right hₓ.not_ge
  rw [hs] at hu
  exact traced hd hl hr hx.2 hy.2 hle hz.right.1 h₁ h₂ hu hs (ite_eq_right hᵧ.not_ge)
    (cost_right hz h₁ h₂ hxy hₓ v) hc

end Walk

end TetrominoDeposition.Sh.SquareMatch.Join
