/- Le Chen. Bounding the unmatched ends with the witness at times minus and plus three
radii. -/
module

public import TetrominoDeposition.Sh.SquareMatch.OneRadius.Complete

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

lemma exterior (hz : Runs s Y J z) (o : Original S r D₀ ξ ξ' w τ R s)
    (hw : Witnesses s r (S.W r) (S.B r) K τ q c)
    (hl : Connections s.axis v r (S.W r) (S.B r) 8 K (1/16) L δ η)
    (hs : BoundedPaths s.axis v r (S.W r) (S.B r) 8 K 1 L δ η)
    (hL : 1 ≤ L) (hr : 0 < r) (hB : 0 < S.B r) (hτ : τ ∈ Icc 0 1)
    (hg : Off Y s.axis N)
    (ha : Local z r (K*S.W r) a) (hb : Local z r (K*S.W r) b)
    (hna : |time a| ≤ 2*r) (hnb : |time b| ≤ 2*r)
    (hf : Clear (z.encounters N) (first s.base) a)
    (he : Clear (z.encounters N) b (last s.base)) :
    classCost s v J -
      tail v (q true) (before (3*r)) - 4*L*S.B r ≤ z.partialCost v a ∧
    tail v (q true) (before (3*r)) - 4*L*S.B r ≤ z.value v - z.partialCost v b := by
  have h₁ : nearTime (8*r) (before (-(3*r))) := by
    exact abs_le.mpr (show -(8*r) ≤ -(3*r) ∧ -(3*r) ≤ 8*r by constructor <;> linarith)
  have h₂ : nearTime (8*r) (before (3*r)) := by
    exact abs_le.mpr (show -(8*r) ≤ 3*r ∧ 3*r ≤ 8*r by constructor <;> linarith)
  have hp := (hw.runs true).1
  have h₃ := on_box (s := s) hp o.room.1 o.room.2.1 (before_layer _ _) h₁
  have h₄ := on_box (s := s) hp o.room.1 o.room.2.1 (before_layer _ _) h₂
  have n₁ := hw.range true _ h₃ h₁
  have n₂ := hw.range true _ h₄ h₂
  have t₁ : time (before (-(3*r))) = -(3*r) := rfl
  have t₂ : time (before (3*r)) = 3*r := rfl
  have he₀ : τ*S.B r ≤ L*S.B r :=
    mul_le_mul_of_nonneg_right (hτ.2.trans hL) hB.le
  have he₁ := mul_nonneg hτ.1 hB.le
  have he₂ := mul_nonneg (zero_le_one.trans hL) hB.le
  constructor
  · obtain ⟨m,⟨⟨p,hp',rfl⟩,_⟩,hm⟩ := (hl _ _ _ _
      ⟨ha.layer,before_layer _ _,ha.near,h₂,by linarith [(abs_le.mp hna).2],ha.bound,n₂⟩).1
    have hq := section_of hp.1 h₄ (on_last hp.1) h₄.2.2
    have hc := stitch hp'.1 hq.1 (hp'.2.2.trans hq.2.1.symm)
    have hu := front hz o hg hf ha he₁ v (u := p.join ((q true).restrict (before (3*r)) (q true).last))
      ⟨hc.1,hc.2.1,hc.2.2.trans hp.2.2⟩ hp'.2.1
    rw [stitch_cost hp'.1 hq.1] at hu
    unfold tail
    linarith [(abs_le.mp hm).2]
  obtain ⟨m,⟨⟨p,hp',rfl⟩,_⟩,hm⟩ := (hl _ _ _ _
    ⟨before_layer _ _,hb.layer,h₁,hb.near,by linarith [(abs_le.mp hnb).1],n₁,hb.bound⟩).1
  have hq := section_of hp.1 (on_first hp.1) h₃ h₃.2.1
  have e' := hq.2.2.trans hp'.2.1.symm
  have hc := stitch hq.1 hp'.1 e'
  have hu := back hz o hg he hb he₁ v (u := (q true).restrict (q true).first
      (before (-(3*r))) |>.join p)
    ⟨hc.1,hc.2.1.trans hp.2.1,hc.2.2⟩ ((finish_stitch hq.1 hp'.1 e').trans hp'.2.2)
    (i := true) (x := c true) (by
      change s.offered true ((q true).site (q true).first) _
      rw [site_initial hp.1]
      exact (hw.runs true).2)
  rw [stitch_cost hq.1 hp'.1] at hu
  have hle : before (-(3*r)) ≤ before (3*r) :=
    (earlier (by linarith)).le
  have low := (hs _ (section_of hp.1 h₃ h₄ hle).1.1 h₁ h₂ (.inl n₁)).1
  have ht := excess o.good hp true (c true) v
  rw [full_cost hp.1 v (before (-(3*r))),tail_split hp.1 h₃ h₄ hle,head] at ht
  linarith [(abs_le.mp hm).2,hw.slack true]

end Walk

end TetrominoDeposition.Sh.SquareMatch.Join
