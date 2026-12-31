/- Le Chen. Reading values of ordinary pieces in the global clock. -/
module

public import TetrominoDeposition.Sh.SquareMatch.OneRadius.Comparison
public import TetrominoDeposition.Exchange.MatchArrays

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

open Refill (cost)
open Shells.CuttingPlanarity
open Shells.Variables (on_first on_last nearTime nearSite time_mono before_layer after_layer
  before_after earlier cut_cut)
variable {s t : Board} {J : Bool} {p q : History} {i j k : ℤ}
  {d u : Layer} {l m x y : ℝ}

def front (p : History) (d : Layer) := pay (p.restrict p.first d)
def back (p : History) (d : Layer) := pay (p.restrict d p.last)

lemma total_pay {X : AxisZ} (hp : p.Valid X none) (d : Layer) :
    front p d + back p d = pay p :=
  pay_section (show p.Across X none p.first p.last from ⟨hp,rfl,rfl⟩) d

lemma front_bound (H : Around s.base s.axis) (hp : p.Across s.axis none (first s.base) d)
    (ho : s.offered J p.start l) (hd : d ≤ last s.base) :
    (↑(l + pay p) : WithBot ℝ) ≤ s.base.entry d J p.finish := by
  have hg := H.outward hd hp
  rw [place_first H.1] at hg
  obtain ⟨k,hk,rfl⟩ := ho
  refine arrival_le (arrival_best H.1.1 _ _ _ _)
    ⟨_,hg,⟨k,by rw [global_start,hk,Board.cut,sub_add_cancel],by rw [globalPath,carry_pay]⟩,?_⟩
  change (globalPath s.base p).site (globalPath s.base p).last = _
  rw [(show (globalPath s.base p).last = s.base.place d from hg.2.2),
    global_site,← hp.2.2,add_comm]
  rfl

lemma after_span (s : Board) (hu : IsLayer none d) (hd : d ≤ last s.base) :
    Span (s.base.place d) (post 0) :=
  ⟨Vacancy.SquareWindows.place_layer _ hu,(Vacancy.full_span s.base.T).2.1,
    ((Vacancy.SquareWindows.place_le _).mpr hd).trans_eq (place_last _),le_rfl⟩

lemma back_bound (H : Around s.base s.axis) (hp : p.Across s.axis none d (last s.base)) :
    (↑(pay p) : WithBot ℝ) ≤ s.base.exit d p.start := by
  have hg := H.outward le_rfl hp
  rw [place_last] at hg
  have hv := hp.1.1
  have ht := hp.1.2.2.1
  rw [hp.2.1] at hv ht
  rw [hp.2.2] at ht
  obtain ⟨r,he,hm⟩ := cont_max H.1.1 (after_span s hv ht) (s.base.o.2+p.start)
  rw [Vacancy.Trial.exit,he,WithBot.coe_le_coe]
  exact hm.2 ⟨_,hg,(global_start _ _).trans (add_comm _ _),by rw [globalPath,carry_pay]⟩

lemma both_bounds (H : Around s.base s.axis) (hp : s.Runs J p l) (hd : p.On none d) :
    (↑(l + front p d) : WithBot ℝ) ≤ s.base.entry d J (p.site d) ∧
    (↑(back p d) : WithBot ℝ) ≤ s.base.exit d (p.site d) := by
  have h := hp.1.1
  have hl := section_of h (on_first h) hd hd.2.1
  have hr := section_of h hd (on_last h) hd.2.2
  have e := hl.2.1.trans (site_initial h)
  have h₁ := front_bound H ⟨hl.1.1,hl.1.2.1.trans hp.1.2.1,hl.1.2.2⟩
    (show s.offered J _ l from e.symm ▸ hp.2) (hd.2.2.trans_eq hp.1.2.2)
  have h₂ := back_bound H ⟨hr.1.1,hr.1.2.1,hr.1.2.2.trans hp.1.2.2⟩
  rw [hl.2.2] at h₁
  rw [hr.2.1] at h₂
  exact ⟨h₁,h₂⟩

end TetrominoDeposition.Sh.SquareMatch.Join
