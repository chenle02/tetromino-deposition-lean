/- Le Chen. The free end and the exact offer at an ordinary start. -/
module

public import TetrominoDeposition.Sh.SquareMatch.OneRadius.Translate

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

open Vacancy (Trial)
open Shells.Variables (time_mono nearTime nearSite Visit)
open scoped NNReal

variable {s : Trial} {X : AxisZ} {a b c : Layer} {p q : History}
  {S : Scales} {v r L τ R w h D : ℝ}

open Shells.CuttingPlanarity
variable {opt : ZeroOption} {J : Bool} {m : ℤ} {x : ℝ}

lemma zero_last (s : Trial) : after 0 ≤ last s := by
  exact Prod.Lex.toLex_mono ⟨s.rest.coe_nonneg,le_rfl⟩

lemma local_finish (s : Trial) (p : History) :
    (localPath s p).finish = p.finish - s.o.2 :=
  Moments.carry_site p.last

lemma prefix_path (H : Around s X) (u : s.Runs opt J p m q x) :
    (localPath s p).Across X none (first s) (after 0) := by
  apply H.inward (zero_last s)
  rw [place_first H.1, Vacancy.SquareWindows.place_cut H.1]
  exact u.1

lemma suffix_path (H : Around s X) (u : s.Runs opt J p m q x) :
    (localPath s q).Across X none (after 0) (last s) := by
  apply H.inward le_rfl
  rw [place_last,Vacancy.SquareWindows.place_cut H.1]
  exact u.2.1

lemma global_start (s : Trial) (p : History) :
    (globalPath s p).start = p.start + s.o.2 := sub_neg_eq_add _ _

lemma best_ge (H : Around s X) (hp : p.Across X none (first s) (last s))
    (J : Bool) (i : Fin (s.cls J).size) (hi : p.start = (s.cls J).site i - s.o.2) :
    (s.cls J).offer i + pay p ≤ s.best J := by
  have hg := H.outward le_rfl hp
  rw [place_first H.1,place_last] at hg
  obtain ⟨M,hM⟩ := totals_max H.1.1 (s.cls J) (Vacancy.full_span s.T)
  exact le_csSup ⟨M,hM.2⟩ ⟨_,hg,i,by rw [global_start,hi,sub_add_cancel],
    by rw [globalPath,carry_pay]⟩

lemma offer_index (u : s.Runs opt J p m q x) :
    ∃ i, (localPath s p).start = (s.cls J).site i - s.o.2 ∧
      x ≤ (s.cls J).offer i + pay (localPath s p) + 1 + pay (localPath s q) := by
  obtain ⟨_,_,_,j,b,_,⟨i,hi,rfl⟩,_,_,rfl⟩ := u
  refine ⟨i,congrArg (· - s.o.2) hi,?_⟩
  rw [localPath,localPath,carry_pay,carry_pay]
  split <;> linarith

lemma replace_suffix (H : Around s X) (u : s.Runs opt J p m q x)
    {f : History} (hf : f.Across X none (after 0) (last s))
    (he : f.start = (localPath s q).start) :
    s.Runs opt J p m (globalPath s f) (x - pay q + pay f) := by
  have hg := H.outward le_rfl hf
  rw [Vacancy.SquareWindows.place_cut H.1,place_last] at hg
  obtain ⟨hp,_,z,j,b,e,hz,hm,hq,hx⟩ := u
  refine ⟨hp,hg,z,j,b,e,hz,hm,?_,?_⟩
  · change f.start = q.start - s.o.2 at he
    rw [global_start,he,sub_add_cancel,hq]
  · rw [hx,add_sub_cancel_right,globalPath,carry_pay]

lemma same_duration (hp : p.Across X none a b) (hq : q.Across X none a b) :
    p.duration = q.duration := by
  simp only [History.duration,hp.2.1,hp.2.2,hq.2.1,hq.2.2]

lemma near_suffix (H : Around s X) (u : s.Runs opt J p m q x)
    (ho : opt ∈ sixOptions) (hx : s.best J - 5*L ≤ x) (hs : Ready S r L τ R s)
    (hL : 5*L ≤ τ*S.B r) (ht : 2*(τ*S.B r) ≤ S.B r) (v : ℝ) :
    NearFree X v (S.B r) (localPath s q) := by
  have hq := suffix_path H u
  refine ⟨hq.1,fun f hf he => ?_⟩
  rw [hq.2.1,hq.2.2] at hf
  have hb := (hs.options opt ho J p m _ _ (replace_suffix H u hf he)).1
  unfold Refill.cost
  rw [same_duration hq hf,localPath,carry_pay]
  linarith

end TetrominoDeposition.Sh.SquareMatch.Join
