/- Le Chen. Read an ordinary path in the coordinates of the cut. -/
module

public import TetrominoDeposition.Exchange.CutsCarry
public import TetrominoDeposition.Sh.SquareMatch.OneRadius.Data
public import TetrominoDeposition.Sh.Vacancy.SquareWindows.Carry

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

def first (s : Trial) := before (-s.o.1)
def last (s : Trial) := after (s.rest : ℝ)

lemma place_first (hs : s.Valid) : s.place (first s) = pre s.T := by
  have h := hs.2.2
  have hr : (s.rest : ℝ) = s.T - s.o.1 := by
    rw [Trial.rest,NNReal.coe_sub (Real.toNNReal_le_iff_le_coe.mpr h.2.le),
      Real.coe_toNNReal _ h.1.le]
  simp only [first,Trial.place,pre,Shells.before,time,ofLex_toLex,hr]
  rw [show -s.o.1 - ((s.T : ℝ) - s.o.1) = -(s.T : ℝ) by ring]

lemma place_last (s : Trial) : s.place (last s) = post 0 := by
  simp [last,post,Trial.place,after,time]

lemma place_eq (s : Trial) (a : Layer) :
    s.place a = moveLayer (-(s.rest : ℝ)) a := by
  simp [Trial.place,moveLayer,time,sub_eq_add_neg]

lemma back_eq (s : Trial) (a : Layer) : moveLayer s.rest (s.place a) = a := by
  rw [place_eq,moveLayer_neg']

def Around (s : Trial) (X : AxisZ) : Prop :=
  s.Valid ∧ s.Quiet ∧ (∀ t i, ¬ Launch X t (i,false)) ∧ Sees X s

lemma Around.launch (H : Around s X) (t : ℝ) (ht : t ≤ s.rest) (i : ℤ) (b : Bool) :
    Launch X t (i,b) ↔ Launch (axis s.n) (t - s.rest) (i+s.o.2,b) := by
  have eq : t - s.rest = -(((s.rest : ℝ) - t).toNNReal : ℝ) := by
    rw [Real.coe_toNNReal _ (sub_nonneg.mpr ht)]
    ring
  rw [eq,launch_pre H.1.1.1]
  cases b
  · simp [H.2.2.1]
  rw [and_iff_left rfl,add_comm i]
  by_cases h : t = 0
  · subst t
    rw [sub_zero,Real.toNNReal_coe]
    exact iff_of_false (fun h => (lt_irrefl (0 : Time)) (by simpa using h.1)) (H.2.1 _)
  exact H.2.2.2 t i h ht

def localPath (s : Trial) (p : History) := Moments.carry s.rest s.o.2 p

def globalPath (s : Trial) (p : History) := Moments.carry (-(s.rest : ℝ)) (-s.o.2) p

lemma time_le_last (hb : b ≤ last s) : time b ≤ s.rest := time_mono hb

lemma Around.inward (H : Around s X) (hb : b ≤ last s)
    (hp : path s.n (s.place a) (s.place b) p) : (localPath s p).Across X none a b := by
  have hx : SameLaunches s.rest (s.place a) (s.place b)
      (Interior.shiftAxis s.o.2 (axis s.n)) X := by
    intro t i e _ hu
    have he := time_mono hu
    change t ≤ time b - (s.rest : ℝ) at he
    rw [H.launch _ (by linarith [time_le_last hb]),add_sub_cancel_right,
      Interior.shift_launch]
  have h := movePath_across ((Interior.shift_across s.o.2).mpr hp) hx
  rw [back_eq,back_eq] at h
  exact h

lemma Around.outward (H : Around s X) (hb : b ≤ last s)
    (hp : p.Across X none a b) : path s.n (s.place a) (s.place b) (globalPath s p) := by
  rw [place_eq,place_eq]
  refine movePath_across ((Interior.shift_across (-s.o.2)).mpr hp) ?_
  intro t i e _ hu
  rw [Interior.shift_launch,H.launch t ((time_mono hu).trans (time_le_last hb)),
    neg_add_cancel_right,sub_eq_add_neg]

lemma carry_pay (u : ℝ) (i : ℤ) (p : History) : pay (Moments.carry u i p) = pay p := by
  simp [pay,Moments.carry,movePath,Interior.shiftPath]

lemma carry_cost (u : ℝ) (i : ℤ) (p : History) (v : ℝ) :
    Refill.cost v (Moments.carry u i p) = Refill.cost v p := by
  unfold Refill.cost
  rw [carry_pay]
  change v * (time (moveLayer u p.last) - time (moveLayer u p.first)) - _ = _
  rw [Moments.time_move,Moments.time_move,History.duration]
  ring

lemma local_site (s : Trial) (p : History) (a : Layer) :
    (localPath s p).site a = p.site (s.place a) - s.o.2 := by
  have h := Moments.carry_site (s := (s.rest : ℝ)) (d := s.o.2) (p := p) (s.place a)
  rwa [back_eq] at h

end TetrominoDeposition.Sh.SquareMatch.Join
