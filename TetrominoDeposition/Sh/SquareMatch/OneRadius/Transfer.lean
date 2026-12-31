/- Le Chen. Two tests on actual clocks give the relative tests on both lists. -/
module

public import TetrominoDeposition.Sh.SquareMatch.OneRadius.Board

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

variable {i j k l : ℤ} {K A δ η W B : ℝ}

open Shells.Variables (earlier before_layer after_layer)
variable {E : Match.Bounds} {Φ : Finset (ℝ × ℝ × ℝ)}

variable {ξ ξ' D₀ : ℝ} {d : Data} {n : Counts} {o : Cut}

lemma many (H : Around (Refill.trial d n o) X)
    (ha : 8*r ≤ o.1) (hb : 8*r ≤ (Refill.trial d n o).rest)
    (ht : Refill.Tests S d n o r D₀ ξ ξ' w) :
    (board d n o X).Many r (S.W r) (S.B r) D₀ ξ ξ' w := by
  intro J p q
  constructor
  · intro hp hq u hl hu
    obtain ⟨c,⟨h₁,h₂,h₃⟩,hc,hc'⟩ := (ht J).1 _ _ (eligible H ha hb hp)
      (eligible H ha hb hq) (o.1+u) (by linarith) (by linarith)
    rw [age_site,age_site,add_left_inj] at h₃
    refine ⟨_,⟨age_on h₁,age_on h₂,h₃⟩,?_⟩
    rw [local_age H.1]
    constructor <;> linarith
  intro hp hq a hp' hq' he
  let s := Refill.trial d n o
  have hz : Refill.band d o.1 0 (s.place a) := by
    refine ⟨Vacancy.SquareWindows.place_layer s hp'.1,?_⟩
    rw [← local_age H.1,back_eq,he,abs_zero]
  have hm := (ht J).2 _ _ (eligible H ha hb hp) (eligible H ha hb hq) _ hz
  rwa [global_site,global_site,Int.cast_add,Int.cast_add,add_sub_add_right_eq_sub] at hm

lemma local_on (hp : (localPath s p).On none a) : p.On none (s.place a) := by
  obtain ⟨b,hb,e⟩ := Moments.carry_of_on hp
  rwa [place_eq,← e,moveLayer_neg]

lemma local_apart (hv : s.Valid)
    (hp : path s.n (pre s.T) (post 0) p) (hq : path s.n (pre s.T) (post 0) q)
    (hd : (p.restrict (pre s.T) (Vacancy.face s.T s.o.1.toNNReal)).Apart
      (q.restrict (pre s.T) (Vacancy.face s.T s.o.1.toNNReal)) none)
    (ha : time a ≤ 0) : ¬ (localPath s p).MeetsAt (localPath s q) none a := by
  rintro ⟨hp',hq',he⟩
  have he' : s.place a ≤ Vacancy.face s.T s.o.1.toNNReal := by
    rw [← Vacancy.SquareWindows.place_cut hv,Vacancy.SquareWindows.place_le]
    exact Prod.Lex.toLex_mono ⟨ha,le_top⟩
  have hp₀ := local_on hp'
  have hb := (hp.2.1.symm.le.trans hp₀.2.1)
  have hi := Set.mem_Icc.mpr ⟨hb,he'⟩
  apply hd (s.place a)
  refine ⟨⟨hp₀.1,hi⟩,⟨hp₀.1,hi⟩,?_⟩
  rw [site_piece hp.1.2.2.2.1 hi,site_piece hq.1.2.2.2.1 hi]
  rwa [local_site,local_site,sub_left_inj] at he

lemma read_through {b : Board} (H : Around b.base b.axis) {i : ℤ}
    (hp : Vacancy.Through b.base.n b.base.T (b.base.cls J)
      (Vacancy.face b.base.T b.cut.1.toNNReal) i B p) :
    ∃ x, b.Runs J (localPath b.base p) x ∧
      b.best J - B ≤ x + pay (localPath b.base p) ∧
      (localPath b.base p).site (after 0) = i - b.cut.2 := by
  obtain ⟨hp,hc,j,hj,_,_,_,he⟩ := hp
  refine ⟨_,⟨H.inward le_rfl ?_,j,congrArg (· - b.cut.2) hj,rfl⟩,?_,?_⟩
  · rwa [place_last,place_first H.1]
  · rw [localPath,carry_pay]
    exact sub_le_comm.mp he
  rw [local_site,Vacancy.SquareWindows.place_cut H.1]
  exact congrArg (· - b.cut.2) hc

end TetrominoDeposition.Sh.SquareMatch.Join
