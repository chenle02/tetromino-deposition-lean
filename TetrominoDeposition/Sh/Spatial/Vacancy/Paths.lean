/- Le Chen. Reading the two singleton sources at a physical cut. -/
module

public import TetrominoDeposition.Sh.Spatial.Vacancy.Board
public import TetrominoDeposition.Sh.Vacancy.Closure

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Classical

namespace TetrominoDeposition.Sh.AnchorMoment.Hole

open Graphical
open Shells Anchor CuttingPlanarity
open Sh.Vacancy (rows BoundedRows Sorted maximum)
variable {x : Counts} {t s : Time} {n : ℕ}


def point (i : ℤ) : Sources := ⟨1,by decide,fun _ => i,fun _ => 0⟩

lemma separate (hn : 1 ≤ n) : Separated (point 0) (point n) := by
  intro i j
  change (0:ℤ) < n
  omega

def field (x : Counts) (t s : Time) (n : ℕ) := rows x t (point 0) (point n) (pre s)

lemma in_span (h : s ≤ t) : pre s ∈ Icc (pre t) (post 0) :=
  ⟨(span_pre h).2.2.1,(Sh.Vacancy.full_span s).2.2.1⟩

lemma bounded (hx : good x) (h : s ≤ t) (n : ℕ) : BoundedRows (field x t s n) :=
  Sh.Vacancy.bounded hx _ _ (pre_layer _ _) (in_span h)

lemma sorted (hx : good x) (h : s ≤ t) (hn : 1 ≤ n) (b : ℝ) :
    Sorted (field x t s n) b := Sh.Vacancy.ordered hx (span_pre h) (separate hn) b

lemma read_point (hp : AnchorPaths) (hx : good x) (h : s ≤ t) (i j : ℤ) :
    Anchor.arrival x (point j) (pre t) (pre s) i = best 1 x full s t i j := by
  rw [((hp.1 x hx).2 s t h j i).2.1]
  simp [point]
  exact Finset.sup_const Finset.univ_nonempty _

lemma read_board (hp : AnchorPaths) (hx : good x) (h : s ≤ t) (n : ℕ) (a : ℤ) :
    board (field x t s n) a = AnchorMoment.arrival x t s n a := by
  funext i
  simp [field,board,Sh.Vacancy.rows,read_point hp hx h,AnchorMoment.arrival,Contacts.priced,
    Contacts.arrivalScore]

/-- Adding the last zero-time interval has no effect on any continuation. -/
lemma cont_zero (hx : good x) (s : Time) (i : ℤ) :
    continuation x (pre s) (post 0) i = continuation x (pre s) (pre 0) i := by
  unfold Anchor.continuation
  congr 1
  ext v
  constructor
  · rintro ⟨p,hp,hs,rfl⟩
    have hc : IsLayer none (pre 0) := pre_layer _ _
    have hi := in_span (show (0 : Time) ≤ s from bot_le)
    obtain ⟨hl,hr,_,he,_⟩ := cut_path hp hc hi
    have e := (Sh.Vacancy.edge_iff hx 0 _ _ _).mpr ⟨_,hr,rfl,rfl⟩
    simp [Sh.Vacancy.edge,ring] at e
    exact ⟨_,hl,he.trans hs,by rw [pay_split hp (on_path hp hc hi),e.2,add_zero]⟩
  rintro ⟨p,hp,hs,rfl⟩
  obtain ⟨q,hq,hqs,eq⟩ := (Sh.Vacancy.edge_iff hx 0 p.finish p.finish 0).mp
    (by simp [Sh.Vacancy.edge,ring])
  exact ⟨_,(glue hp hq hqs.symm).1,hs,by rw [pay_join,← (Prod.mk.inj eq).2,add_zero]⟩

lemma read_free (hp : AnchorPaths) (hx : good x) (s : Time) (i : ℤ) :
    continuation x (pre s) (post 0) i = ↑(AnchorTest.free x s i) := by
  rw [cont_zero hx]
  exact ((hp.1 x hx).2 0 s bot_le i i).2.2

lemma shift_field (hp : AnchorPaths) (hx : good x) (t s : Time) (n : ℕ) :
    shifted (field x t s n) = fun i => AnchorTest.free x s (i-1) := by
  funext i
  simp [shifted,field,Sh.Vacancy.rows,read_free hp hx]

lemma read_max (hp : AnchorPaths) (hx : good x) (t : Time) (j : ℤ) :
    maximum x t (point j) = AnchorTest.free x t j := by
  obtain ⟨v,hv,hg⟩ := cont_max hx (Sh.Vacancy.full_span t) j
  have h : totals x (point j) (pre t) (post 0) =
      {r | ∃ p, path x (pre t) (post 0) p ∧ p.start = j ∧ r = pay p} := by
    ext r
    simp [totals,fromList,point]
  rw [maximum,h,hg.csSup_eq]
  exact WithBot.coe_eq_coe.mp (hv.symm.trans (read_free hp hx t j))

lemma best_le (hp : AnchorPaths) (hx : good x) (h : s ≤ t) (i j : ℤ) :
    best 1 x full s t i j + ↑(AnchorTest.free x s i) ≤ (↑(AnchorTest.free x t j) : Score) := by
  have he := (Sh.Vacancy.best_total (c := pre s) hx (point j) (pre_layer _ _) (in_span h)).2
    (mem_range_self i)
  rwa [read_point hp hx h,read_free hp hx,read_max hp hx] at he

lemma total_le (hp : AnchorPaths) (hx : good x) (h : s ≤ t) (n : ℕ) (a i : ℤ) :
    total x t s n a i ≤ ↑(optimum x t n a) := by
  have ep : AnchorMoment.arrival x t s n a i =
      (best 1 x full s t i 0, best 1 x full s t i n + ↑(a : ℝ)) := by
    simp [AnchorMoment.arrival,Contacts.priced,Contacts.arrivalScore]
  simp only [total,joint,ep,← max_add_add_right,optimum,WithBot.coe_max]
  apply max_le_max (best_le hp hx h _ _)
  rw [add_right_comm,add_comm (a:ℝ),WithBot.coe_add]
  exact add_le_add_left (best_le hp hx h _ _) _

end TetrominoDeposition.Sh.AnchorMoment.Hole
